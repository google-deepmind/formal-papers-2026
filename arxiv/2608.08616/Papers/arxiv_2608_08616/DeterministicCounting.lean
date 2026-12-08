/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.TruncatedRecursion
public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Deterministic Approximate Counting (Lemma 7 and Theorem 1.1)

This module formalizes the explicit evaluation-oracle algorithms and deterministic approximate
counting theorem from Section 4 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Evaluation-oracle interface (Assumption 1)** using `QueryComplexity.OracleAlg`:
   `CSPEvalQuery`, `evalOracle`, `checkAllSatAlg`, `checkAllViolAlg`, `evalCondProbAlg`,
   `detMargEstAlg`, and `detCountAlg`.
2. **Lemma 7 (`lem:ratio-2-tree-efficiency`)**: `steps_detMargEstAlg_le`, proving at most
   `q^(7 * k * D * L)` evaluation-oracle queries and steps.
3. **Theorem 1.1 (`thm:fptas-counting-LLL`)**: `deterministic_approximate_counting`, proving
   `(1 - ε) Z(𝒞) ≤ Ẑ ≤ (1 + ε) Z(𝒞)` with `(nD/ε)^{O(kD log q)}` oracle calls and steps.
-/

public section

open Finset QueryComplexity
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 3. Explicit Oracle Algorithm, Lemma 7, and Theorem 1.1 -/

section DeterministicOracleAlgorithm

variable {V : Type*} {Q : V → Type*} {C : Type*}

private lemma mem_twoTrees_iff [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma list_map_finRange_prod {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i :=
  (Fin.prod_univ_def f).symm

private lemma list_sum_map_toList {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Evaluation-oracle query (Assumption 1): a constraint `c` and a local assignment on `vbl(c)`. -/
abbrev CSPEvalQuery (Φ : CSPFormula V Q C) : Type _ :=
  (c : C) × (∀ v : {v : V // v ∈ Φ.vbl c}, Q v.1)

/-- The evaluation oracle of `Φ` (Assumption 1). -/
@[expose] def CSPFormula.evalOracle (Φ : CSPFormula V Q C) :
    ∀ _ : CSPEvalQuery Φ, Bool :=
  fun q => Φ.eval q.1 q.2

/-- Local assignment on a variable subset `W ⊆ V`. -/
abbrev LocalAssign (V : Type*) (Q : V → Type*) (W : Finset V) : Type _ :=
  ∀ v : {v : V // v ∈ W}, Q v.1

/-- Restrict a local assignment on `W` to `vbl(c)` given `vbl(c) ⊆ W`. -/
@[expose] def restrictLocal {W S : Finset V} (h : S ⊆ W) (τ : LocalAssign V Q W) :
    LocalAssign V Q S :=
  fun v => τ ⟨v.1, h v.2⟩

/-- Oracle subroutine that checks whether a local assignment `τ` on `W` satisfies all constraints
in `L` (each having scope `⊆ W`), using exactly `L.length` evaluation-oracle queries. -/
def checkAllSatAlg (Φ : CSPFormula V Q C) (W : Finset V) :
    (L : List C) → (∀ c ∈ L, Φ.vbl c ⊆ W) → LocalAssign V Q W →
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) Bool
  | [], _, _ => OracleAlg.pure true
  | c :: tl, hsub, τ =>
    OracleAlg.query ⟨c, restrictLocal (hsub c List.mem_cons_self) τ⟩ fun ans =>
      if ans then
        checkAllSatAlg Φ W tl (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc')) τ
      else
        OracleAlg.pure false

lemma run_checkAllSatAlg [DecidableEq V] (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) :
    (checkAllSatAlg Φ W L hsub τ).run Φ.evalOracle =
      L.all (fun c => if h : Φ.vbl c ⊆ W then Φ.eval c (restrictLocal h τ) else false) := by
  induction L with
  | nil => rfl
  | cons c tl ih =>
    simp only [checkAllSatAlg, OracleAlg.run_query, CSPFormula.evalOracle, List.all_cons]
    have hc : Φ.vbl c ⊆ W := hsub c List.mem_cons_self
    simp only [hc, ↓reduceDIte]
    by_cases hval : Φ.eval c (restrictLocal hc τ) = true
    · simp only [hval, ite_true, Bool.true_and]
      exact ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
    · have hval' : Φ.eval c (restrictLocal hc τ) = false := Bool.eq_false_iff.mpr hval
      simp [hval']

lemma queries_checkAllSatAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (checkAllSatAlg Φ W L hsub τ).queries O ≤ L.length := by
  induction L with
  | nil => simp [checkAllSatAlg]
  | cons c tl ih =>
    simp only [checkAllSatAlg, OracleAlg.queries_query, List.length_cons]
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      omega
    · simp

lemma steps_checkAllSatAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (checkAllSatAlg Φ W L hsub τ).steps O ≤ L.length := by
  induction L with
  | nil => simp [checkAllSatAlg]
  | cons c tl ih =>
    simp only [checkAllSatAlg, OracleAlg.steps_query, List.length_cons]
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      omega
    · simp

/-- Oracle subroutine that checks whether `τ` on `W` violates every constraint in `L`. -/
def checkAllViolAlg (Φ : CSPFormula V Q C) (W : Finset V) :
    (L : List C) → (∀ c ∈ L, Φ.vbl c ⊆ W) → LocalAssign V Q W →
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) Bool
  | [], _, _ => OracleAlg.pure true
  | c :: tl, hsub, τ =>
    OracleAlg.query ⟨c, restrictLocal (hsub c List.mem_cons_self) τ⟩ fun ans =>
      if !ans then
        checkAllViolAlg Φ W tl (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc')) τ
      else
        OracleAlg.pure false

lemma run_checkAllViolAlg [DecidableEq V] (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) :
    (checkAllViolAlg Φ W L hsub τ).run Φ.evalOracle =
      L.all (fun c => if h : Φ.vbl c ⊆ W then !Φ.eval c (restrictLocal h τ) else false) := by
  induction L with
  | nil => rfl
  | cons c tl ih =>
    simp only [checkAllViolAlg, OracleAlg.run_query, CSPFormula.evalOracle, List.all_cons]
    have hc : Φ.vbl c ⊆ W := hsub c List.mem_cons_self
    simp only [hc, ↓reduceDIte]
    by_cases hval : Φ.eval c (restrictLocal hc τ) = true
    · simp [hval]
    · have hval' : Φ.eval c (restrictLocal hc τ) = false := Bool.eq_false_iff.mpr hval
      simp only [hval', Bool.not_false, ite_true, Bool.true_and]
      exact ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))

lemma queries_checkAllViolAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (checkAllViolAlg Φ W L hsub τ).queries O ≤ L.length := by
  induction L with
  | nil => simp [checkAllViolAlg]
  | cons c tl ih =>
    simp only [checkAllViolAlg, OracleAlg.queries_query, List.length_cons]
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      omega
    · simp

lemma steps_checkAllViolAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (checkAllViolAlg Φ W L hsub τ).steps O ≤ L.length := by
  induction L with
  | nil => simp [checkAllViolAlg]
  | cons c tl ih =>
    simp only [checkAllViolAlg, OracleAlg.steps_query, List.length_cons]
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      omega
    · simp

/-- Oracle algorithm that evaluates `ℙ[⋀_{c ∈ T} ¬c | free^(1)(T)]` by enumerating all local
assignments on `W = vbl(T ∪ free^(1)(T))` (Lemma 8 + Proof of Lemma 7). -/
noncomputable def evalCondProbAlg [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ :=
  let F1 := freeOne Φ 𝒞 c₀ T
  let W := Φ.vblSet (T ∪ F1)
  let LT := T.sort (· ≤ ·)
  let LF1 := F1.sort (· ≤ ·)
  have hT_sub : ∀ c ∈ LT, Φ.vbl c ⊆ W := fun _ hc =>
    Finset.subset_biUnion_of_mem Φ.vbl
      (Finset.mem_union_left F1 ((Finset.mem_sort (· ≤ ·)).mp hc))
  have hF1_sub : ∀ c ∈ LF1, Φ.vbl c ⊆ W := fun _ hc =>
    Finset.subset_biUnion_of_mem Φ.vbl
      (Finset.mem_union_right T ((Finset.mem_sort (· ≤ ·)).mp hc))
  let assignList : List (LocalAssign V Q W) := (Finset.univ : Finset (LocalAssign V Q W)).toList
  let countLoop : List (LocalAssign V Q W) → ℕ × ℕ →
      OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) (ℕ × ℕ) :=
    fun ls init => ls.foldl (fun accAlg τ =>
      accAlg.bind fun ⟨num, den⟩ =>
        (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
          if okF1 then
            (checkAllViolAlg Φ W LT hT_sub τ).map fun okT =>
              (if okT then num + 1 else num, den + 1)
          else
            OracleAlg.pure (num, den)) (OracleAlg.pure init)
  (countLoop assignList (0, 0)).map fun ⟨num, den⟩ => (num : ℝ) / (den : ℝ)

/-- Exactness of `evalCondProbAlg`: running it against `Φ.evalOracle` computes
`condProb (Φ.allViolSet T) (Φ.solSet (freeOne Φ 𝒞 c₀ T))`. -/
theorem run_evalCondProbAlg [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    (evalCondProbAlg Φ 𝒞 c₀ T).run Φ.evalOracle =
      condProb (Φ.allViolSet T) (Φ.solSet (freeOne Φ 𝒞 c₀ T)) := by
  let F1 := freeOne Φ 𝒞 c₀ T
  let W := Φ.vblSet (T ∪ F1)
  let LT := T.sort (· ≤ ·)
  let LF1 := F1.sort (· ≤ ·)
  have hT_sub : ∀ c ∈ LT, Φ.vbl c ⊆ W := fun _ hc =>
    Finset.subset_biUnion_of_mem Φ.vbl
      (Finset.mem_union_left F1 ((Finset.mem_sort (· ≤ ·)).mp hc))
  have hF1_sub : ∀ c ∈ LF1, Φ.vbl c ⊆ W := fun _ hc =>
    Finset.subset_biUnion_of_mem Φ.vbl
      (Finset.mem_union_right T ((Finset.mem_sort (· ≤ ·)).mp hc))
  let satF1 (τ : LocalAssign V Q W) : Bool :=
    LF1.all (fun c => if h : Φ.vbl c ⊆ W then Φ.eval c (restrictLocal h τ) else false)
  let violT (τ : LocalAssign V Q W) : Bool :=
    LT.all (fun c => if h : Φ.vbl c ⊆ W then !Φ.eval c (restrictLocal h τ) else false)
  -- Track the fold over any list `ls`.
  have hfold : ∀ (ls : List (LocalAssign V Q W)) (num den : ℕ),
      (ls.foldl (fun accAlg τ =>
        accAlg.bind fun ⟨n, d⟩ =>
          (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
            if okF1 then
              (checkAllViolAlg Φ W LT hT_sub τ).map fun okT =>
                (if okT then n + 1 else n, d + 1)
            else
              OracleAlg.pure (n, d)) (OracleAlg.pure (num, den))).run Φ.evalOracle =
      (num + (ls.filter (fun τ => satF1 τ && violT τ)).length,
       den + (ls.filter (fun τ => satF1 τ)).length) := by
    intro ls
    induction ls with
    | nil => intro num den; simp
    | cons τ tl ih =>
      intro num den
      have hstep :
          ((OracleAlg.pure (num, den)).bind fun ⟨n, d⟩ =>
            (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
              if okF1 then
                (checkAllViolAlg Φ W LT hT_sub τ).map fun okT =>
                  (if okT then n + 1 else n, d + 1)
              else
                OracleAlg.pure (n, d)) =
          (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
            if okF1 then
              (checkAllViolAlg Φ W LT hT_sub τ).map fun okT =>
                (if okT then num + 1 else num, den + 1)
            else
              OracleAlg.pure (num, den) := OracleAlg.pure_bind _ _
      -- General foldl lemma on `run`:
      have hrun_foldl : ∀ (l : List (LocalAssign V Q W))
          (init : OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) (ℕ × ℕ)),
          (l.foldl (fun accAlg τ' =>
            accAlg.bind fun ⟨n, d⟩ =>
              (checkAllSatAlg Φ W LF1 hF1_sub τ').bind fun okF1 =>
                if okF1 then
                  (checkAllViolAlg Φ W LT hT_sub τ').map fun okT =>
                    (if okT then n + 1 else n, d + 1)
                else
                  OracleAlg.pure (n, d)) init).run Φ.evalOracle =
          ((init.run Φ.evalOracle).1 + (l.filter (fun τ' => satF1 τ' && violT τ')).length,
           (init.run Φ.evalOracle).2 + (l.filter (fun τ' => satF1 τ')).length) := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons a l' ihl =>
          intro init
          simp only [List.foldl_cons, ihl, OracleAlg.run_bind, run_checkAllSatAlg,
            List.filter_cons]
          cases hsf : satF1 a
          · simp [satF1, hsf]
          · simp only [satF1, hsf, ite_true, OracleAlg.run_map, run_checkAllViolAlg,
              Bool.true_and, List.length_cons]
            cases hvt : violT a <;> simp [violT, hvt] <;> omega
      rw [hrun_foldl]
      simp only [OracleAlg.run_pure]
  -- Now relate local counts on `W` to global counts on `V` (common factor `|Q_{V \ W}|`).
  have hrun := hfold (Finset.univ : Finset (LocalAssign V Q W)).toList 0 0
  unfold evalCondProbAlg
  rw [OracleAlg.run_map]
  simp only [F1, W, LT, LF1] at hrun ⊢
  rw [hrun]
  simp only [zero_add]
  have hsat_iff : ∀ σ : Assignment V Q,
      satF1 (restrictAssign σ W) = true ↔ σ ∈ Φ.solSet F1 := by
    intro σ
    simp only [satF1, List.all_eq_true, CSPFormula.mem_solSet_iff]
    constructor
    · intro h c hc
      have hcL : c ∈ LF1 := (Finset.mem_sort (· ≤ ·)).mpr hc
      have h1 := h c hcL
      have hsub := hF1_sub c hcL
      simp only [hsub, ↓reduceDIte] at h1
      exact h1
    · intro h c hcL
      have hc : c ∈ F1 := (Finset.mem_sort (· ≤ ·)).mp hcL
      have hsub := hF1_sub c hcL
      simp only [hsub, ↓reduceDIte]
      exact h c hc
  have hviol_iff : ∀ σ : Assignment V Q,
      violT (restrictAssign σ W) = true ↔ σ ∈ Φ.allViolSet T := by
    intro σ
    simp only [violT, List.all_eq_true, CSPFormula.mem_allViolSet_iff]
    constructor
    · intro h c hc
      have hcL : c ∈ LT := (Finset.mem_sort (· ≤ ·)).mpr hc
      have h1 := h c hcL
      have hsub := hT_sub c hcL
      simp only [hsub, ↓reduceDIte] at h1
      change !Φ.satisfies c σ = true at h1
      simpa using h1
    · intro h c hcL
      have hc : c ∈ T := (Finset.mem_sort (· ≤ ·)).mp hcL
      have hsub := hT_sub c hcL
      simp only [hsub, ↓reduceDIte]
      change !Φ.satisfies c σ = true
      simp [h c hc]
  -- Counting factor `K = Fintype.card ((v : {v : V // v ∉ W}) → Q v.1) > 0`.
  let K := Fintype.card ((v : {v : V // v ∉ W}) → Q v.1)
  have hKpos : (K : ℝ) ≠ 0 := by
    have : 0 < K := Fintype.card_pos
    exact_mod_cast ne_of_gt this
  let splitW : Assignment V Q ≃ LocalAssign V Q W × ((v : {v : V // v ∉ W}) → Q v.1) :=
    { toFun := fun σ => (restrictAssign σ W, fun v => σ v.1)
      invFun := fun ⟨τ, ρ⟩ v => if hv : v ∈ W then τ ⟨v, hv⟩ else ρ ⟨v, hv⟩
      left_inv := fun σ => by funext v; by_cases hv : v ∈ W <;> simp [restrictAssign, hv]
      right_inv := fun ⟨τ, ρ⟩ => by
        refine Prod.ext (funext fun ⟨v, hv⟩ => by simp [restrictAssign, hv])
          (funext fun ⟨v, hv⟩ => by simp [hv]) }
  have hcard_list : ∀ p : LocalAssign V Q W → Bool,
      ((Finset.univ : Finset (LocalAssign V Q W)).toList.filter p).length =
      (Finset.univ.filter (fun τ : LocalAssign V Q W => p τ = true)).card := by
    intro p
    rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
    congr 1; ext τ; simp
  have hcard_global : ∀ (E : Finset (Assignment V Q)) (p : LocalAssign V Q W → Bool),
      (∀ σ, p (restrictAssign σ W) = true ↔ σ ∈ E) →
      E.card = (Finset.univ.filter (fun τ : LocalAssign V Q W => p τ = true)).card * K := by
    intro E p hp
    have hbij : E.card =
        ((Finset.univ.filter (fun τ : LocalAssign V Q W => p τ = true)) ×ˢ
          (Finset.univ : Finset ((v : {v : V // v ∉ W}) → Q v.1))).card := by
      refine Finset.card_bij (fun σ _ => splitW σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          splitW]
        exact (hp σ).mpr hσ
      · intro σ₁ _ σ₂ _ h; exact splitW.injective h
      · intro ⟨τ, ρ⟩ hmem
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hmem
        refine ⟨splitW.symm (τ, ρ), ?_, splitW.apply_symm_apply (τ, ρ)⟩
        rw [← hp]
        have hres : restrictAssign (splitW.symm (τ, ρ)) W = τ := by
          funext ⟨v, hv⟩; simp [restrictAssign, splitW, hv]
        rwa [hres]
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hden := hcard_global (Φ.solSet F1) satF1 hsat_iff
  have hnum := hcard_global (Φ.allViolSet T ∩ Φ.solSet F1)
    (fun τ => satF1 τ && violT τ) (fun σ => by
      simp only [Bool.and_eq_true, Finset.mem_inter, hsat_iff, hviol_iff, and_comm])
  rw [hcard_list, hcard_list]
  unfold condProb
  rw [hnum, hden]
  push_cast
  field_simp [hKpos]

/-- Oracle-query and step bound for `evalCondProbAlg` (Proof of Lemma 7):
at most `(|T| + |free^(1)(T)|) * q^{k (|T| + |free^(1)(T)|)}`. -/
theorem queries_evalCondProbAlg_le [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {q k D : ℕ} (hq : ∀ v : V, Fintype.card (Q v) ≤ q)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (evalCondProbAlg Φ 𝒞 c₀ T).queries O ≤ (D * T.card + 1) * q ^ (k * (D * T.card + 1)) ∧
    (evalCondProbAlg Φ 𝒞 c₀ T).steps O ≤ (D * T.card + 1) * q ^ (k * (D * T.card + 1)) := by
  let F1 := freeOne Φ 𝒞 c₀ T
  let W := Φ.vblSet (T ∪ F1)
  let LT := T.sort (· ≤ ·)
  let LF1 := F1.sort (· ≤ ·)
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hT_sub : ∀ c ∈ LT, Φ.vbl c ⊆ W := fun _ hc =>
    Finset.subset_biUnion_of_mem Φ.vbl
      (Finset.mem_union_left F1 ((Finset.mem_sort (· ≤ ·)).mp hc))
  have hF1_sub : ∀ c ∈ LF1, Φ.vbl c ⊆ W := fun _ hc =>
    Finset.subset_biUnion_of_mem Φ.vbl
      (Finset.mem_union_right T ((Finset.mem_sort (· ≤ ·)).mp hc))
  -- Each local assignment incurs at most `LF1.length + LT.length = |F1| + |T|` queries and steps.
  have hfold_steps : ∀ (ls : List (LocalAssign V Q W))
      (init : OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) (ℕ × ℕ)),
      (ls.foldl (fun accAlg τ =>
        accAlg.bind fun ⟨n, d⟩ =>
          (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
            if okF1 then
              (checkAllViolAlg Φ W LT hT_sub τ).map fun okT =>
                (if okT then n + 1 else n, d + 1)
            else
              OracleAlg.pure (n, d)) init).steps O ≤
      init.steps O + ls.length * (LF1.length + LT.length) := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons τ tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      let nextAlg := init.bind fun ⟨n, d⟩ =>
        (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
          if okF1 then
            (checkAllViolAlg Φ W LT hT_sub τ).map fun okT =>
              (if okT then n + 1 else n, d + 1)
          else
            OracleAlg.pure (n, d)
      have h1 := ih nextAlg
      have hsat := steps_checkAllSatAlg_le Φ W LF1 hF1_sub τ O
      have hviol := steps_checkAllViolAlg_le Φ W LT hT_sub τ O
      have hstep_le : nextAlg.steps O ≤ init.steps O + (LF1.length + LT.length) := by
        simp only [nextAlg, OracleAlg.steps_bind]
        split_ifs
        · rw [OracleAlg.steps_map]; omega
        · rw [OracleAlg.steps_pure]; omega
      calc _ ≤ nextAlg.steps O + tl.length * (LF1.length + LT.length) := h1
        _ ≤ init.steps O + (LF1.length + LT.length) + tl.length * (LF1.length + LT.length) :=
            Nat.add_le_add_right hstep_le _
        _ = init.steps O + (tl.length + 1) * (LF1.length + LT.length) := by ring
  have hsteps_raw := hfold_steps (Finset.univ : Finset (LocalAssign V Q W)).toList
    (OracleAlg.pure (0, 0))
  simp only [OracleAlg.steps_pure, zero_add, Finset.length_toList, Finset.card_univ] at hsteps_raw
  -- Bound `LF1.length + LT.length ≤ D * |T| + 1` and `|LocalAssign V Q W| ≤ q^{k (D |T| + 1)}`.
  have hsum_len : LF1.length + LT.length ≤ D * T.card + 1 := by
    rw [Finset.length_sort, Finset.length_sort]
    exact card_freeOne_add_le Φ hD hT
  have hW_card : W.card ≤ k * (D * T.card + 1) := by
    have hTF1_sub : T ∪ F1 ⊆ 𝒞 := Finset.union_subset hT'.1
      (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset)
    have hcard_union : (T ∪ F1).card ≤ D * T.card + 1 := by
      calc (T ∪ F1).card ≤ T.card + F1.card := Finset.card_union_le T F1
        _ = F1.card + T.card := Nat.add_comm _ _
        _ ≤ D * T.card + 1 := card_freeOne_add_le Φ hD hT
    calc W.card = ((T ∪ F1).biUnion Φ.vbl).card := rfl
      _ ≤ ∑ c ∈ T ∪ F1, (Φ.vbl c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ T ∪ F1, k := Finset.sum_le_sum fun c hc => hk c (hTF1_sub hc)
      _ = (T ∪ F1).card * k := by simp
      _ = k * (T ∪ F1).card := Nat.mul_comm _ _
      _ ≤ k * (D * T.card + 1) := Nat.mul_le_mul_left k hcard_union
  have hassign_card : Fintype.card (LocalAssign V Q W) ≤ q ^ (k * (D * T.card + 1)) := by
    rw [Fintype.card_pi]
    calc ∏ v : {v : V // v ∈ W}, Fintype.card (Q v.1)
        ≤ ∏ _v : {v : V // v ∈ W}, q := Finset.prod_le_prod fun v _ => hq v.1
      _ = q ^ W.card := by simp
      _ ≤ q ^ (k * (D * T.card + 1)) := by
          cases q with
          | zero =>
            have h0 : Fintype.card (Q (Φ.vbl_nonempty c₀).choose) = 0 :=
              Nat.le_zero.mp (hq _)
            have hpos : 0 < Fintype.card (Q (Φ.vbl_nonempty c₀).choose) := Fintype.card_pos
            omega
          | succ q' => exact Nat.pow_le_pow_right (Nat.succ_pos q') hW_card
  have hsteps :
      (evalCondProbAlg Φ 𝒞 c₀ T).steps O ≤ (D * T.card + 1) * q ^ (k * (D * T.card + 1)) := by
    unfold evalCondProbAlg
    rw [OracleAlg.steps_map]
    calc _ ≤ Fintype.card (LocalAssign V Q W) * (LF1.length + LT.length) := hsteps_raw
      _ ≤ q ^ (k * (D * T.card + 1)) * (D * T.card + 1) := Nat.mul_le_mul hassign_card hsum_len
      _ = (D * T.card + 1) * q ^ (k * (D * T.card + 1)) := Nat.mul_comm _ _
  exact ⟨(OracleAlg.queries_le_steps _ O).trans hsteps, hsteps⟩

/-- Helper: fold a list of oracle algorithms multiplying `(1 - x)⁻¹` (with 1 arithmetic step per
factor). -/
noncomputable def prodRecipAlg {Q_t : Type*} {A_t : Q_t → Type*} :
    List (OracleAlg Q_t A_t ℝ) → OracleAlg Q_t A_t ℝ
  | [] => OracleAlg.pure 1
  | a :: tl =>
    a.bind fun x =>
      (prodRecipAlg tl).mapWithCost 1 fun prod => (1 - x)⁻¹ * prod

lemma run_prodRecipAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodRecipAlg L).run O = (L.map (fun a => (1 - a.run O)⁻¹)).prod := by
  induction L with
  | nil => simp [prodRecipAlg]
  | cons a tl ih =>
    simp [prodRecipAlg, OracleAlg.run_bind, OracleAlg.run_mapWithCost, ih]

lemma steps_prodRecipAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodRecipAlg L).steps O = (L.map (fun a => a.steps O + 1)).sum := by
  induction L with
  | nil => simp [prodRecipAlg]
  | cons a tl ih =>
    simp [prodRecipAlg, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, ih]
    omega

/-- Helper: sum a list of oracle algorithms (with 1 arithmetic step per term). -/
noncomputable def sumAlg {Q_t : Type*} {A_t : Q_t → Type*} :
    List (OracleAlg Q_t A_t ℝ) → OracleAlg Q_t A_t ℝ
  | [] => OracleAlg.pure 0
  | a :: tl =>
    a.bind fun x =>
      (sumAlg tl).mapWithCost 1 fun s => x + s

lemma run_sumAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (sumAlg L).run O = (L.map (fun a => a.run O)).sum := by
  induction L with
  | nil => simp [sumAlg]
  | cons a tl ih =>
    simp [sumAlg, OracleAlg.run_bind, OracleAlg.run_mapWithCost, ih]

lemma steps_sumAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (sumAlg L).steps O = (L.map (fun a => a.steps O + 1)).sum := by
  induction L with
  | nil => simp [sumAlg]
  | cons a tl ih =>
    simp [sumAlg, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, ih]
    omega

/-- Explicit recursive step-counted oracle algorithm `detMargEstAlg` implementing
`truncMargEst Φ 𝒞 c₀ L` (Section 4.1). -/
noncomputable def detMargEstAlg [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    ℕ → OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ
  | 0 => OracleAlg.pure 0
  | L + 1 =>
    let trees := ((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card ≤ L + 1)).toList
    sumAlg (trees.attach.map fun ⟨T, hT⟩ =>
      have hpos : 1 ≤ T.card := by
        have hmem := (Finset.mem_filter.mp (Finset.mem_toList.mp hT)).1
        exact ((mem_twoTrees_iff Φ 𝒞 c₀ T).mp hmem).2.2.1.card_pos
      (evalCondProbAlg Φ 𝒞 c₀ T).bind fun condVal =>
        let children : List (OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ) :=
          (List.finRange (nonFreeList Φ 𝒞 c₀ T).length).map fun i =>
            detMargEstAlg Φ (nonFreePrefix Φ 𝒞 c₀ T (i.1 + 1))
              ((nonFreeList Φ 𝒞 c₀ T)[i.1]'i.2) (L + 1 - T.card)
        (prodRecipAlg children).mapWithCost 2 fun prodVal =>
          (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal)
termination_by L => L
decreasing_by
  omega

/-- Exact agreement between `detMargEstAlg.run Φ.evalOracle` and `truncMargEst` under
Condition 1 (using Lemma 8 to identify `free(T)` and `free^(1)(T)` conditional probabilities). -/
theorem run_detMargEstAlg [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) (L : ℕ) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c ∈ 𝒟,
      (detMargEstAlg Φ 𝒟 c L).run Φ.evalOracle = truncMargEst Φ 𝒟 c L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro 𝒟 hDsub c hc
    cases L with
    | zero => simp [detMargEstAlg, truncMargEst]
    | succ M =>
      rw [detMargEstAlg, run_sumAlg, truncMargEst_succ]
      have hDlll := h.mono hDsub
      let S := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
      have hmap_sum :
          (S.toList.attach.map fun (x : {T // T ∈ S.toList}) =>
            let T := x.1
            ((evalCondProbAlg Φ 𝒟 c T).bind fun condVal =>
              (prodRecipAlg ((List.finRange (nonFreeList Φ 𝒟 c T).length).map fun i =>
                detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                  ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))).mapWithCost 2
                fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal).run
              Φ.evalOracle).sum =
          ∑ T ∈ S,
            (-1 : ℝ) ^ (T.card - 1) *
              condProb (Φ.allViolSet T) (Φ.solSet (freeConstraints Φ 𝒟 c T)) *
              ∏ i : Fin (nonFreeList Φ 𝒟 c T).length,
                (1 - truncMargEst Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                  ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))⁻¹ := by
        rw [← list_sum_map_toList S]
        have hattach : ∀ (l : List (Finset C)) (f : Finset C → ℝ)
            (g : {T // T ∈ l} → ℝ), (∀ x : {T // T ∈ l}, g x = f x.1) →
            (l.attach.map g).sum = (l.map f).sum := by
          intro l f g hfg
          have : l.attach.map g = l.attach.map (fun x => f x.1) :=
            List.map_congr_left fun x _ => hfg x
          rw [this, List.map_attach_eq_pmap, List.pmap_eq_map]
        refine hattach S.toList _ _ fun ⟨T, hT⟩ => ?_
        have hTS : T ∈ S := Finset.mem_toList.mp hT
        have hT2 : T ∈ Φ.twoTrees 𝒟 c := (Finset.mem_filter.mp hTS).1
        have hTpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒟 c T).mp hT2).2.2.1.card_pos
        simp only [OracleAlg.run_bind, OracleAlg.run_mapWithCost,
          run_evalCondProbAlg, run_prodRecipAlg, List.map_map]
        have hcut_pos : 0 < Φ.partitionFun (𝒟 \ Φ.inclNbrTwo 𝒟 T) :=
          Φ.partitionFun_pos_of_countingLLL (hDlll.mono Finset.sdiff_subset)
        rw [condProb_allViolSet_free_eq_freeOne Φ hT2 hcut_pos]
        congr 1
        rw [list_map_finRange_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsub : nonFreePrefix Φ 𝒟 c T (i.1 + 1) ⊆ 𝒟 := by
          refine Finset.union_subset Finset.sdiff_subset ?_
          intro x hx
          have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hx)
          exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).1
        have hmem : ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) ∈ nonFreePrefix Φ 𝒟 c T (i.1 + 1) := by
          refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
          have hlt : i.1 < ((nonFreeList Φ 𝒟 c T).take (i.1 + 1)).length := by
            rw [List.length_take]; omega
          have hget : ((nonFreeList Φ 𝒟 c T).take (i.1 + 1))[i.1]'hlt =
              (nonFreeList Φ 𝒟 c T)[i.1]'i.2 := List.getElem_take
          rw [← hget]; exact List.getElem_mem hlt
        rw [Function.comp_apply,
          ih (M + 1 - T.card) (by omega) _ (Finset.Subset.trans hsub hDsub) _ hmem]
      rw [List.map_map]
      exact hmap_sum

/-- **Lemma 7 (`lem:ratio-2-tree-efficiency`)**:
for `q ≥ 2`, `k ≥ 2`, `D ≥ 1`, every invocation `detMargEstAlg Φ 𝒟 c L` uses at most
`B^L ≤ q^(7 * k * D * L)` oracle queries and steps (`B = 32 * (D + 1)^4 * q^(2 * k * D)`). -/
theorem steps_detMargEstAlg_le [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
    [Finite C] [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {q k D : ℕ} (hq2 : 2 ≤ q) (hk2 : 2 ≤ k) (hD1 : 1 ≤ D)
    (hq : ∀ v : V, Fintype.card (Q v) ≤ q)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (O : ∀ _ : CSPEvalQuery Φ, Bool) (L : ℕ) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c ∈ 𝒟,
      (detMargEstAlg Φ 𝒟 c L).steps O ≤ q ^ (7 * k * D * L) ∧
      (detMargEstAlg Φ 𝒟 c L).queries O ≤ q ^ (7 * k * D * L) := by
  let B : ℕ := 32 * (D + 1) ^ 4 * q ^ (2 * k * D)
  have hB_le_q : B ≤ q ^ (7 * k * D) := by
    have hD_pow : D + 1 ≤ 2 ^ D := by
      clear hD1 hk2 hq2 hq hk hD
      induction D with
      | zero => simp
      | succ d ih => rw [pow_succ]; omega
    have h4 : (D + 1) ^ 4 ≤ q ^ (4 * D) := by
      calc (D + 1) ^ 4 ≤ (2 ^ D) ^ 4 := Nat.pow_le_pow_left hD_pow 4
        _ = 2 ^ (4 * D) := by rw [← pow_mul, mul_comm]
        _ ≤ q ^ (4 * D) := Nat.pow_le_pow_left hq2 _
    have h32 : 32 ≤ q ^ (5 * D) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (5 * D) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q ^ (5 * D) := Nat.pow_le_pow_left hq2 _
    have hexp : 5 * D + 4 * D + 2 * k * D ≤ 7 * k * D := by nlinarith
    calc B = 32 * (D + 1) ^ 4 * q ^ (2 * k * D) := rfl
      _ ≤ q ^ (5 * D) * q ^ (4 * D) * q ^ (2 * k * D) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h32 h4)
      _ = q ^ (5 * D + 4 * D + 2 * k * D) := by rw [← pow_add, ← pow_add]
      _ ≤ q ^ (7 * k * D) := Nat.pow_le_pow_right (by omega) hexp
  suffices hsteps : ∀ L : ℕ, ∀ 𝒟 ⊆ 𝒞, ∀ c ∈ 𝒟, (detMargEstAlg Φ 𝒟 c L).steps O ≤ B ^ L by
    intro 𝒟 hDsub c hc
    have hs : (detMargEstAlg Φ 𝒟 c L).steps O ≤ q ^ (7 * k * D * L) := by
      calc (detMargEstAlg Φ 𝒟 c L).steps O ≤ B ^ L := hsteps L 𝒟 hDsub c hc
        _ ≤ (q ^ (7 * k * D)) ^ L := Nat.pow_le_pow_left hB_le_q L
        _ = q ^ (7 * k * D * L) := (pow_mul _ _ _).symm
    exact ⟨hs, (OracleAlg.queries_le_steps _ O).trans hs⟩
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro 𝒟 hDsub c hc
    cases L with
    | zero => simp [detMargEstAlg]
    | succ M =>
      have hD_𝒟 : ∀ u ∈ 𝒟, Φ.depDeg 𝒟 u ≤ D :=
        fun u hu => (Φ.depDeg_mono hDsub u).trans (hD u (hDsub hu))
      have hk_𝒟 : ∀ u ∈ 𝒟, (Φ.vbl u).card ≤ k :=
        fun u hu => hk u (hDsub hu)
      let S := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
      rw [detMargEstAlg, steps_sumAlg]
      have htree_step : ∀ T ∈ S,
          ((evalCondProbAlg Φ 𝒟 c T).bind fun condVal =>
            (prodRecipAlg ((List.finRange (nonFreeList Φ 𝒟 c T).length).map fun i =>
              detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))).mapWithCost 2
              fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal).steps O + 1 ≤
          2 * (D * T.card + 1) * q ^ (k * (D * T.card + 1)) +
            2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) + 4 := by
        intro T hTS
        have hT2 := (Finset.mem_filter.mp hTS).1
        have hTpos : 1 ≤ T.card := ((mem_twoTrees_iff Φ 𝒟 c T).mp hT2).2.2.1.card_pos
        rw [OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, steps_prodRecipAlg, List.map_map]
        have heval := (queries_evalCondProbAlg_le Φ hq hk_𝒟 hD_𝒟 hT2 O).2
        have hlen := nonFreeList_length_le Φ hD_𝒟 hT2
        have hlen2 : (nonFreeList Φ 𝒟 c T).length ≤ (D + 1) ^ 2 * T.card := by
          have : (D + 1) ^ 2 * T.card = (D ^ 2 + 2 * D + 1) * T.card := by ring
          have : D ^ 2 * T.card + T.card - 1 ≤ D ^ 2 * T.card + T.card := Nat.sub_le _ _
          nlinarith
        have hchildren_le :
            ((List.finRange (nonFreeList Φ 𝒟 c T).length).map
              ((fun a => a.steps O + 1) ∘ fun i =>
                detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                  ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))).sum ≤
            (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1) := by
          have h1 : ∀ i ∈ List.finRange (nonFreeList Φ 𝒟 c T).length,
              (detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card)).steps O + 1 ≤
              B ^ (M + 1 - T.card) + 1 := by
            intro i _
            have hsub : nonFreePrefix Φ 𝒟 c T (i.1 + 1) ⊆ 𝒟 := by
              refine Finset.union_subset Finset.sdiff_subset ?_
              intro x hx
              have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hx)
              exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).1
            have hmem : ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) ∈ nonFreePrefix Φ 𝒟 c T (i.1 + 1) := by
              refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
              have hlt : i.1 < ((nonFreeList Φ 𝒟 c T).take (i.1 + 1)).length := by
                rw [List.length_take]; omega
              have hget : ((nonFreeList Φ 𝒟 c T).take (i.1 + 1))[i.1]'hlt =
                  (nonFreeList Φ 𝒟 c T)[i.1]'i.2 := List.getElem_take
              rw [← hget]; exact List.getElem_mem hlt
            exact Nat.add_le_add_right
              (ih (M + 1 - T.card) (by omega) _ (Finset.Subset.trans hsub hDsub) _ hmem) 1
          calc _ ≤ ((List.finRange (nonFreeList Φ 𝒟 c T).length).map
                (fun _ => B ^ (M + 1 - T.card) + 1)).sum := List.sum_le_sum fun i hi => h1 i hi
            _ = (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1) := by
                simp [List.map_const', List.sum_replicate, List.length_finRange]
        have hBpos : 1 ≤ B ^ (M + 1 - T.card) := Nat.one_le_pow _ _ (by positivity)
        have hchild2 : (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1) ≤
            2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) := by
          have : B ^ (M + 1 - T.card) + 1 ≤ 2 * B ^ (M + 1 - T.card) := by omega
          calc (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1)
              ≤ ((D + 1) ^ 2 * T.card) * (2 * B ^ (M + 1 - T.card)) := Nat.mul_le_mul hlen2 this
            _ = 2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) := by ring
        have heval2 : (D * T.card + 1) * q ^ (k * (D * T.card + 1)) ≤
            2 * (D * T.card + 1) * q ^ (k * (D * T.card + 1)) := by
          rw [mul_assoc 2]
          exact Nat.le_mul_of_pos_left _ (by norm_num)
        omega
      -- Convert the list sum to a Finset sum over `S`.
      have hsum_S :
          (S.toList.attach.map fun (x : {T // T ∈ S.toList}) =>
            let T := x.1
            ((evalCondProbAlg Φ 𝒟 c T).bind fun condVal =>
              (prodRecipAlg ((List.finRange (nonFreeList Φ 𝒟 c T).length).map fun i =>
                detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                  ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))).mapWithCost 2
                fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal).steps O + 1).sum ≤
          ∑ T ∈ S, (2 * (D * T.card + 1) * q ^ (k * (D * T.card + 1)) +
            2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) + 4) := by
        rw [← list_sum_map_toList S]
        have hle_list :
            (S.toList.attach.map fun (x : {T // T ∈ S.toList}) =>
              let T := x.1
              ((evalCondProbAlg Φ 𝒟 c T).bind fun condVal =>
                (prodRecipAlg ((List.finRange (nonFreeList Φ 𝒟 c T).length).map fun i =>
                  detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                    ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))).mapWithCost 2
                  fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal).steps O + 1).sum ≤
            (S.toList.attach.map fun (x : {T // T ∈ S.toList}) =>
              let T := x.1
              2 * (D * T.card + 1) * q ^ (k * (D * T.card + 1)) +
                2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) + 4).sum :=
          List.sum_le_sum fun x _ => htree_step x.1 (Finset.mem_toList.mp x.2)
        simpa [List.map_attach_eq_pmap, List.pmap_eq_map] using hle_list
      have hcard_t : ∀ t : ℕ, 1 ≤ t →
          ((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card ≤ (3 * D ^ 2) ^ (t - 1) := by
        intro t ht
        have hr := card_twoTrees_size_le_exp Φ hD_𝒟 c ht
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hle : (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) ≤ ((3 * D ^ 2 : ℕ) : ℝ) ^ (t - 1) := by
          push_cast; exact pow_le_pow_left₀ (by positivity) (by gcongr) _
        have hcomb : (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) ≤
            (((3 * D ^ 2) ^ (t - 1) : ℕ) : ℝ) := by simpa using hr.trans hle
        exact_mod_cast hcomb
      have hr_le_2pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r := by
        intro r; induction r with
        | zero => simp
        | succ m ih => rw [pow_succ]; omega
      have hterm_t : ∀ t ∈ Finset.Icc 1 (M + 1),
          (3 * D ^ 2) ^ (t - 1) *
            (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
              2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) * 2 ^ t ≤ B ^ (M + 1) := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        simp only [Nat.succ_eq_add_one] at ht ⊢
        simp only [Nat.add_sub_cancel]
        have hqpow_le : q ^ (k * (D * (r + 1) + 1)) ≤ (q ^ (2 * k * D)) ^ (r + 1) := by
          rw [← pow_mul]
          have hexp : k * (D * (r + 1) + 1) ≤ 2 * k * D * (r + 1) := by
            have h1 : D * (r + 1) + 1 ≤ 2 * D * (r + 1) := by nlinarith [hD1]
            calc k * (D * (r + 1) + 1) ≤ k * (2 * D * (r + 1)) := Nat.mul_le_mul_left k h1
              _ = 2 * k * D * (r + 1) := by ring
          exact Nat.pow_le_pow_right (by omega) hexp
        have hDt_le : D * (r + 1) + 1 ≤ (D + 1) * (r + 1) := by nlinarith
        have h4_le : 4 ≤ 4 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) := by
          have : 1 ≤ B ^ (M + 1 - (r + 1)) := Nat.one_le_pow _ _ (by positivity)
          have : 1 ≤ (D + 1) ^ 2 * (r + 1) := by nlinarith
          nlinarith
        have hsplit_B : B ^ (M + 1) = B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le ht.2]
        have hBpos : 1 ≤ B ^ (M + 1 - (r + 1)) := Nat.one_le_pow _ _ (by positivity)
        have hqpos : 1 ≤ (q ^ (2 * k * D)) ^ (r + 1) := Nat.one_le_pow _ _ (by positivity)
        have h12_le : 12 * D ^ 2 ≤ 32 * (D + 1) ^ 4 := by nlinarith
        have hpart1 :
            2 * ((3 * D ^ 2) ^ r * (2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1))) *
              2 ^ (r + 1)) ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by
          have hcoef : 8 * (D + 1) ≤ 32 * (D + 1) ^ 4 := by nlinarith
          calc 2 * ((3 * D ^ 2) ^ r * (2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1))) *
                  2 ^ (r + 1))
              ≤ 2 * ((3 * D ^ 2) ^ r * (2 * ((D + 1) * (r + 1)) * (q ^ (2 * k * D)) ^ (r + 1)) *
                  2 ^ (r + 1)) := by gcongr
            _ = 8 * (D + 1) * ((3 * D ^ 2) ^ r * 2 ^ r * (r + 1)) *
                  (q ^ (2 * k * D)) ^ (r + 1) := by
                rw [pow_succ]; ring
            _ ≤ 8 * (D + 1) * ((3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r) * (q ^ (2 * k * D)) ^ (r + 1) := by
                gcongr; exact hr_le_2pow r
            _ = 8 * (D + 1) * (12 * D ^ 2) ^ r * (q ^ (2 * k * D)) ^ (r + 1) := by
                have : (3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r = (12 * D ^ 2) ^ r := by
                  rw [← mul_pow, ← mul_pow]; congr 1; ring
                rw [this]
            _ ≤ (32 * (D + 1) ^ 4) * (32 * (D + 1) ^ 4) ^ r * (q ^ (2 * k * D)) ^ (r + 1) := by
                gcongr
            _ = B ^ (r + 1) := by rw [← pow_succ', ← mul_pow]
            _ ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := Nat.le_mul_of_pos_right _ hBpos
        have hpart2 :
            2 * ((3 * D ^ 2) ^ r * (6 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) *
              2 ^ (r + 1)) ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by
          have hcoef : 24 * (D + 1) ^ 2 ≤ 32 * (D + 1) ^ 4 := by nlinarith
          calc 2 * ((3 * D ^ 2) ^ r * (6 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) *
                  2 ^ (r + 1))
              = 24 * (D + 1) ^ 2 * ((3 * D ^ 2) ^ r * 2 ^ r * (r + 1)) *
                  B ^ (M + 1 - (r + 1)) := by
                rw [pow_succ]; ring
            _ ≤ 24 * (D + 1) ^ 2 * ((3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r) * B ^ (M + 1 - (r + 1)) := by
                gcongr; exact hr_le_2pow r
            _ = 24 * (D + 1) ^ 2 * (12 * D ^ 2) ^ r * B ^ (M + 1 - (r + 1)) := by
                have : (3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r = (12 * D ^ 2) ^ r := by
                  rw [← mul_pow, ← mul_pow]; congr 1; ring
                rw [this]
            _ ≤ (32 * (D + 1) ^ 4) * (32 * (D + 1) ^ 4) ^ r * B ^ (M + 1 - (r + 1)) := by
                gcongr
            _ = (32 * (D + 1) ^ 4) ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by rw [← pow_succ']
            _ ≤ ((32 * (D + 1) ^ 4) ^ (r + 1) * (q ^ (2 * k * D)) ^ (r + 1)) *
                  B ^ (M + 1 - (r + 1)) :=
                Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hqpos)
            _ = B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by rw [← mul_pow]
        have hcomb :
            2 * ((3 * D ^ 2) ^ r *
              (2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1)) +
                2 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) + 4) * 2 ^ (r + 1)) ≤
            2 * (B ^ (r + 1) * B ^ (M + 1 - (r + 1))) := by
          have hmid :
              2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1)) +
                2 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) + 4 ≤
              2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1)) +
                6 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) := by
            have h6 : 2 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) +
                4 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) =
                6 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) := by ring
            omega
          calc _ ≤ 2 * ((3 * D ^ 2) ^ r *
                (2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1)) +
                  6 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) * 2 ^ (r + 1)) := by gcongr
            _ = 2 * ((3 * D ^ 2) ^ r * (2 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1))) *
                  2 ^ (r + 1)) +
                2 * ((3 * D ^ 2) ^ r * (6 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) *
                  2 ^ (r + 1)) := by ring
            _ ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) + B ^ (r + 1) * B ^ (M + 1 - (r + 1)) :=
                Nat.add_le_add hpart1 hpart2
            _ = 2 * (B ^ (r + 1) * B ^ (M + 1 - (r + 1))) := by ring
        rw [hsplit_B]
        omega
      -- Group `S` by `T.card ∈ Icc 1 (M + 1)` and sum geometric weights `1 / 2^t`.
      have hmaps : ∀ T ∈ S, T.card ∈ Finset.Icc 1 (M + 1) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_Icc]
        exact ⟨((mem_twoTrees_iff Φ 𝒟 c T).mp hT.1).2.2.1.card_pos, hT.2⟩
      have hgroup :
          ∑ T ∈ S, (2 * (D * T.card + 1) * q ^ (k * (D * T.card + 1)) +
            2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) + 4) ≤
          ∑ t ∈ Finset.Icc 1 (M + 1),
            (3 * D ^ 2) ^ (t - 1) *
              (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
                2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mem_Icc] at ht
        have hfib_sub : S.filter (fun T => T.card = t) ⊆
            (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) := by
          intro T hT; rw [Finset.mem_filter] at hT ⊢
          exact ⟨(Finset.mem_filter.mp hT.1).1, hT.2⟩
        calc ∑ T ∈ S.filter (fun T => T.card = t),
              (2 * (D * T.card + 1) * q ^ (k * (D * T.card + 1)) +
                2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) + 4)
            = ∑ _T ∈ S.filter (fun T => T.card = t),
                (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
                  2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) :=
              Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
          _ = (S.filter (fun T => T.card = t)).card *
                (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
                  2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) := by simp
          _ ≤ (3 * D ^ 2) ^ (t - 1) *
                (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
                  2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) :=
              Nat.mul_le_mul_right _ ((Finset.card_le_card hfib_sub).trans (hcard_t t ht.1))
      -- Sum `B^(M+1) / 2^t` over `t ∈ Icc 1 (M+1)` in `ℝ`, which is `≤ B^(M+1)`.
      have hreal : ((∑ t ∈ Finset.Icc 1 (M + 1),
          (3 * D ^ 2) ^ (t - 1) *
            (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
              2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) : ℕ) : ℝ) ≤ (B ^ (M + 1) : ℝ) := by
        push_cast
        calc ∑ t ∈ Finset.Icc 1 (M + 1),
              ((3 * D ^ 2 : ℝ) ^ (t - 1) *
                (2 * ((D : ℝ) * t + 1) * (q : ℝ) ^ (k * (D * t + 1)) +
                  2 * ((D : ℝ) + 1) ^ 2 * t * (B : ℝ) ^ (M + 1 - t) + 4))
            ≤ ∑ t ∈ Finset.Icc 1 (M + 1), (B : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ t) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hnat := hterm_t t ht
              have hcast : ((3 * D ^ 2 : ℝ) ^ (t - 1) *
                  (2 * ((D : ℝ) * t + 1) * (q : ℝ) ^ (k * (D * t + 1)) +
                    2 * ((D : ℝ) + 1) ^ 2 * t * (B : ℝ) ^ (M + 1 - t) + 4)) * (2 : ℝ) ^ t ≤
                  (B : ℝ) ^ (M + 1) := by exact_mod_cast hnat
              rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
              exact hcast
          _ = (B : ℝ) ^ (M + 1) * ∑ t ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ t := by
              rw [Finset.mul_sum]
          _ ≤ (B : ℝ) ^ (M + 1) * 1 := by
              have hgeom : ∑ t ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ t ≤ 1 := by
                have hshift : ∑ t ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ t =
                    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
                  · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
                  · intro t₁ h₁ t₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro t ht
                    rw [Finset.mem_Icc] at ht
                    cases t with
                    | zero => omega
                    | succ k => simp [pow_succ']
                rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
                have hsimp :
                    (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1)) =
                      1 - (1 / 2 : ℝ) ^ (M + 1) := by ring
                rw [hsimp]
                linarith
              exact mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (B : ℝ) ^ (M + 1) := mul_one _
      have hnat_final :
          ∑ t ∈ Finset.Icc 1 (M + 1),
            (3 * D ^ 2) ^ (t - 1) *
              (2 * (D * t + 1) * q ^ (k * (D * t + 1)) +
                2 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) ≤ B ^ (M + 1) := by
        exact_mod_cast hreal
      have hlist_eq :
          ((S.toList.attach.map fun (x : {T // T ∈ S.toList}) =>
            let T := x.1
            (evalCondProbAlg Φ 𝒟 c T).bind fun condVal =>
              (prodRecipAlg ((List.finRange (nonFreeList Φ 𝒟 c T).length).map fun i =>
                detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
                  ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card))).mapWithCost 2
                fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal).map
              (fun a => a.steps O + 1)).sum ≤
            B ^ (M + 1) := by
        rw [List.map_map]
        exact (hsum_S.trans hgroup).trans hnat_final
      simpa [S] using hlist_eq

/-- Truncation budget `L = ⌈log_{1.1}(40 m / ε)⌉` from Section 4.2 (0 when `m = 0`). -/
@[expose] noncomputable def detCountBudget (m : ℕ) (ε : ℝ) : ℕ :=
  if m = 0 then 0 else Nat.ceil (Real.log (40 * (m : ℝ) / ε) / Real.log 1.1)

/-- Helper: fold a list of oracle algorithms multiplying `(1 - x)`. -/
noncomputable def prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*} :
    List (OracleAlg Q_t A_t ℝ) → OracleAlg Q_t A_t ℝ
  | [] => OracleAlg.pure 1
  | a :: tl =>
    a.bind fun x =>
      (prodOneSubAlg tl).mapWithCost 1 fun prod => (1 - x) * prod

lemma run_prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodOneSubAlg L).run O = (L.map (fun a => 1 - a.run O)).prod := by
  induction L with
  | nil => simp [prodOneSubAlg]
  | cons a tl ih =>
    simp [prodOneSubAlg, OracleAlg.run_bind, OracleAlg.run_mapWithCost, ih]

lemma steps_prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodOneSubAlg L).steps O = (L.map (fun a => a.steps O + 1)).sum := by
  induction L with
  | nil => simp [prodOneSubAlg]
  | cons a tl ih =>
    simp [prodOneSubAlg, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, ih]
    omega

/-- Explicit deterministic approximate counting oracle algorithm `detCountAlg` (Theorem 1.1). -/
noncomputable def detCountAlg [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (ε : ℝ) :
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ :=
  let cs := 𝒞.sort (· ≤ ·)
  let L := detCountBudget cs.length ε
  let factors : List (OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ) :=
    (List.finRange cs.length).map fun i =>
      detMargEstAlg Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L
  (prodOneSubAlg factors).mapWithCost 1 fun p => (Fintype.card (Assignment V Q) : ℝ) * p

/-- Telescoping partition function identity Eq. (22):
`Z(𝒞) = (∏_{v ∈ V} |Q_v|) * ∏_{i=1}^m (1 - r_{𝒞_i, c_i})`. -/
theorem partitionFun_eq_prod_one_sub_marginal [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟) :
    let cs := 𝒞.sort (· ≤ ·)
    (Φ.partitionFun 𝒞 : ℝ) =
      (Fintype.card (Assignment V Q) : ℝ) *
        ∏ i : Fin cs.length,
          (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)) := by
  intro cs
  have hnodup : cs.Nodup := Finset.sort_nodup 𝒞 (· ≤ ·)
  have hdisj : ∀ c ∈ cs, c ∉ (∅ : Finset C) := fun _ _ => Finset.notMem_empty _
  have hsub : ∀ i ≤ cs.length, (∅ : Finset C) ∪ (cs.take i).toFinset ⊆ 𝒞 := by
    intro i _ x hx
    simp only [Finset.empty_union, List.mem_toFinset] at hx
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)
  have htele := telescoping_partitionFun_ratio Φ ∅ cs hnodup hdisj
    (fun i hi => hpos _ (hsub i hi))
  have hunion : (∅ : Finset C) ∪ cs.toFinset = 𝒞 := by
    ext x; simp [cs]
  rw [hunion, Φ.partitionFun_empty, Finset.prod_inv_distrib] at htele
  have hZpos : (Φ.partitionFun 𝒞 : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (hpos 𝒞 Finset.Subset.rfl)
  have hprod_ne : ∏ i : Fin cs.length,
      (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [Φ.one_sub_marginalViolProb]
    have h1 : 0 < Φ.partitionFun ((cs.take (i.1 + 1)).toFinset) := by
      have hsub_i := hsub (i.1 + 1) (by omega)
      rw [Finset.empty_union] at hsub_i
      exact hpos _ hsub_i
    have h2 : 0 < Φ.partitionFun (((cs.take (i.1 + 1)).toFinset).erase (cs[i.1]'i.2)) := by
      have hsub_i := hsub (i.1 + 1) (by omega)
      rw [Finset.empty_union] at hsub_i
      exact hpos _ (Finset.Subset.trans (Finset.erase_subset _ _) hsub_i)
    exact div_ne_zero (by exact_mod_cast ne_of_gt h1) (by exact_mod_cast ne_of_gt h2)
  have htele' : (Fintype.card (Assignment V Q) : ℝ) / (Φ.partitionFun 𝒞 : ℝ) =
      (∏ i : Fin cs.length,
        (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)))⁻¹ := by
    simpa only [Finset.empty_union] using htele
  rw [div_eq_iff hZpos] at htele'
  have hmul : (Fintype.card (Assignment V Q) : ℝ) *
      ∏ i : Fin cs.length,
        (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)) =
      (Φ.partitionFun 𝒞 : ℝ) := by
    rw [htele']
    field_simp [hprod_ne]
  exact hmul.symm

/-- Mean-value log-ratio bound: for `a, b ∈ [-2p, 2p]` with `2p < 1`,
`|log((1 - a) / (1 - b))| ≤ |a - b| / (1 - 2p)`. -/
private lemma abs_log_div_one_sub_le {t a b : ℝ} (ht : t < 1)
    (ha : a ≤ t) (hb : b ≤ t) :
    |Real.log ((1 - a) / (1 - b))| ≤ |a - b| / (1 - t) := by
  have ha_pos : 0 < 1 - a := by linarith
  have hb_pos : 0 < 1 - b := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos)]
  -- For `0 < u ≤ v`, `log v - log u = log (v / u) ≤ v / u - 1 = (v - u) / u ≤ (v - u) / (1 - t)`.
  have hlog_le : ∀ u v : ℝ, 1 - t ≤ u → u ≤ v → Real.log v - Real.log u ≤ (v - u) / (1 - t) := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le h1t_pos hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    rw [← Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)]
    have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have h2 : v / u - 1 = (v - u) / u := by field_simp [ne_of_gt hu_pos]
    have h3 : (v - u) / u ≤ (v - u) / (1 - t) :=
      div_le_div_of_nonneg_left (by linarith) h1t_pos hu
    linarith
  rw [abs_le]
  rcases le_total a b with hab | hba
  · have hpos : 0 ≤ Real.log (1 - a) - Real.log (1 - b) :=
      sub_nonneg.mpr (Real.log_le_log hb_pos (by linarith))
    have hupper := hlog_le (1 - b) (1 - a) (by linarith) (by linarith)
    have hnum : (1 - a - (1 - b)) / (1 - t) = (b - a) / (1 - t) := by ring
    have hnn : 0 ≤ (b - a) / (1 - t) := div_nonneg (by linarith) h1t_pos.le
    have habs : |a - b| = b - a := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    constructor <;> linarith
  · have hnonpos : Real.log (1 - a) - Real.log (1 - b) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log ha_pos (by linarith))
    have hupper := hlog_le (1 - a) (1 - b) (by linarith) (by linarith)
    have hnum : (1 - b - (1 - a)) / (1 - t) = (a - b) / (1 - t) := by ring
    have hnn : 0 ≤ (a - b) / (1 - t) := div_nonneg (by linarith) h1t_pos.le
    have habs : |a - b| = a - b := abs_of_nonneg (by linarith)
    rw [habs]
    constructor <;> linarith

/-- Constraint count bound `m ≤ n (D + 1)` from Section 1 (`main.tex:634`). -/
theorem card_constraints_le_card_vars_mul [Fintype V] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    𝒞.card ≤ Fintype.card V * (D + 1) := by
  -- Every constraint `c ∈ 𝒞` chooses a representative variable `v(c) ∈ Φ.vbl c`.
  -- Any two constraints choosing the same variable `v` share `v`, so they are adjacent in `G(𝒞)`,
  -- hence at most `D + 1` constraints choose `v`.
  let rep : C → V := fun c => (Φ.vbl_nonempty c).choose
  have hrep_mem : ∀ c : C, rep c ∈ Φ.vbl c := fun c => (Φ.vbl_nonempty c).choose_spec
  have hfiber : ∀ v : V, (𝒞.filter (fun c => rep c = v)).card ≤ D + 1 := by
    intro v
    by_cases hne : (𝒞.filter (fun c => rep c = v)).Nonempty
    · rcases hne with ⟨c₀, hc₀⟩
      have hc₀C : c₀ ∈ 𝒞 := (Finset.mem_filter.mp hc₀).1
      have hc₀v : rep c₀ = v := (Finset.mem_filter.mp hc₀).2
      have hsub : (𝒞.filter (fun c => rep c = v)).erase c₀ ⊆
          𝒞.filter (fun c => (Φ.depGraph 𝒞).Adj c₀ c) := by
        intro c hc
        rw [Finset.mem_erase, Finset.mem_filter] at hc
        rw [Finset.mem_filter]
        exact ⟨hc.2.1, hc₀C, hc.2.1, hc.1.symm,
          ⟨v, Finset.mem_inter.mpr ⟨hc₀v ▸ hrep_mem c₀, hc.2.2 ▸ hrep_mem c⟩⟩⟩
      have h1 := (Finset.card_le_card hsub).trans (hD c₀ hc₀C)
      rw [Finset.card_erase_of_mem hc₀] at h1
      have hpos : 1 ≤ (𝒞.filter (fun c => rep c = v)).card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc 𝒞.card
      = ∑ v : V, (𝒞.filter (fun c => rep c = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext c; simp
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ ≤ ∑ _v : V, (D + 1) := Finset.sum_le_sum fun v _ => hfiber v
    _ = Fintype.card V * (D + 1) := by simp

/-- **Theorem 1.1 (`thm:fptas-counting-LLL`, Deterministic Approximate Counting)**:
given a CSP formula `Φ` satisfying Condition 1 (`4 e p (D+1)^2 ≤ 1`) with `q ≥ 2`, `k ≥ 2`, `D ≥ 1`,
access to the evaluation oracle `Φ.evalOracle`, and `0 < ε < 1`, the deterministic oracle
algorithm `detCountAlg Φ 𝒞 ε` outputs an estimate `Ẑ` satisfying
`(1 - ε) Z(𝒞) ≤ Ẑ ≤ (1 + ε) Z(𝒞)`,
using at most `1 + m * (q^(7 k D L) + 1)` worst-case oracle queries and steps
(which is `(n D / ε)^{O(k D log q)}` since `m ≤ n (D + 1)` and `L = ⌈log_{1.1}(40 m / ε)⌉`). -/
theorem deterministic_approximate_counting [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {q k D : ℕ} (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (hq : ∀ v : V, Fintype.card (Q v) ≤ q)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Zhat := (detCountAlg Φ 𝒞 ε).run Φ.evalOracle
    let L := detCountBudget 𝒞.card ε
    (1 - ε) * (Φ.partitionFun 𝒞 : ℝ) ≤ Zhat ∧
    Zhat ≤ (1 + ε) * (Φ.partitionFun 𝒞 : ℝ) ∧
    (∀ O : ∀ _ : CSPEvalQuery Φ, Bool,
      (detCountAlg Φ 𝒞 ε).queries O ≤ 1 + 𝒞.card * (q ^ (7 * k * D * L) + 1) ∧
      (detCountAlg Φ 𝒞 ε).steps O ≤ 1 + 𝒞.card * (q ^ (7 * k * D * L) + 1)) := by
  intro Zhat L
  classical
  let cs := 𝒞.sort (· ≤ ·)
  have hcs_len : cs.length = 𝒞.card := Finset.length_sort (· ≤ ·)
  have hL_eq : detCountBudget cs.length ε = L :=
    congrArg (fun m => detCountBudget m ε) hcs_len
  have hZpos : 0 < (Φ.partitionFun 𝒞 : ℝ) :=
    Nat.cast_pos.mpr (Φ.partitionFun_pos_of_countingLLL h)
  -- First prove the worst-case oracle-query and step bounds for EVERY oracle `O`.
  have hcost : ∀ O : ∀ _ : CSPEvalQuery Φ, Bool,
      (detCountAlg Φ 𝒞 ε).queries O ≤ 1 + 𝒞.card * (q ^ (7 * k * D * L) + 1) ∧
      (detCountAlg Φ 𝒞 ε).steps O ≤ 1 + 𝒞.card * (q ^ (7 * k * D * L) + 1) := by
    intro O
    have hsteps : (detCountAlg Φ 𝒞 ε).steps O ≤ 1 + 𝒞.card * (q ^ (7 * k * D * L) + 1) := by
      unfold detCountAlg
      rw [OracleAlg.steps_mapWithCost, steps_prodOneSubAlg, List.map_map]
      have hsum_le :
          ((List.finRange cs.length).map
            ((fun a => a.steps O + 1) ∘ fun i =>
              detMargEstAlg Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)
                (detCountBudget cs.length ε))).sum ≤
          cs.length * (q ^ (7 * k * D * L) + 1) := by
        have hterm : ∀ i ∈ List.finRange cs.length,
            (detMargEstAlg Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)
              (detCountBudget cs.length ε)).steps O + 1 ≤ q ^ (7 * k * D * L) + 1 := by
          intro i _
          have hsub : (cs.take (i.1 + 1)).toFinset ⊆ 𝒞 := by
            intro x hx
            exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
          have hmem : cs[i.1]'i.2 ∈ (cs.take (i.1 + 1)).toFinset := by
            rw [List.mem_toFinset]
            have hlt : i.1 < (cs.take (i.1 + 1)).length := by rw [List.length_take]; omega
            have hget : (cs.take (i.1 + 1))[i.1]'hlt = cs[i.1]'i.2 := List.getElem_take
            rw [← hget]; exact List.getElem_mem hlt
          have hbound := (steps_detMargEstAlg_le Φ hq2 hk2 h.one_le_D hq hk h.depDeg_le O L
            _ hsub _ hmem).1
          rw [hL_eq]
          exact Nat.add_le_add_right hbound 1
        calc _ ≤ ((List.finRange cs.length).map (fun _ => q ^ (7 * k * D * L) + 1)).sum :=
              List.sum_le_sum fun i hi => hterm i hi
          _ = cs.length * (q ^ (7 * k * D * L) + 1) := by
              simp [List.map_const', List.sum_replicate, List.length_finRange]
      calc _ ≤ cs.length * (q ^ (7 * k * D * L) + 1) + 1 := Nat.add_le_add_right hsum_le 1
        _ = 1 + 𝒞.card * (q ^ (7 * k * D * L) + 1) := by rw [hcs_len]; ring
    exact ⟨(OracleAlg.queries_le_steps _ O).trans hsteps, hsteps⟩
  -- Now prove the multiplicative approximation guarantee.
  by_cases hm0 : 𝒞.card = 0
  · have hCemp : 𝒞 = ∅ := Finset.card_eq_zero.mp hm0
    have hZhat_eq : Zhat = (Φ.partitionFun 𝒞 : ℝ) := by
      dsimp only [Zhat, detCountAlg]
      rw [hCemp, OracleAlg.run_mapWithCost, run_prodOneSubAlg, List.map_map,
        list_map_finRange_prod, CSPFormula.partitionFun_empty]
      rw [Finset.prod_eq_one, mul_one]
      intro i _
      exact absurd i.2 (by simp)
    rw [hZhat_eq]
    refine ⟨by nlinarith, by nlinarith, hcost⟩
  have hm_pos : 0 < 𝒞.card := Nat.pos_of_ne_zero hm0
  have hm_real : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Evaluate `Zhat = |Q| * ∏_i (1 - r̂^{(L)}_{𝒞_i, c_i})`.
  have hZhat_prod : Zhat = (Fintype.card (Assignment V Q) : ℝ) *
      ∏ i : Fin cs.length,
        (1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L) := by
    simp only [Zhat, detCountAlg, OracleAlg.run_mapWithCost, run_prodOneSubAlg, List.map_map]
    congr 1
    rw [list_map_finRange_prod]
    refine Finset.prod_congr rfl fun (i : Fin cs.length) _ => ?_
    have hsub : (cs.take (i.1 + 1)).toFinset ⊆ 𝒞 := by
      intro x hx
      exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hmem : cs[i.1]'i.2 ∈ (cs.take (i.1 + 1)).toFinset := by
      rw [List.mem_toFinset]
      have hlt : i.1 < (cs.take (i.1 + 1)).length := by rw [List.length_take]; omega
      have hget : (cs.take (i.1 + 1))[i.1]'hlt = cs[i.1]'i.2 := List.getElem_take
      rw [← hget]; exact List.getElem_mem hlt
    change 1 - (detMargEstAlg Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)
      (detCountBudget cs.length ε)).run Φ.evalOracle = _
    rw [hL_eq, run_detMargEstAlg Φ h L _ hsub _ hmem]
  have hZ_prod := partitionFun_eq_prod_one_sub_marginal Φ 𝒞
    (fun 𝒟 h𝒟 => Φ.partitionFun_pos_of_countingLLL (h.mono h𝒟))
  have h2p_lt_half : 2 * p ≤ 1 / 2 := by
    have hp0 : 0 ≤ p := h.p_nonneg
    have hlll' : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := h.lll
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h.one_le_D
    have h4 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : 4 * Real.exp 1 * p * 4 ≤ 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith
  -- Check `4 * (0.9)^L ≤ 0.1 * ε / m`.
  have h09L : 4 * (0.9 : ℝ) ^ L ≤ 0.1 * ε / (𝒞.card : ℝ) := by
    have hlog11_pos : 0 < Real.log (1.1 : ℝ) := Real.log_pos (by norm_num)
    have hL_ge : Real.log (40 * (𝒞.card : ℝ) / ε) / Real.log 1.1 ≤ (L : ℝ) := by
      simp only [L, detCountBudget, hm0, ite_false]
      exact Nat.le_ceil _
    have h11_pow : 40 * (𝒞.card : ℝ) / ε ≤ (1.1 : ℝ) ^ L := by
      have h1 : Real.log (40 * (𝒞.card : ℝ) / ε) ≤ (L : ℝ) * Real.log 1.1 := by
        rwa [div_le_iff₀ hlog11_pos] at hL_ge
      rw [← Real.log_pow] at h1
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    have h09_inv : (0.9 : ℝ) ≤ (1.1 : ℝ)⁻¹ := by norm_num
    have hpow_le : (0.9 : ℝ) ^ L ≤ ((1.1 : ℝ) ^ L)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) h09_inv L
    have hinv_le : ((1.1 : ℝ) ^ L)⁻¹ ≤ (40 * (𝒞.card : ℝ) / ε)⁻¹ :=
      inv_anti₀ (by positivity) h11_pow
    have h4 : 4 * (40 * (𝒞.card : ℝ) / ε)⁻¹ = 0.1 * ε / (𝒞.card : ℝ) := by
      field_simp [ne_of_gt hm_real, ne_of_gt hε0]; ring
    calc 4 * (0.9 : ℝ) ^ L ≤ 4 * ((1.1 : ℝ) ^ L)⁻¹ := by gcongr
      _ ≤ 4 * (40 * (𝒞.card : ℝ) / ε)⁻¹ := by gcongr
      _ = 0.1 * ε / (𝒞.card : ℝ) := h4
  -- Bound `|log (Zhat / Z)| ≤ 0.2 * ε`.
  have hfactor_pos : ∀ i : Fin cs.length,
      0 < 1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L ∧
      0 < 1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) := by
    intro i
    have hsub : (cs.take (i.1 + 1)).toFinset ⊆ 𝒞 := by
      intro x hx
      exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hmem : cs[i.1]'i.2 ∈ (cs.take (i.1 + 1)).toFinset := by
      rw [List.mem_toFinset]
      have hlt : i.1 < (cs.take (i.1 + 1)).length := by rw [List.length_take]; omega
      have hget : (cs.take (i.1 + 1))[i.1]'hlt = cs[i.1]'i.2 := List.getElem_take
      rw [← hget]; exact List.getElem_mem hlt
    have hest := (truncMargEst_correctness Φ h L _ hsub _ hmem).1
    have htrue := Φ.marginalViolProb_bounds (h.mono hsub) hmem
    exact ⟨by linarith [h.p_nonneg], by linarith [h.p_nonneg]⟩
  have hZhat_pos : 0 < Zhat := by
    rw [hZhat_prod]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Finset.prod_pos fun i _ => (hfactor_pos i).1)
  have hlog_ratio : |Real.log (Zhat / (Φ.partitionFun 𝒞 : ℝ))| ≤ 0.2 * ε := by
    have hQne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    have hratio : Zhat / (Φ.partitionFun 𝒞 : ℝ) =
        ∏ i : Fin cs.length,
          (1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L) /
          (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)) := by
      rw [hZhat_prod, hZ_prod, mul_div_mul_left _ _ hQne, Finset.prod_div_distrib]
    rw [hratio, Real.log_prod (fun i _ => div_ne_zero (ne_of_gt (hfactor_pos i).1)
      (ne_of_gt (hfactor_pos i).2))]
    calc |∑ i : Fin cs.length, Real.log
            ((1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L) /
             (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)))|
        ≤ ∑ i : Fin cs.length, |Real.log
            ((1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L) /
             (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin cs.length, (0.1 * ε / (𝒞.card : ℝ)) / (1 - 2 * p) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : (cs.take (i.1 + 1)).toFinset ⊆ 𝒞 := by
            intro x hx
            exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
          have hmem : cs[i.1]'i.2 ∈ (cs.take (i.1 + 1)).toFinset := by
            rw [List.mem_toFinset]
            have hlt : i.1 < (cs.take (i.1 + 1)).length := by rw [List.length_take]; omega
            have hget : (cs.take (i.1 + 1))[i.1]'hlt = cs[i.1]'i.2 := List.getElem_take
            rw [← hget]; exact List.getElem_mem hlt
          have hcorr := truncMargEst_correctness Φ h L _ hsub _ hmem
          have htrue := Φ.marginalViolProb_bounds (h.mono hsub) hmem
          have hmv := abs_log_div_one_sub_le (t := 2 * p) (by linarith) hcorr.1.2
            (by linarith [h.p_nonneg])
          exact hmv.trans (div_le_div_of_nonneg_right (hcorr.2.trans h09L) (by linarith))
      _ = (𝒞.card : ℝ) * ((0.1 * ε / (𝒞.card : ℝ)) / (1 - 2 * p)) := by
          simp [hcs_len]
      _ = 0.1 * ε / (1 - 2 * p) := by field_simp [ne_of_gt hm_real]
      _ ≤ 0.2 * ε := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
  -- Exponentiate `-0.2 ε ≤ log(Zhat / Z) ≤ 0.2 ε` to obtain `(1 - ε) Z ≤ Zhat ≤ (1 + ε) Z`.
  have hbounds := abs_le.mp hlog_ratio
  have hexp_lo : 1 - ε ≤ Real.exp (-(0.2 * ε)) := by
    linarith [Real.add_one_le_exp (-(0.2 * ε))]
  have hexp_hi : Real.exp (0.2 * ε) ≤ 1 + ε := by
    have h1 := Real.exp_bound (x := 0.2 * ε) (n := 2) (by rw [abs_of_pos (by positivity)]; linarith)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at h1
    have h2 := (abs_sub_le_iff.mp h1).1
    rw [abs_of_pos (by positivity)] at h2
    nlinarith
  have hlo : (1 - ε) * (Φ.partitionFun 𝒞 : ℝ) ≤ Zhat := by
    have h1 : Real.exp (-(0.2 * ε)) ≤ Zhat / (Φ.partitionFun 𝒞 : ℝ) := by
      have := Real.exp_le_exp.mpr hbounds.1
      rwa [Real.exp_log (div_pos hZhat_pos hZpos)] at this
    exact (le_div_iff₀ hZpos).mp (hexp_lo.trans h1)
  have hhi : Zhat ≤ (1 + ε) * (Φ.partitionFun 𝒞 : ℝ) := by
    have h1 : Zhat / (Φ.partitionFun 𝒞 : ℝ) ≤ Real.exp (0.2 * ε) := by
      have := Real.exp_le_exp.mpr hbounds.2
      rwa [Real.exp_log (div_pos hZhat_pos hZpos)] at this
    exact (div_le_iff₀ hZpos).mp (h1.trans hexp_hi)
  exact ⟨hlo, hhi, hcost⟩

end DeterministicOracleAlgorithm

end Papers.arxiv_2608_08616
