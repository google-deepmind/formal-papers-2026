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

public import Papers.arxiv_2608_08616.DeterministicTraversal
public import PaperLib.Computability.QueryComplexity.StepCountedOracle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.2 (Core): Evaluation-Oracle Interface and Marginal Estimator (Lemma 4.1)

This module formalizes the evaluation-oracle interface and recursive marginal-estimation oracle
algorithm from Sections 4.1–4.2 of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and
Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Evaluation-oracle interface (Assumption 1, `assumption:evaluation-oracle`)** using
   `QueryComplexity.OracleAlg`: `CSPEvalQuery`, `CSPFormula.evalOracle`, `LocalAssign`,
   `restrictLocal`, `checkAllSatAlg`, and `checkAllViolAlg`.
2. **Local conditional probability evaluator** `evalCondProbAlg` (**Lemma 4.2** and proof of
   **Lemma 4.1**): `run_evalCondProbAlg` and `queries_evalCondProbAlg_le`.
3. **Truncated marginal estimator oracle algorithm** `detMargEstAlg`: exact agreement
   `run_detMargEstAlg` with `truncMargEst` under **Condition 1.1** (`cond:sym-counting-LLL`)
   via **Lemma 4.2** (`lem:free-1-probability`), and **Lemma 4.1** (`lem:ratio-2-tree-efficiency`,
   `steps_detMargEstAlg_le`) proving at most `q^(7 * k * D * L)` oracle queries and steps.
-/

public section

open Finset QueryComplexity
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Evaluation-Oracle Interface (Assumption 1) and Local Checking Subroutines -/

section DeterministicOracleCore

variable {V : Type*} {Q : V → Type*} {C : Type*}

private lemma list_sum_map_toList {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma nonFreePrefix_subset_and_mem [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒟 T : Finset C) (c : C)
    (i : Fin (nonFreeList Φ 𝒟 c T).length) :
    nonFreePrefix Φ 𝒟 c T (i.1 + 1) ⊆ 𝒟 ∧
      ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) ∈ nonFreePrefix Φ 𝒟 c T (i.1 + 1) := by
  constructor
  · refine Finset.union_subset Finset.sdiff_subset fun x hx => ?_
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hx)
    exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).1
  · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
    have hlt : i.1 < ((nonFreeList Φ 𝒟 c T).take (i.1 + 1)).length := by
      rw [List.length_take]; omega
    have hget : ((nonFreeList Φ 𝒟 c T).take (i.1 + 1))[i.1]'hlt =
        (nonFreeList Φ 𝒟 c T)[i.1]'i.2 := List.getElem_take
    rw [← hget]
    exact List.getElem_mem hlt

/-- Evaluation-oracle query (**Assumption 1**, `assumption:evaluation-oracle`): a constraint `c`
and a local assignment on `vbl(c)`. -/
abbrev CSPEvalQuery (Φ : CSPFormula V Q C) : Type _ :=
  (c : C) × (∀ v : {v : V // v ∈ Φ.vbl c}, Q v.1)

/-- The evaluation oracle of `Φ` (**Assumption 1**, `assumption:evaluation-oracle`). -/
@[expose] def CSPFormula.evalOracle (Φ : CSPFormula V Q C) :
    ∀ _ : CSPEvalQuery Φ, Bool :=
  fun q => Φ.eval q.1 q.2

/-- Local assignment on a variable subset `W ⊆ V`. -/
abbrev LocalAssign (V : Type*) (Q : V → Type*) (W : Finset V) : Type _ :=
  ∀ v : {v : V // v ∈ W}, Q v.1

/-- Restrict a local assignment on `W` to `S` given `S ⊆ W`. -/
@[expose] def restrictLocal {W S : Finset V} (h : S ⊆ W) (τ : LocalAssign V Q W) :
    LocalAssign V Q S :=
  fun v => τ ⟨v.1, h v.2⟩

private lemma eval_restrictLocal_restrictAssign (Φ : CSPFormula V Q C) {W : Finset V} {c : C}
    (h : Φ.vbl c ⊆ W) (σ : Assignment V Q) :
    Φ.eval c (restrictLocal h (restrictAssign σ W)) = Φ.satisfies c σ :=
  rfl

/-- Oracle subroutine that checks whether a local assignment `τ` on `W` satisfies all constraints
in `L` (each having scope `⊆ W`), using at most `L.length` evaluation-oracle queries.
Before each query the whole scope is copied, one step per coordinate. -/
@[expose] def checkAllSatAlg (Φ : CSPFormula V Q C) (W : Finset V) :
    (L : List C) → (∀ c ∈ L, Φ.vbl c ⊆ W) → LocalAssign V Q W →
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) Bool
  | [], _, _ => OracleAlg.pure true
  | c :: tl, hsub, τ =>
    OracleAlg.step (Φ.vbl c).card <|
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
    simp only [checkAllSatAlg, OracleAlg.run_step, OracleAlg.run_query,
       CSPFormula.evalOracle, List.all_cons]
    have hc : Φ.vbl c ⊆ W := hsub c List.mem_cons_self
    simp only [hc, ↓reduceDIte]
    by_cases hval : Φ.eval c (restrictLocal hc τ) = true
    · simp only [hval, ite_true, Bool.true_and]
      exact ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
    · have hval' : Φ.eval c (restrictLocal hc τ) = false := Bool.eq_false_iff.mpr hval
      simp only [hval', Bool.false_eq_true, ↓reduceIte, OracleAlg.run_pure, Bool.false_and]

lemma queries_checkAllSatAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (checkAllSatAlg Φ W L hsub τ).queries O ≤ L.length := by
  induction L with
  | nil => simp only [checkAllSatAlg, OracleAlg.queries_pure, List.length_nil, le_refl]
  | cons c tl ih =>
    simp only [checkAllSatAlg, OracleAlg.queries_step, OracleAlg.queries_query,
       List.length_cons]
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      omega
    · simp only [OracleAlg.queries_pure]
      omega

lemma steps_checkAllSatAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool)
    {k : ℕ} (hw : ∀ c ∈ L, (Φ.vbl c).card ≤ k) :
    (checkAllSatAlg Φ W L hsub τ).steps O ≤ (k + 1) * L.length := by
  induction L with
  | nil => simp [checkAllSatAlg, OracleAlg.steps_pure]
  | cons c tl ih =>
    rw [checkAllSatAlg, OracleAlg.steps_step, OracleAlg.steps_query, List.length_cons,
      Nat.mul_succ]
    have h := hw c List.mem_cons_self
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' => hw c' (List.mem_cons_of_mem c hc'))
      omega
    · rw [OracleAlg.steps_pure]
      omega

/-- Oracle subroutine that checks whether `τ` on `W` violates every constraint in `L`. -/
@[expose] def checkAllViolAlg (Φ : CSPFormula V Q C) (W : Finset V) :
    (L : List C) → (∀ c ∈ L, Φ.vbl c ⊆ W) → LocalAssign V Q W →
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) Bool
  | [], _, _ => OracleAlg.pure true
  | c :: tl, hsub, τ =>
    OracleAlg.step (Φ.vbl c).card <|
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
    simp only [checkAllViolAlg, OracleAlg.run_step, OracleAlg.run_query,
       CSPFormula.evalOracle, List.all_cons]
    have hc : Φ.vbl c ⊆ W := hsub c List.mem_cons_self
    simp only [hc, ↓reduceDIte]
    by_cases hval : Φ.eval c (restrictLocal hc τ) = true
    · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleAlg.run_pure,
        Bool.false_and]
    · have hval' : Φ.eval c (restrictLocal hc τ) = false := Bool.eq_false_iff.mpr hval
      simp only [hval', Bool.not_false, ite_true, Bool.true_and]
      exact ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))

lemma queries_checkAllViolAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (checkAllViolAlg Φ W L hsub τ).queries O ≤ L.length := by
  induction L with
  | nil => simp only [checkAllViolAlg, OracleAlg.queries_pure, List.length_nil, le_refl]
  | cons c tl ih =>
    simp only [checkAllViolAlg, OracleAlg.queries_step, OracleAlg.queries_query,
       List.length_cons]
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      omega
    · simp only [OracleAlg.queries_pure]
      omega

lemma steps_checkAllViolAlg_le (Φ : CSPFormula V Q C) (W : Finset V) (L : List C)
    (hsub : ∀ c ∈ L, Φ.vbl c ⊆ W) (τ : LocalAssign V Q W) (O : ∀ _ : CSPEvalQuery Φ, Bool)
    {k : ℕ} (hw : ∀ c ∈ L, (Φ.vbl c).card ≤ k) :
    (checkAllViolAlg Φ W L hsub τ).steps O ≤ (k + 1) * L.length := by
  induction L with
  | nil => simp [checkAllViolAlg, OracleAlg.steps_pure]
  | cons c tl ih =>
    rw [checkAllViolAlg, OracleAlg.steps_step, OracleAlg.steps_query, List.length_cons,
      Nat.mul_succ]
    have h := hw c List.mem_cons_self
    split_ifs
    · have := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' => hw c' (List.mem_cons_of_mem c hc'))
      omega
    · rw [OracleAlg.steps_pure]
      omega

/-! ### 2. Local Conditional Probability Enumeration (Lemma 4.2 & Proof of Lemma 4.1) -/

/-- Enumerate the local assignments for an already computed boundary. Charge each emitted
constraint and assignment once, in addition to all evaluations made by the checking loops. -/
@[expose] noncomputable def evalCondOn [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) (T F1 : Finset C) :
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ :=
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
            (checkAllViolAlg Φ W LT hT_sub τ).mapWithCost 2 fun okT =>
              (if okT then num + 1 else num, den + 1)
          else
            OracleAlg.pure (num, den)) (OracleAlg.pure init)
  let setup := (scopeVisits Φ (T ∪ F1)).length + LF1.length + LT.length
  (countLoop assignList (0, 0)).mapWithCost (assignList.length * (W.card + 1) + setup + 1)
    fun ⟨num, den⟩ => (num : ℝ) / (den : ℝ)

/-- Specialization of the local evaluator to the first boundary in Lemma 4.2. -/
@[expose] noncomputable def evalCondProbAlg [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ :=
  evalCondOn Φ T (freeOne Φ 𝒞 c₀ T)

private lemma run_evalCondProbLoop [DecidableEq V] (Φ : CSPFormula V Q C) (W : Finset V)
    (LT LF1 : List C) (hT_sub : ∀ c ∈ LT, Φ.vbl c ⊆ W) (hF1_sub : ∀ c ∈ LF1, Φ.vbl c ⊆ W)
    (ls : List (LocalAssign V Q W))
    (init : OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) (ℕ × ℕ)) :
    let satF1 (τ : LocalAssign V Q W) : Bool :=
      LF1.all (fun c => if h : Φ.vbl c ⊆ W then Φ.eval c (restrictLocal h τ) else false)
    let violT (τ : LocalAssign V Q W) : Bool :=
      LT.all (fun c => if h : Φ.vbl c ⊆ W then !Φ.eval c (restrictLocal h τ) else false)
    (ls.foldl (fun accAlg τ =>
      accAlg.bind fun ⟨n, d⟩ =>
        (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
          if okF1 then
            (checkAllViolAlg Φ W LT hT_sub τ).mapWithCost 2 fun okT =>
              (if okT then n + 1 else n, d + 1)
          else
            OracleAlg.pure (n, d)) init).run Φ.evalOracle =
      ((init.run Φ.evalOracle).1 + (ls.filter (fun τ => satF1 τ && violT τ)).length,
       (init.run Φ.evalOracle).2 + (ls.filter (fun τ => satF1 τ)).length) := by
  intro satF1 violT
  induction ls generalizing init with
  | nil => simp only [List.foldl_nil, List.filter_nil, List.length_nil, add_zero, Prod.mk.eta]
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, OracleAlg.run_bind, run_checkAllSatAlg, List.filter_cons]
    cases hsf : satF1 a
    · simp only [satF1] at hsf
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, OracleAlg.run_pure, Bool.false_and]
    · simp only [satF1] at hsf
      simp only [hsf, ↓reduceIte, OracleAlg.run_mapWithCost, run_checkAllViolAlg,
        Bool.true_and, List.length_cons]
      cases hvt : violT a
      · simp only [violT] at hvt
        simp only [hvt, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (by omega) (by omega)
      · simp only [violT] at hvt
        simp only [hvt, ↓reduceIte, List.length_cons]
        exact Prod.ext (by omega) (by omega)

private lemma card_univ_toList_filter {α : Type*} [Fintype α] (p : α → Bool) :
    ((Finset.univ : Finset α).toList.filter p).length =
      (Finset.univ.filter (fun x : α => p x = true)).card := by
  classical
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
    Finset.mem_filter, true_and]

private lemma card_event_eq_local_mul [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (W : Finset V) (E : Finset (Assignment V Q)) (p : LocalAssign V Q W → Bool)
    (hp : ∀ σ : Assignment V Q, p (restrictAssign σ W) = true ↔ σ ∈ E) :
    E.card = (Finset.univ.filter (fun τ : LocalAssign V Q W => p τ = true)).card *
      Fintype.card ((v : {v : V // v ∉ W}) → Q v.1) := by
  let splitW : Assignment V Q ≃ LocalAssign V Q W × ((v : {v : V // v ∉ W}) → Q v.1) :=
    { toFun := fun σ => (restrictAssign σ W, fun v => σ v.1)
      invFun := fun ⟨τ, ρ⟩ v => if hv : v ∈ W then τ ⟨v, hv⟩ else ρ ⟨v, hv⟩
      left_inv := fun σ => by
        funext v
        by_cases hv : v ∈ W <;> simp only [restrictAssign, hv, ↓reduceDIte]
      right_inv := fun ⟨τ, ρ⟩ => by
        refine Prod.ext (funext fun ⟨v, hv⟩ => by simp only [restrictAssign, hv, ↓reduceDIte])
          (funext fun ⟨v, hv⟩ => by simp only [hv, ↓reduceDIte]) }
  have hbij : E.card =
      ((Finset.univ.filter (fun τ : LocalAssign V Q W => p τ = true)) ×ˢ
        (Finset.univ : Finset ((v : {v : V // v ∉ W}) → Q v.1))).card := by
    refine Finset.card_bij (fun σ _ => splitW σ) ?_ (fun _ _ _ _ h => splitW.injective h) ?_
    · intro σ hσ
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        splitW]
      exact (hp σ).mpr hσ
    · intro ⟨τ, ρ⟩ hmem
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hmem
      refine ⟨splitW.symm (τ, ρ), ?_, splitW.apply_symm_apply (τ, ρ)⟩
      rw [← hp]
      have hres : restrictAssign (splitW.symm (τ, ρ)) W = τ := by
        funext ⟨v, hv⟩
        simp only [restrictAssign, splitW, Equiv.coe_fn_symm_mk, hv, ↓reduceDIte]
      rwa [hres]
  rw [hbij, Finset.card_product, Finset.card_univ]

private lemma all_eval_sat_iff [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [LinearOrder C] (Φ : CSPFormula V Q C) {W : Finset V} {F : Finset C}
    (hsub : ∀ c ∈ F.sort (· ≤ ·), Φ.vbl c ⊆ W) (σ : Assignment V Q) :
    (F.sort (· ≤ ·)).all
        (fun c => if h : Φ.vbl c ⊆ W then Φ.eval c (restrictLocal h (restrictAssign σ W))
          else false) = true ↔ σ ∈ Φ.solSet F := by
  simp only [List.all_eq_true, CSPFormula.mem_solSet_iff]
  constructor
  · intro h c hc
    have hcL : c ∈ F.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hc
    have h1 := h c hcL
    simp only [hsub c hcL, ↓reduceDIte] at h1
    rwa [eval_restrictLocal_restrictAssign] at h1
  · intro h c hcL
    have hc : c ∈ F := (Finset.mem_sort (· ≤ ·)).mp hcL
    simp only [hsub c hcL, ↓reduceDIte]
    rw [eval_restrictLocal_restrictAssign]
    exact h c hc

private lemma all_eval_viol_iff [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [LinearOrder C] (Φ : CSPFormula V Q C) {W : Finset V} {T : Finset C}
    (hsub : ∀ c ∈ T.sort (· ≤ ·), Φ.vbl c ⊆ W) (σ : Assignment V Q) :
    (T.sort (· ≤ ·)).all
        (fun c => if h : Φ.vbl c ⊆ W then !Φ.eval c (restrictLocal h (restrictAssign σ W))
          else false) = true ↔ σ ∈ Φ.allViolSet T := by
  simp only [List.all_eq_true, CSPFormula.mem_allViolSet_iff]
  constructor
  · intro h c hc
    have hcL : c ∈ T.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hc
    have h1 := h c hcL
    simp only [hsub c hcL, ↓reduceDIte] at h1
    rw [eval_restrictLocal_restrictAssign] at h1
    simpa only [Bool.not_eq_eq_eq_not, Bool.not_true] using h1
  · intro h c hcL
    have hc : c ∈ T := (Finset.mem_sort (· ≤ ·)).mp hcL
    simp only [hsub c hcL, ↓reduceDIte]
    rw [eval_restrictLocal_restrictAssign, h c hc]
    rfl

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
  unfold evalCondProbAlg evalCondOn
  rw [OracleAlg.run_mapWithCost, run_evalCondProbLoop Φ W LT LF1 hT_sub hF1_sub]
  simp only [OracleAlg.run_pure, zero_add]
  have hsat_iff : ∀ σ : Assignment V Q, satF1 (restrictAssign σ W) = true ↔ σ ∈ Φ.solSet F1 :=
    fun σ => all_eval_sat_iff Φ hF1_sub σ
  have hviol_iff : ∀ σ : Assignment V Q, violT (restrictAssign σ W) = true ↔ σ ∈ Φ.allViolSet T :=
    fun σ => all_eval_viol_iff Φ hT_sub σ
  have hKpos : (Fintype.card ((v : {v : V // v ∉ W}) → Q v.1) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos (α := (v : {v : V // v ∉ W}) → Q v.1))
  have hden := card_event_eq_local_mul W (Φ.solSet F1) satF1 hsat_iff
  have hnum := card_event_eq_local_mul W (Φ.allViolSet T ∩ Φ.solSet F1)
    (fun τ => satF1 τ && violT τ) (fun σ => by
      simp only [Bool.and_eq_true, Finset.mem_inter, hsat_iff, hviol_iff, and_comm])
  rw [card_univ_toList_filter, card_univ_toList_filter]
  unfold condProb
  rw [hnum, hden]
  dsimp only [satF1, violT]
  push_cast
  field_simp [hKpos]

private lemma cost_evalCondProbLoop_le (Φ : CSPFormula V Q C) (W : Finset V)
    (LT LF1 : List C) (hT_sub : ∀ c ∈ LT, Φ.vbl c ⊆ W) (hF1_sub : ∀ c ∈ LF1, Φ.vbl c ⊆ W)
    (O : ∀ _ : CSPEvalQuery Φ, Bool) (ls : List (LocalAssign V Q W))
    (init : OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) (ℕ × ℕ))
    {k : ℕ} (hT : ∀ c ∈ LT, (Φ.vbl c).card ≤ k) (hF : ∀ c ∈ LF1, (Φ.vbl c).card ≤ k) :
    let alg := (ls.foldl (fun accAlg τ =>
      accAlg.bind fun ⟨n, d⟩ =>
        (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
          if okF1 then
            (checkAllViolAlg Φ W LT hT_sub τ).mapWithCost 2 fun okT =>
              (if okT then n + 1 else n, d + 1)
          else
            OracleAlg.pure (n, d)) init)
    alg.queries O ≤ init.queries O + ls.length * (LF1.length + LT.length) ∧
    alg.steps O ≤ init.steps O + ls.length * ((k + 1) * (LF1.length + LT.length) + 2) := by
  induction ls generalizing init with
  | nil => simp
  | cons τ tl ih =>
    let nextAlg := init.bind fun ⟨n, d⟩ =>
      (checkAllSatAlg Φ W LF1 hF1_sub τ).bind fun okF1 =>
        if okF1 then
          (checkAllViolAlg Φ W LT hT_sub τ).mapWithCost 2 fun okT =>
            (if okT then n + 1 else n, d + 1)
        else
          OracleAlg.pure (n, d)
    have hq : nextAlg.queries O ≤ init.queries O + (LF1.length + LT.length) := by
      have hs := queries_checkAllSatAlg_le Φ W LF1 hF1_sub τ O
      have hv := queries_checkAllViolAlg_le Φ W LT hT_sub τ O
      simp only [nextAlg, OracleAlg.queries_bind]
      split_ifs
      · rw [OracleAlg.queries_mapWithCost]; omega
      · rw [OracleAlg.queries_pure]; omega
    have ht : nextAlg.steps O ≤ init.steps O + ((k + 1) * (LF1.length + LT.length) + 2) := by
      have hs := steps_checkAllSatAlg_le Φ W LF1 hF1_sub τ O hF
      have hv := steps_checkAllViolAlg_le Φ W LT hT_sub τ O hT
      simp only [nextAlg, OracleAlg.steps_bind, Nat.mul_add]
      split_ifs
      · rw [OracleAlg.steps_mapWithCost]; omega
      · rw [OracleAlg.steps_pure]; omega
    obtain ⟨htq, htt⟩ := ih nextAlg
    dsimp only [List.foldl_cons, List.length_cons]
    constructor
    · refine htq.trans ?_
      rw [Nat.succ_mul tl.length]
      omega
    · refine htt.trans ?_
      rw [Nat.succ_mul tl.length]
      omega

private lemma card_localAssign_vblSet_le [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {q k D : ℕ} (hq : ∀ v : V, Fintype.card (Q v) ≤ q)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    Fintype.card (LocalAssign V Q (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T))) ≤
      q ^ (k * (D * T.card + 1)) := by
  let F1 := freeOne Φ 𝒞 c₀ T
  let W := Φ.vblSet (T ∪ F1)
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, _, _⟩
  have hTF1_sub : T ∪ F1 ⊆ 𝒞 := Finset.union_subset hT_sub
    (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset)
  have hcard_union : (T ∪ F1).card ≤ D * T.card + 1 := by
    calc (T ∪ F1).card ≤ T.card + F1.card := Finset.card_union_le T F1
      _ = F1.card + T.card := Nat.add_comm _ _
      _ ≤ D * T.card + 1 := card_freeOne_add_le Φ hD hT
  have hW_card : W.card ≤ k * (D * T.card + 1) := by
    calc W.card = ((T ∪ F1).biUnion Φ.vbl).card := rfl
      _ ≤ ∑ c ∈ T ∪ F1, (Φ.vbl c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ T ∪ F1, k := Finset.sum_le_sum fun c hc => hk c (hTF1_sub hc)
      _ = (T ∪ F1).card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = k * (T ∪ F1).card := Nat.mul_comm _ _
      _ ≤ k * (D * T.card + 1) := Nat.mul_le_mul_left k hcard_union
  rw [Fintype.card_pi]
  calc ∏ v : {v : V // v ∈ W}, Fintype.card (Q v.1)
      ≤ ∏ _v : {v : V // v ∈ W}, q := Finset.prod_le_prod fun v _ => hq v.1
    _ = q ^ W.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    _ ≤ q ^ (k * (D * T.card + 1)) := by
        cases q with
        | zero =>
          have h0 : Fintype.card (Q (Φ.vbl_nonempty c₀).choose) = 0 := Nat.le_zero.mp (hq _)
          have hpos : 0 < Fintype.card (Q (Φ.vbl_nonempty c₀).choose) := Fintype.card_pos
          omega
        | succ q' => exact Nat.pow_le_pow_right (Nat.succ_pos q') hW_card

/-- Query and step bounds for the assignment loop in the proof of Lemma 4.1.
The additional steps record the local assignment and ordered constraint traversals. -/
theorem queries_evalCondProbAlg_le [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {q k D : ℕ} (hq : ∀ v : V, Fintype.card (Q v) ≤ q)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    (evalCondProbAlg Φ 𝒞 c₀ T).queries O ≤ (D * T.card + 1) * q ^ (k * (D * T.card + 1)) ∧
    (evalCondProbAlg Φ 𝒞 c₀ T).steps O ≤
      16 * (k * (D * T.card + 1)) * q ^ (k * (D * T.card + 1)) := by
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
  have hsub := ((Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT).1
  have hF : F1 ⊆ 𝒞 := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hTF := Finset.union_subset hsub hF
  have hwidth : ∀ c ∈ T ∪ F1, (Φ.vbl c).card ≤ k := fun c hc => hk c (hTF hc)
  have hcost := cost_evalCondProbLoop_le Φ W LT LF1 hT_sub hF1_sub O
    (Finset.univ : Finset (LocalAssign V Q W)).toList (OracleAlg.pure (0, 0))
    (k := k) (fun c hc => hk c (hsub ((Finset.mem_sort (· ≤ ·)).mp hc)))
    (fun c hc => hk c (hF ((Finset.mem_sort (· ≤ ·)).mp hc)))
  simp only [OracleAlg.steps_pure, OracleAlg.queries_pure, zero_add, Finset.length_toList,
    Finset.card_univ] at hcost
  have hsum : LF1.length + LT.length ≤ D * T.card + 1 := by
    rw [Finset.length_sort, Finset.length_sort]
    exact card_freeOne_add_le Φ hD hT
  let s := D * T.card + 1
  let N := Fintype.card (LocalAssign V Q W)
  have hU : (T ∪ F1).card ≤ s := (card_union_le _ _).trans
    ((Nat.add_comm _ _).trans_le (card_freeOne_add_le Φ hD hT))
  have hvis : (scopeVisits Φ (T ∪ F1)).length ≤ k * s :=
    (scopeVisits_length_le Φ hwidth).trans (Nat.mul_le_mul_left _ hU)
  have hW : W.card ≤ k * s := by
    rw [show W = (scopeVisits Φ (T ∪ F1)).toFinset from (scopeVisits_set Φ _).symm]
    exact (List.toFinset_card_le _).trans hvis
  have hassign := card_localAssign_vblSet_le Φ hq hk hD hT
  have hroot := ((Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT).2.1
  have hkpos : 1 ≤ k := (Φ.vbl_nonempty c₀).card_pos.trans_le (hk c₀ (hsub hroot))
  have hNpos : 1 ≤ N := Fintype.card_pos
  have hsp : 1 ≤ s := Nat.succ_pos _
  have hsk : s ≤ k * s := Nat.le_mul_of_pos_left _ hkpos
  have h0 : 1 ≤ k * s := hsp.trans hsk
  have hn : k * s ≤ N * (k * s) := Nat.le_mul_of_pos_left _ hNpos
  have hstep : ((k + 1) * (LF1.length + LT.length) + 2) ≤ 4 * (k * s) := by
    have hle : (k + 1) * (LF1.length + LT.length) ≤ (k + 1) * s :=
      Nat.mul_le_mul_left _ hsum
    rw [Nat.add_mul k 1 s, one_mul] at hle
    omega
  have hraw := hcost.2.trans (Nat.mul_le_mul_left N hstep)
  have ha := Nat.mul_le_mul_left N (show W.card + 1 ≤ 2 * (k * s) by omega)
  unfold evalCondProbAlg evalCondOn
  rw [OracleAlg.queries_mapWithCost, OracleAlg.steps_mapWithCost]
  constructor
  · exact hcost.1.trans ((Nat.mul_le_mul hassign hsum).trans_eq (mul_comm _ _))
  · rw [Finset.length_toList, Finset.card_univ]
    refine le_trans ?_ (show 16 * (N * (k * s)) ≤ 16 * (k * s) * q ^ (k * s) from
      (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (k * s) hassign)).trans_eq (by ring))
    have he1 : N * (4 * (k * s)) = 4 * (N * (k * s)) := by ring
    have he2 : N * (2 * (k * s)) = 2 * (N * (k * s)) := by ring
    rw [he1] at hraw
    rw [he2] at ha
    have hs' : (scopeVisits Φ (T ∪ F1)).length + LF1.length + LT.length ≤
        k * s + s := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add hvis hsum
    refine (Nat.add_le_add hraw (Nat.add_le_add_right (Nat.add_le_add ha hs') 1)).trans ?_
    omega

/-! ### 3. List Combinators, `detMargEstAlg`, and Lemma 4.1 -/

/-- Helper: fold a list of oracle algorithms multiplying `(1 - x)⁻¹` (with 1 arithmetic step per
factor). -/
@[expose] noncomputable def prodRecipAlg {Q_t : Type*} {A_t : Q_t → Type*} :
    List (OracleAlg Q_t A_t ℝ) → OracleAlg Q_t A_t ℝ
  | [] => OracleAlg.pure 1
  | a :: tl =>
    a.bind fun x =>
      (prodRecipAlg tl).mapWithCost 1 fun prod => (1 - x)⁻¹ * prod

lemma run_prodRecipAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodRecipAlg L).run O = (L.map (fun a => (1 - a.run O)⁻¹)).prod := by
  induction L with
  | nil => simp only [prodRecipAlg, OracleAlg.run_pure, List.map_nil, List.prod_nil]
  | cons a tl ih =>
    simp only [prodRecipAlg, OracleAlg.run_bind, OracleAlg.run_mapWithCost, ih,
      List.map_cons, List.prod_cons]

lemma steps_prodRecipAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodRecipAlg L).steps O = (L.map (fun a => a.steps O + 1)).sum := by
  induction L with
  | nil => simp only [prodRecipAlg, OracleAlg.steps_pure, List.map_nil, List.sum_nil]
  | cons a tl ih =>
    simp only [prodRecipAlg, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, ih,
      List.map_cons, List.sum_cons]
    omega

/-- Helper: sum a list of oracle algorithms (with 1 arithmetic step per term). -/
@[expose] noncomputable def sumAlg {Q_t : Type*} {A_t : Q_t → Type*} :
    List (OracleAlg Q_t A_t ℝ) → OracleAlg Q_t A_t ℝ
  | [] => OracleAlg.pure 0
  | a :: tl =>
    a.bind fun x =>
      (sumAlg tl).mapWithCost 1 fun s => x + s

lemma run_sumAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (sumAlg L).run O = (L.map (fun a => a.run O)).sum := by
  induction L with
  | nil => simp only [sumAlg, OracleAlg.run_pure, List.map_nil, List.sum_nil]
  | cons a tl ih =>
    simp only [sumAlg, OracleAlg.run_bind, OracleAlg.run_mapWithCost, ih,
      List.map_cons, List.sum_cons]

lemma steps_sumAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (sumAlg L).steps O = (L.map (fun a => a.steps O + 1)).sum := by
  induction L with
  | nil => simp only [sumAlg, OracleAlg.steps_pure, List.map_nil, List.sum_nil]
  | cons a tl ih =>
    simp only [sumAlg, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, ih,
      List.map_cons, List.sum_cons]
    omega

/-- One tree term. The traversal produces the boundary and all recursive subinstances. -/
@[expose] noncomputable def detTreeTerm [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (child : Finset C → C → OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ) :
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ :=
  let d := detLocalData Φ 𝒞 c₀ T
  (evalCondOn Φ T d.boundary).bind fun condVal =>
    (prodRecipAlg (d.children.map fun a => child a.1 a.2)).mapWithCost (2 + d.steps)
      fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal

private lemma detTreeTerm_eq [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    (child : Finset C → C → OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ) :
    detTreeTerm Φ 𝒞 c₀ T child =
      ((evalCondProbAlg Φ 𝒞 c₀ T).bind fun condVal =>
        (prodRecipAlg ((List.finRange (nonFreeList Φ 𝒞 c₀ T).length).map fun i =>
          child (nonFreePrefix Φ 𝒞 c₀ T (i.1 + 1))
            ((nonFreeList Φ 𝒞 c₀ T)[i.1]'i.2))).mapWithCost (2 + (detLocalData Φ 𝒞 c₀ T).steps)
          fun prodVal => (-1 : ℝ) ^ (T.card - 1) * condVal * prodVal) := by
  obtain ⟨hb, hc⟩ := detLocalData_val Φ hT
  simp only [detTreeTerm, hb, hc, List.map_map, Function.comp_def, evalCondProbAlg]

/-- Recursive step-counted oracle algorithm for the truncated marginal (Section 4.1).
Each level generates the rooted two-trees by local extensions, then sums their terms.
The size test supplies the decreasing measure and always succeeds on enumerated trees. -/
@[expose] noncomputable def detMargEstAlg [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    ℕ → OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ
  | 0 => OracleAlg.pure 0
  | L + 1 =>
    let b := enumerateTrees Φ 𝒞 c₀ L
    (sumAlg (b.trees.toList.map fun T =>
      if _hpos : 1 ≤ T.card then
        detTreeTerm Φ 𝒞 c₀ T (fun A c => detMargEstAlg Φ A c (L + 1 - T.card))
      else OracleAlg.pure 0)).mapWithCost b.steps id
termination_by L => L
decreasing_by omega

/-- Exact agreement between `detMargEstAlg.run Φ.evalOracle` and `truncMargEst` under
**Condition 1.1** (`cond:sym-counting-LLL`), using **Lemma 4.2** (`lem:free-1-probability`) to
identify `free(T)` and `free^(1)(T)` conditional probabilities. -/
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
    | zero => simp only [detMargEstAlg, OracleAlg.run_pure, truncMargEst_zero]
    | succ M =>
      rw [detMargEstAlg, OracleAlg.run_mapWithCost, id_eq, run_sumAlg, truncMargEst_succ,
        (enumerateTrees_eq Φ hc M).1, List.map_map, list_sum_map_toList]
      have hDlll := h.mono hDsub
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT2 : T ∈ Φ.twoTrees 𝒟 c := (Finset.mem_filter.mp hT).1
      rcases (Φ.mem_twoTrees_iff 𝒟 c T).mp hT2 with ⟨_, _, hT_tree⟩
      have hTpos : 1 ≤ T.card := hT_tree.nonempty.card_pos
      simp only [Function.comp_apply, dite_eq_left hTpos, detTreeTerm_eq Φ hT2, OracleAlg.run_bind,
        OracleAlg.run_mapWithCost, run_evalCondProbAlg, run_prodRecipAlg, List.map_map]
      have hcut_pos : 0 < Φ.partitionFun (𝒟 \ Φ.inclNbrTwo 𝒟 T) :=
        Φ.partitionFun_pos_of_countingLLL (hDlll.mono Finset.sdiff_subset)
      rw [condProb_allViolSet_free_eq_freeOne Φ hT2 hcut_pos]
      congr 1
      rw [← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨hsub, hmem⟩ := nonFreePrefix_subset_and_mem Φ 𝒟 T c i
      rw [Function.comp_apply,
        ih (M + 1 - T.card) (by omega) _ (hsub.trans hDsub) _ hmem]

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp only [zero_add, pow_zero, le_refl]
  | succ m ih => rw [pow_succ]; omega

private lemma detMargEstBase_le_pow {q k D : ℕ} (hq2 : 2 ≤ q) (hk2 : 2 ≤ k) (hD1 : 1 ≤ D) :
    32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1)) ≤ q ^ (7 * k * D) := by
  have h4 : (D + 1) ^ 4 ≤ q ^ (4 * D) := by
    calc (D + 1) ^ 4 ≤ (2 ^ D) ^ 4 := Nat.pow_le_pow_left (add_one_le_two_pow D) 4
      _ = 2 ^ (4 * D) := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ (4 * D) := Nat.pow_le_pow_left hq2 _
  have h32 : 32 ≤ q ^ (5 * D) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (5 * D) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q ^ (5 * D) := Nat.pow_le_pow_left hq2 _
  have hexp : 5 * D + 4 * D + (2 * k * D + (k - 1)) ≤ 7 * k * D := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega),
      Nat.mul_le_mul_left (k - 1) hD1]
  calc 32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1))
      ≤ q ^ (5 * D) * q ^ (4 * D) * q ^ (2 * k * D + (k - 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h32 h4)
    _ = q ^ (5 * D + 4 * D + (2 * k * D + (k - 1))) := by rw [← pow_add, ← pow_add]
    _ ≤ q ^ (7 * k * D) := Nat.pow_le_pow_right (by omega) hexp

private lemma card_twoTrees_size_le_nat [DecidableEq V] [Finite C] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {D : ℕ} (hD : ∀ u ∈ 𝒟, Φ.depDeg 𝒟 u ≤ D)
    (c : C) {t : ℕ} (ht : 1 ≤ t) :
    ((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card ≤ (3 * D ^ 2) ^ (t - 1) := by
  have hr := card_twoTrees_size_le_exp Φ hD c ht
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hle : (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) ≤ ((3 * D ^ 2 : ℕ) : ℝ) ^ (t - 1) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _
  have hcomb : (((Φ.twoTrees 𝒟 c).filter (fun T => T.card = t)).card : ℝ) ≤
      (((3 * D ^ 2) ^ (t - 1) : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow] using hr.trans hle
  exact_mod_cast hcomb

private lemma detMargEst_perTree_steps_le [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C)
    {𝒟 T : Finset C} {c : C} {q k D M B : ℕ} (hBpos : 0 < B) (hq2 : 2 ≤ q)
    (hq : ∀ v : V, Fintype.card (Q v) ≤ q)
    (hk : ∀ u ∈ 𝒟, (Φ.vbl u).card ≤ k) (hD : ∀ u ∈ 𝒟, Φ.depDeg 𝒟 u ≤ D)
    (O : ∀ _ : CSPEvalQuery Φ, Bool) (hT2 : T ∈ Φ.twoTrees 𝒟 c)
    (hih : ∀ i : Fin (nonFreeList Φ 𝒟 c T).length,
      (detMargEstAlg Φ (nonFreePrefix Φ 𝒟 c T (i.1 + 1))
        ((nonFreeList Φ 𝒟 c T)[i.1]'i.2) (M + 1 - T.card)).steps O ≤ B ^ (M + 1 - T.card)) :
    (detTreeTerm Φ 𝒟 c T (fun A d => detMargEstAlg Φ A d (M + 1 - T.card))).steps O +
      1 + 5 * (D + 1) ^ 2 * T.card ≤
      16 * (D * T.card + 1) * q ^ (k * (D * T.card + 1) + (k - 1)) +
        28 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) + 4 := by
  rw [detTreeTerm_eq Φ hT2, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost,
    steps_prodRecipAlg, List.map_map]
  have hprep := detLocalData_steps_le Φ hD hT2
  have heval : (evalCondProbAlg Φ 𝒟 c T).steps O ≤
      16 * (D * T.card + 1) * q ^ (k * (D * T.card + 1) + (k - 1)) := by
    have hkp : k ≤ q ^ (k - 1) :=
      (show k ≤ k - 1 + 1 by omega).trans
        ((add_one_le_two_pow _).trans (Nat.pow_le_pow_left hq2 _))
    refine (queries_evalCondProbAlg_le Φ hq hk hD hT2 O).2.trans ?_
    rw [pow_add, show 16 * (k * (D * T.card + 1)) * q ^ (k * (D * T.card + 1)) =
      16 * (D * T.card + 1) * (q ^ (k * (D * T.card + 1)) * k) by ring]
    gcongr
  have hlen := nonFreeList_length_le Φ hD hT2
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
    calc _ ≤ ((List.finRange (nonFreeList Φ 𝒟 c T).length).map
          (fun _ => B ^ (M + 1 - T.card) + 1)).sum :=
          List.sum_le_sum fun i _ => Nat.add_le_add_right (hih i) 1
      _ = (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1) := by
          rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  have hBpow : 1 ≤ B ^ (M + 1 - T.card) := Nat.one_le_pow _ _ hBpos
  have hchild2 : (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1) ≤
      2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) := by
    have h2B : B ^ (M + 1 - T.card) + 1 ≤ 2 * B ^ (M + 1 - T.card) := by omega
    calc (nonFreeList Φ 𝒟 c T).length * (B ^ (M + 1 - T.card) + 1)
        ≤ ((D + 1) ^ 2 * T.card) * (2 * B ^ (M + 1 - T.card)) := Nat.mul_le_mul hlen2 h2B
      _ = 2 * (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) := by ring
  have hroom : (D + 1) ^ 2 * T.card ≤ (D + 1) ^ 2 * T.card * B ^ (M + 1 - T.card) :=
    Nat.le_mul_of_pos_right _ hBpow
  have hDt : D * T.card ≤ (D + 1) ^ 2 * T.card :=
    Nat.mul_le_mul_right _ (by nlinarith)
  linarith

private lemma detMargEst_evalPart_le {q k D M r : ℕ} (hq2 : 2 ≤ q) (hD1 : 1 ≤ D) :
    let B : ℕ := 32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1))
    2 * ((3 * D ^ 2) ^ r * (16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1))) *
      2 ^ (r + 1)) ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by
  intro B
  have hqpow_le :
      q ^ (k * (D * (r + 1) + 1) + (k - 1)) ≤ (q ^ (2 * k * D + (k - 1))) ^ (r + 1) := by
    rw [← pow_mul]
    have h1 : D * (r + 1) + 1 ≤ 2 * D * (r + 1) := by nlinarith
    have hexp : k * (D * (r + 1) + 1) ≤ 2 * k * D * (r + 1) :=
      (Nat.mul_le_mul_left k h1).trans (le_of_eq (by ring))
    rw [add_mul (2 * k * D) (k - 1)]
    exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add hexp
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos r)))
  have hDt_le : D * (r + 1) + 1 ≤ (D + 1) * (r + 1) := by nlinarith
  have hD14 : 2 * (D + 1) ≤ (D + 1) ^ 2 := by nlinarith
  have hD24 : (D + 1) ^ 2 ≤ (D + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos D) (by decide)
  have hDsq : D ^ 2 ≤ (D + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ D) 2
  have hcoef : 64 * (D + 1) ≤ 32 * (D + 1) ^ 4 := by omega
  have h12_le : 12 * D ^ 2 ≤ 32 * (D + 1) ^ 4 := by omega
  have hBpos : 1 ≤ B ^ (M + 1 - (r + 1)) := Nat.one_le_pow _ _ (by positivity)
  have hpow12 : (3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r = (12 * D ^ 2) ^ r := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  calc 2 * ((3 * D ^ 2) ^ r * (16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1))) *
          2 ^ (r + 1))
      ≤ 2 * ((3 * D ^ 2) ^ r * (16 * ((D + 1) * (r + 1)) * (q ^ (2 * k * D + (k - 1))) ^ (r + 1)) *
          2 ^ (r + 1)) := by gcongr
    _ = 64 * (D + 1) * ((3 * D ^ 2) ^ r * 2 ^ r * (r + 1)) *
        (q ^ (2 * k * D + (k - 1))) ^ (r + 1) := by
        rw [pow_succ]; ring
    _ ≤ 64 * (D + 1) * ((3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r) *
        (q ^ (2 * k * D + (k - 1))) ^ (r + 1) := by
        gcongr; exact add_one_le_two_pow r
    _ = 64 * (D + 1) * (12 * D ^ 2) ^ r * (q ^ (2 * k * D + (k - 1))) ^ (r + 1) := by
        rw [hpow12]
    _ ≤ (32 * (D + 1) ^ 4) * (32 * (D + 1) ^ 4) ^ r * (q ^ (2 * k * D + (k - 1))) ^ (r + 1) := by
        gcongr
    _ = B ^ (r + 1) := by rw [← pow_succ', ← mul_pow]
    _ ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := Nat.le_mul_of_pos_right _ hBpos

private lemma detMargEst_recPart_le {q k D M r : ℕ} (hq2 : 2 ≤ q) (hD1 : 1 ≤ D) :
    let B : ℕ := 32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1))
    2 * ((3 * D ^ 2) ^ r * (32 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) *
      2 ^ (r + 1)) ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by
  intro B
  have hD24 : (D + 1) ^ 2 ≤ (D + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos D) (by decide)
  have hDsq : D ^ 2 ≤ (D + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ D) 2
  have hcoef : 128 * (D + 1) ^ 2 ≤ 32 * (D + 1) ^ 4 := by
    have h4 : 4 ≤ (D + 1) ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right ((D + 1) ^ 2) h4]
  have h12_le : 12 * D ^ 2 ≤ 32 * (D + 1) ^ 4 := by omega
  have hqpos : 1 ≤ (q ^ (2 * k * D + (k - 1))) ^ (r + 1) := Nat.one_le_pow _ _ (by positivity)
  have hpow12 : (3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r = (12 * D ^ 2) ^ r := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  calc 2 * ((3 * D ^ 2) ^ r * (32 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) *
          2 ^ (r + 1))
      = 128 * (D + 1) ^ 2 * ((3 * D ^ 2) ^ r * 2 ^ r * (r + 1)) * B ^ (M + 1 - (r + 1)) := by
        rw [pow_succ]; ring
    _ ≤ 128 * (D + 1) ^ 2 * ((3 * D ^ 2) ^ r * 2 ^ r * 2 ^ r) * B ^ (M + 1 - (r + 1)) := by
        gcongr; exact add_one_le_two_pow r
    _ = 128 * (D + 1) ^ 2 * (12 * D ^ 2) ^ r * B ^ (M + 1 - (r + 1)) := by
        rw [hpow12]
    _ ≤ (32 * (D + 1) ^ 4) * (32 * (D + 1) ^ 4) ^ r * B ^ (M + 1 - (r + 1)) := by gcongr
    _ = (32 * (D + 1) ^ 4) ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by rw [← pow_succ']
    _ ≤ ((32 * (D + 1) ^ 4) ^ (r + 1) * (q ^ (2 * k * D + (k - 1))) ^ (r + 1)) *
        B ^ (M + 1 - (r + 1)) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hqpos)
    _ = B ^ (r + 1) * B ^ (M + 1 - (r + 1)) := by rw [← mul_pow]

private lemma detMargEst_size_term_le {q k D M t : ℕ} (hq2 : 2 ≤ q) (hD1 : 1 ≤ D)
    (ht : t ∈ Finset.Icc 1 (M + 1)) :
    let B : ℕ := 32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1))
    (3 * D ^ 2) ^ (t - 1) *
      (16 * (D * t + 1) * q ^ (k * (D * t + 1) + (k - 1)) +
        28 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) * 2 ^ t ≤ B ^ (M + 1) := by
  intro B
  rw [Finset.mem_Icc] at ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ht ⊢
  have h4_le : 4 ≤ 4 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) := by
    have : 1 ≤ B ^ (M + 1 - (r + 1)) := Nat.one_le_pow _ _ (by positivity)
    have : 1 ≤ (D + 1) ^ 2 * (r + 1) := by nlinarith
    nlinarith
  have hmid :
      16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1)) +
        28 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) + 4 ≤
      16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1)) +
        32 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) := by
    have h32 : 28 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) +
        4 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) =
        32 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) := by ring
    omega
  have hcomb :
      2 * ((3 * D ^ 2) ^ r *
        (16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1)) +
          28 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1)) + 4) * 2 ^ (r + 1)) ≤
      2 * (B ^ (r + 1) * B ^ (M + 1 - (r + 1))) := by
    calc _ ≤ 2 * ((3 * D ^ 2) ^ r *
          (16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1)) +
            32 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) * 2 ^ (r + 1)) := by gcongr
      _ = 2 * ((3 * D ^ 2) ^ r * (16 * (D * (r + 1) + 1) * q ^ (k * (D * (r + 1) + 1) + (k - 1))) *
            2 ^ (r + 1)) +
          2 * ((3 * D ^ 2) ^ r * (32 * (D + 1) ^ 2 * (r + 1) * B ^ (M + 1 - (r + 1))) *
            2 ^ (r + 1)) := by ring
      _ ≤ B ^ (r + 1) * B ^ (M + 1 - (r + 1)) + B ^ (r + 1) * B ^ (M + 1 - (r + 1)) :=
          Nat.add_le_add (detMargEst_evalPart_le hq2 hD1) (detMargEst_recPart_le hq2 hD1)
      _ = 2 * (B ^ (r + 1) * B ^ (M + 1 - (r + 1))) := by ring
  rw [show B ^ (M + 1) = B ^ (r + 1) * B ^ (M + 1 - (r + 1)) by
    rw [← pow_add, Nat.add_sub_of_le ht.2]]
  omega

private lemma sum_Icc_half_pow_le_one (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ t ≤ 1 := by
  have hshift : ∑ t ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ t =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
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
      | succ k => simp only [Nat.add_sub_cancel, pow_succ']
  rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ n := by
    ring
  rw [hsimp]
  linarith

private lemma detMargEst_sum_size_terms_le {q k D M : ℕ} (hq2 : 2 ≤ q) (hD1 : 1 ≤ D) :
    let B : ℕ := 32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1))
    ∑ t ∈ Finset.Icc 1 (M + 1),
      (3 * D ^ 2) ^ (t - 1) *
        (16 * (D * t + 1) * q ^ (k * (D * t + 1) + (k - 1)) +
          28 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) ≤ B ^ (M + 1) := by
  intro B
  have hreal : ((∑ t ∈ Finset.Icc 1 (M + 1),
      (3 * D ^ 2) ^ (t - 1) *
        (16 * (D * t + 1) * q ^ (k * (D * t + 1) + (k - 1)) +
          28 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4) : ℕ) : ℝ) ≤ (B ^ (M + 1) : ℝ) := by
    push_cast
    calc ∑ t ∈ Finset.Icc 1 (M + 1),
          ((3 * D ^ 2 : ℝ) ^ (t - 1) *
            (16 * ((D : ℝ) * t + 1) * (q : ℝ) ^ (k * (D * t + 1) + (k - 1)) +
              28 * ((D : ℝ) + 1) ^ 2 * t * (B : ℝ) ^ (M + 1 - t) + 4))
        ≤ ∑ t ∈ Finset.Icc 1 (M + 1), (B : ℝ) ^ (M + 1) * ((1 / 2 : ℝ) ^ t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hcast : ((3 * D ^ 2 : ℝ) ^ (t - 1) *
              (16 * ((D : ℝ) * t + 1) * (q : ℝ) ^ (k * (D * t + 1) + (k - 1)) +
                28 * ((D : ℝ) + 1) ^ 2 * t * (B : ℝ) ^ (M + 1 - t) + 4)) * (2 : ℝ) ^ t ≤
              (B : ℝ) ^ (M + 1) := by
            exact_mod_cast detMargEst_size_term_le (k := k) hq2 hD1 ht
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact hcast
      _ = (B : ℝ) ^ (M + 1) * ∑ t ∈ Finset.Icc 1 (M + 1), (1 / 2 : ℝ) ^ t := by
          rw [Finset.mul_sum]
      _ ≤ (B : ℝ) ^ (M + 1) * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le_one (M + 1)) (by positivity)
      _ = (B : ℝ) ^ (M + 1) := mul_one _
  exact_mod_cast hreal

private lemma detMargEst_group_by_card_le [DecidableEq V] [Finite C] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒟 : Finset C} {D M : ℕ}
    (hD : ∀ u ∈ 𝒟, Φ.depDeg 𝒟 u ≤ D) (c : C) (f : ℕ → ℕ) :
    ∑ T ∈ (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1), f T.card ≤
      ∑ t ∈ Finset.Icc 1 (M + 1), (3 * D ^ 2) ^ (t - 1) * f t := by
  let S := (Φ.twoTrees 𝒟 c).filter (fun T => T.card ≤ M + 1)
  have hmaps : ∀ T ∈ S, T.card ∈ Finset.Icc 1 (M + 1) := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hT2, hle⟩
    rcases (Φ.mem_twoTrees_iff 𝒟 c T).mp hT2 with ⟨_, _, hT_tree⟩
    exact Finset.mem_Icc.mpr ⟨hT_tree.nonempty.card_pos, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun t ht => ?_
  have hfib_sub : S.filter (fun T => T.card = t) ⊆
      (Φ.twoTrees 𝒟 c).filter (fun T => T.card = t) := fun T hT => by
    rcases Finset.mem_filter.mp hT with ⟨hTS, hcard⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hTS).1, hcard⟩
  calc ∑ T ∈ S.filter (fun T => T.card = t), f T.card
      = ∑ _T ∈ S.filter (fun T => T.card = t), f t :=
        Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    _ = (S.filter (fun T => T.card = t)).card * f t := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 * D ^ 2) ^ (t - 1) * f t :=
        Nat.mul_le_mul_right _
          ((Finset.card_le_card hfib_sub).trans
            (card_twoTrees_size_le_nat Φ hD c (Finset.mem_Icc.mp ht).1))

/-- **Lemma 4.1 (`lem:ratio-2-tree-efficiency`)**:
for `q ≥ 2`, `k ≥ 2`, `D ≥ 1`, every invocation `detMargEstAlg Φ 𝒟 c L` uses at most
`B^L ≤ q^(7 * k * D * L)` oracle queries and steps (`B = 32 * (D + 1)^4 * q^(2 * k * D + (k - 1))`).
The bound includes generating and visiting the trees and constructing the child prefixes. -/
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
  let B : ℕ := 32 * (D + 1) ^ 4 * q ^ (2 * k * D + (k - 1))
  have hBpos : 0 < B := by dsimp only [B]; positivity
  suffices hsteps : ∀ L : ℕ, ∀ 𝒟 ⊆ 𝒞, ∀ c ∈ 𝒟, (detMargEstAlg Φ 𝒟 c L).steps O ≤ B ^ L by
    intro 𝒟 hDsub c hc
    have hs : (detMargEstAlg Φ 𝒟 c L).steps O ≤ q ^ (7 * k * D * L) := by
      calc (detMargEstAlg Φ 𝒟 c L).steps O ≤ B ^ L := hsteps L 𝒟 hDsub c hc
        _ ≤ (q ^ (7 * k * D)) ^ L := Nat.pow_le_pow_left (detMargEstBase_le_pow hq2 hk2 hD1) L
        _ = q ^ (7 * k * D * L) := (pow_mul _ _ _).symm
    exact ⟨hs, (OracleAlg.queries_le_steps _ O).trans hs⟩
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro 𝒟 hDsub c hc
    cases L with
    | zero => simp only [detMargEstAlg, OracleAlg.steps_pure, pow_zero, zero_le]
    | succ M =>
      have hD_𝒟 : ∀ u ∈ 𝒟, Φ.depDeg 𝒟 u ≤ D :=
        fun u hu => (Φ.depDeg_mono hDsub u).trans (hD u (hDsub hu))
      have hk_𝒟 : ∀ u ∈ 𝒟, (Φ.vbl u).card ≤ k := fun u hu => hk u (hDsub hu)
      let f : ℕ → ℕ := fun t =>
        16 * (D * t + 1) * q ^ (k * (D * t + 1) + (k - 1)) +
          28 * (D + 1) ^ 2 * t * B ^ (M + 1 - t) + 4
      rw [detMargEstAlg, OracleAlg.steps_mapWithCost, steps_sumAlg, (enumerateTrees_eq Φ hc M).1,
        List.map_map, list_sum_map_toList]
      refine le_trans (Nat.add_le_add_left (enumerateTrees_steps_le Φ hc hD_𝒟 M) _) ?_
      rw [← Finset.sum_add_distrib]
      refine le_trans ?_ ((detMargEst_group_by_card_le Φ hD_𝒟 c f).trans
        (detMargEst_sum_size_terms_le hq2 hD1))
      refine Finset.sum_le_sum fun T hT => ?_
      have hT2 : T ∈ Φ.twoTrees 𝒟 c := (Finset.mem_filter.mp hT).1
      have ht : 1 ≤ T.card := ((Φ.mem_twoTrees_iff _ _ _).mp hT2).2.2.nonempty.card_pos
      rw [Function.comp_apply, dite_eq_left ht]
      apply detMargEst_perTree_steps_le Φ hBpos hq2 hq hk_𝒟 hD_𝒟 O hT2
      intro i
      obtain ⟨hsub, hmem⟩ := nonFreePrefix_subset_and_mem Φ 𝒟 T c i
      exact ih (M + 1 - T.card) (by omega) _ (hsub.trans hDsub) _ hmem

end DeterministicOracleCore

end Papers.arxiv_2608_08616
