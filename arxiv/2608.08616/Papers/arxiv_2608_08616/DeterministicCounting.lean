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

public import Papers.arxiv_2608_08616.CountSetup
public import Papers.arxiv_2608_08616.DeterministicCountingCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Deterministic Approximate Counting (Theorem 1.2)

This module re-exports `Papers.arxiv_2608_08616.DeterministicCountingCore` (Section 4.1–4.2
evaluation-oracle interface under **Assumption 1**, `evalCondProbAlg`, `detMargEstAlg`,
`run_detMargEstAlg`, and **Lemma 4.1** `lem:ratio-2-tree-efficiency`) and completes Section 4.2
of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Deterministic counting oracle algorithm**: truncation budget `detCountBudget`, product
   combinator `prodOneSubAlg`, and `detCountAlg`.
2. **Telescoping partition function identity (Eq. 22)** `partitionFun_eq_prod_one_sub_marginal`
   and the variable–constraint double-counting bound `card_constraints_le_card_vars_mul`
   (`m ≤ n (D + 1)`).
3. **Theorem 1.2 (`thm:fptas-counting-LLL`)**: `deterministic_approximate_counting`, combining
   **Lemma 4.1** (`lem:ratio-2-tree-efficiency`), **Lemma 4.2** (`lem:free-1-probability`),
   **Lemma 4.3** (`lem:ratio-2-tree-correctness`), and **Lemma 3.1** (`lem:marginal-bound`) under
   **Condition 1.1** (`cond:sym-counting-LLL`) to prove `(1 - ε) Z(𝒞) ≤ Ẑ ≤ (1 + ε) Z(𝒞)` with
   `(n D / ε)^{O(k D log q)}` oracle calls and steps.
-/

public section

open Finset QueryComplexity
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 4. Deterministic Approximate Counting Algorithm and Theorem 1.2 -/

section DeterministicCountingAlgorithm

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Truncation budget `L = ⌈log_{1.1}(40 m / ε)⌉` from Section 4.2 (`0` when `m = 0`). -/
@[expose] noncomputable def detCountBudget (m : ℕ) (ε : ℝ) : ℕ :=
  if m = 0 then 0 else Nat.ceil (Real.log (40 * (m : ℝ) / ε) / Real.log 1.1)

/-- Fold the marginal estimates, paying for one subtraction and one multiplication per factor. -/
@[expose] noncomputable def prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*} :
    List (OracleAlg Q_t A_t ℝ) → OracleAlg Q_t A_t ℝ
  | [] => OracleAlg.pure 1
  | a :: tl =>
    a.bind fun x =>
      (prodOneSubAlg tl).mapWithCost 2 fun prod => (1 - x) * prod

lemma run_prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodOneSubAlg L).run O = (L.map (fun a => 1 - a.run O)).prod := by
  induction L with
  | nil => simp only [prodOneSubAlg, OracleAlg.run_pure, List.map_nil, List.prod_nil]
  | cons a tl ih =>
    simp only [prodOneSubAlg, OracleAlg.run_bind, OracleAlg.run_mapWithCost, ih,
      List.map_cons, List.prod_cons]

lemma steps_prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodOneSubAlg L).steps O = (L.map (fun a => a.steps O + 2)).sum := by
  induction L with
  | nil => simp only [prodOneSubAlg, OracleAlg.steps_pure, List.map_nil, List.sum_nil]
  | cons a tl ih =>
    simp only [prodOneSubAlg, OracleAlg.steps_bind, OracleAlg.steps_mapWithCost, ih,
      List.map_cons, List.sum_cons]
    omega

lemma queries_prodOneSubAlg {Q_t : Type*} {A_t : Q_t → Type*}
    (L : List (OracleAlg Q_t A_t ℝ)) (O : ∀ q, A_t q) :
    (prodOneSubAlg L).queries O = (L.map (fun a => a.queries O)).sum := by
  induction L with
  | nil => simp only [prodOneSubAlg, OracleAlg.queries_pure, List.map_nil, List.sum_nil]
  | cons a tl ih =>
    simp only [prodOneSubAlg, OracleAlg.queries_bind, OracleAlg.queries_mapWithCost, ih,
      List.map_cons, List.sum_cons]

/-- Explicit deterministic approximate counting oracle algorithm `detCountAlg`
(**Theorem 1.2**, `thm:fptas-counting-LLL`). -/
@[expose] noncomputable def detCountAlg [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (ε : ℝ) :
    OracleAlg (CSPEvalQuery Φ) (fun _ => Bool) ℝ :=
  let N := domainProduct Q
  let A := childScan (𝒞.sort (· ≤ ·)) ∅
  let L := detCountBudget 𝒞.card ε
  let factors := A.1.map fun e => detMargEstAlg Φ e.1 e.2 L
  (prodOneSubAlg factors).mapWithCost (1 + N.2 + A.2) fun p => (N.1 : ℝ) * p

private lemma detCountAlg_eq [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (ε : ℝ) :
    let cs := 𝒞.sort (· ≤ ·)
    let L := detCountBudget 𝒞.card ε
    detCountAlg Φ 𝒞 ε =
      (prodOneSubAlg ((List.finRange cs.length).map fun i =>
        detMargEstAlg Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L)).mapWithCost
        (1 + Fintype.card V + 𝒞.card) fun p => (Fintype.card (Assignment V Q) : ℝ) * p := by
  simp only [detCountAlg, childScan_val, childScan_steps, domainProduct_val, domainProduct_steps,
    Finset.length_sort, List.map_map, Function.comp_def, Finset.empty_union]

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
    ext x
    simp only [Finset.empty_union, List.mem_toFinset, cs, Finset.mem_sort]
  rw [hunion, Φ.partitionFun_empty, Finset.prod_inv_distrib] at htele
  have hZpos : (Φ.partitionFun 𝒞 : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (hpos 𝒞 Finset.Subset.rfl)
  have hprod_ne : ∏ i : Fin cs.length,
      (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [Φ.one_sub_marginalViolProb]
    have hsub_i : (cs.take (i.1 + 1)).toFinset ⊆ 𝒞 := (countPrefix_mem 𝒞 i).1
    have h1 : 0 < Φ.partitionFun ((cs.take (i.1 + 1)).toFinset) := hpos _ hsub_i
    have h2 : 0 < Φ.partitionFun (((cs.take (i.1 + 1)).toFinset).erase (cs[i.1]'i.2)) :=
      hpos _ (Finset.Subset.trans (Finset.erase_subset _ _) hsub_i)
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

/-- Mean-value log-ratio bound: for `a, b ≤ t < 1`,
`|log((1 - a) / (1 - b))| ≤ |a - b| / (1 - t)`. -/
private lemma abs_log_div_one_sub_le {t a b : ℝ} (ht : t < 1)
    (ha : a ≤ t) (hb : b ≤ t) :
    |Real.log ((1 - a) / (1 - b))| ≤ |a - b| / (1 - t) := by
  have ha_pos : 0 < 1 - a := by linarith
  have hb_pos : 0 < 1 - b := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos)]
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

/-- Constraint count bound `m ≤ n (D + 1)` from Section 1 (variable–constraint double counting). -/
theorem card_constraints_le_card_vars_mul [Fintype V] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) :
    𝒞.card ≤ Fintype.card V * (D + 1) := by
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
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc 𝒞.card
      = ∑ v : V, (𝒞.filter (fun c => rep c = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
            exists_eq_right']
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro c h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ ≤ ∑ _v : V, (D + 1) := Finset.sum_le_sum fun v _ => hfiber v
    _ = Fintype.card V * (D + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma detCountAlg_cost_le [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {q k D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (hq : ∀ v : V, Fintype.card (Q v) ≤ q) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (ε : ℝ) (O : ∀ _ : CSPEvalQuery Φ, Bool) :
    let L := detCountBudget 𝒞.card ε
    (detCountAlg Φ 𝒞 ε).queries O ≤ 𝒞.card * q ^ (7 * k * D * L) ∧
    (detCountAlg Φ 𝒞 ε).steps O ≤
      1 + Fintype.card V + 𝒞.card * (q ^ (7 * k * D * L) + 3) := by
  intro L
  let cs := 𝒞.sort (· ≤ ·)
  have hcs_len : cs.length = 𝒞.card := Finset.length_sort (· ≤ ·)
  let factor := fun i : Fin cs.length =>
    detMargEstAlg Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L
  have hb (i : Fin cs.length) : (factor i).steps O ≤ q ^ (7 * k * D * L) := by
    obtain ⟨hsub, hmem⟩ := countPrefix_mem 𝒞 i
    exact (steps_detMargEstAlg_le Φ hq2 hk2 h.one_le_D hq hk h.depDeg_le O L _ hsub _ hmem).1
  have hs {f : Fin cs.length → ℕ} {b : ℕ} (hf : ∀ i, f i ≤ b) :
      ((List.finRange cs.length).map f).sum ≤ 𝒞.card * b := by
    calc _ ≤ ((List.finRange cs.length).map (fun _ => b)).sum :=
            List.sum_le_sum fun i _ => hf i
      _ = 𝒞.card * b := by rw [List.map_const', List.sum_replicate, List.length_finRange,
        smul_eq_mul, hcs_len]
  rw [detCountAlg_eq, OracleAlg.queries_mapWithCost, queries_prodOneSubAlg, List.map_map,
    OracleAlg.steps_mapWithCost, steps_prodOneSubAlg, List.map_map]
  refine ⟨hs (fun i => (OracleAlg.queries_le_steps _ O).trans (hb i)), ?_⟩
  have hsum := hs (f := fun i => (factor i).steps O + 2)
    (fun i => Nat.add_le_add_right (hb i) 2)
  exact (Nat.add_le_add_right hsum _).trans_eq (by ring)

private lemma run_detCountAlg_eq_prod [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) (ε : ℝ) :
    let cs := 𝒞.sort (· ≤ ·)
    let L := detCountBudget 𝒞.card ε
    (detCountAlg Φ 𝒞 ε).run Φ.evalOracle =
      (Fintype.card (Assignment V Q) : ℝ) *
        ∏ i : Fin cs.length,
          (1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L) := by
  intro cs L
  rw [detCountAlg_eq, OracleAlg.run_mapWithCost, run_prodOneSubAlg, List.map_map]
  congr 1
  rw [← Fin.prod_univ_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨hsub, hmem⟩ := countPrefix_mem 𝒞 i
  rw [Function.comp_apply, run_detMargEstAlg Φ h L _ hsub _ hmem]

private lemma two_mul_p_le_half_of_lll [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [DecidableEq C] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) : 2 * p ≤ 1 / 2 := by
  have hp0 : 0 ≤ p := h.p_nonneg
  have hlll' : 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1 := h.lll
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h.one_le_D
  have h4 : (4 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have h1 : 4 * Real.exp 1 * p * 4 ≤ 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

private lemma detCountBudget_err_le {m : ℕ} {ε : ℝ} (hm0 : m ≠ 0) (hε0 : 0 < ε) :
    4 * (0.9 : ℝ) ^ detCountBudget m ε ≤ 0.1 * ε / (m : ℝ) := by
  let L := detCountBudget m ε
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hlog11_pos : 0 < Real.log (1.1 : ℝ) := Real.log_pos (by norm_num)
  have hL_ge : Real.log (40 * (m : ℝ) / ε) / Real.log 1.1 ≤ (L : ℝ) := by
    simp only [L, detCountBudget, hm0, ite_false]
    exact Nat.le_ceil _
  have h11_pow : 40 * (m : ℝ) / ε ≤ (1.1 : ℝ) ^ L := by
    have h1 : Real.log (40 * (m : ℝ) / ε) ≤ (L : ℝ) * Real.log 1.1 :=
      (div_le_iff₀ hlog11_pos).mp hL_ge
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  have hpow_le : (0.9 : ℝ) ^ L ≤ ((1.1 : ℝ) ^ L)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (0.9 : ℝ) ≤ (1.1 : ℝ)⁻¹) L
  have hinv_le : ((1.1 : ℝ) ^ L)⁻¹ ≤ (40 * (m : ℝ) / ε)⁻¹ := inv_anti₀ (by positivity) h11_pow
  have h4 : 4 * (40 * (m : ℝ) / ε)⁻¹ = 0.1 * ε / (m : ℝ) := by
    field_simp [ne_of_gt hm_real, ne_of_gt hε0]; ring
  calc 4 * (0.9 : ℝ) ^ L ≤ 4 * ((1.1 : ℝ) ^ L)⁻¹ := by gcongr
    _ ≤ 4 * (40 * (m : ℝ) / ε)⁻¹ := by gcongr
    _ = 0.1 * ε / (m : ℝ) := h4

private lemma exp_small_approx_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ Real.exp (-(0.2 * ε)) ∧ Real.exp (0.2 * ε) ≤ 1 + ε := by
  refine ⟨by linarith [Real.add_one_le_exp (-(0.2 * ε))], ?_⟩
  have h1 := Real.exp_bound (x := 0.2 * ε) (n := 2)
    (by rw [abs_of_pos (by positivity)]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h1
  have h2 := (abs_sub_le_iff.mp h1).1
  rw [abs_of_pos (by positivity)] at h2
  nlinarith

private lemma abs_log_detCount_ratio_le [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) {ε : ℝ} (hε0 : 0 < ε) (hm0 : 𝒞.card ≠ 0) :
    let Zhat := (detCountAlg Φ 𝒞 ε).run Φ.evalOracle
    0 < Zhat ∧ |Real.log (Zhat / (Φ.partitionFun 𝒞 : ℝ))| ≤ 0.2 * ε := by
  intro Zhat
  classical
  let cs := 𝒞.sort (· ≤ ·)
  let L := detCountBudget 𝒞.card ε
  have hcs_len : cs.length = 𝒞.card := Finset.length_sort (· ≤ ·)
  have hm_real : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have h2p : 2 * p ≤ 1 / 2 := two_mul_p_le_half_of_lll Φ h
  have h09L : 4 * (0.9 : ℝ) ^ L ≤ 0.1 * ε / (𝒞.card : ℝ) := detCountBudget_err_le hm0 hε0
  have hZhat_prod := run_detCountAlg_eq_prod Φ h ε
  have hZ_prod := partitionFun_eq_prod_one_sub_marginal Φ 𝒞
    (fun 𝒟 h𝒟 => Φ.partitionFun_pos_of_countingLLL (h.mono h𝒟))
  have hfactor_pos : ∀ i : Fin cs.length,
      0 < 1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L ∧
      0 < 1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) := by
    intro i
    obtain ⟨hsub, hmem⟩ := countPrefix_mem 𝒞 i
    have hest := (truncMargEst_correctness Φ h L _ hsub _ hmem).1
    have htrue := Φ.marginalViolProb_bounds (h.mono hsub) hmem
    exact ⟨by linarith [h.p_nonneg], by linarith [h.p_nonneg]⟩
  have hZhat_pos : 0 < Zhat := by
    dsimp only [Zhat]
    rw [hZhat_prod]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Finset.prod_pos fun i _ => (hfactor_pos i).1)
  refine ⟨hZhat_pos, ?_⟩
  have hQne : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hratio : Zhat / (Φ.partitionFun 𝒞 : ℝ) =
      ∏ i : Fin cs.length,
        (1 - truncMargEst Φ ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2) L) /
        (1 - Φ.marginalViolProb ((cs.take (i.1 + 1)).toFinset) (cs[i.1]'i.2)) := by
    dsimp only [Zhat]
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
        obtain ⟨hsub, hmem⟩ := countPrefix_mem 𝒞 i
        have hcorr := truncMargEst_correctness Φ h L _ hsub _ hmem
        have htrue := Φ.marginalViolProb_bounds (h.mono hsub) hmem
        have hmv := abs_log_div_one_sub_le (t := 2 * p) (by linarith) hcorr.1.2
          (by linarith [h.p_nonneg])
        exact hmv.trans (div_le_div_of_nonneg_right (hcorr.2.trans h09L) (by linarith))
    _ = (𝒞.card : ℝ) * ((0.1 * ε / (𝒞.card : ℝ)) / (1 - 2 * p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcs_len]
    _ = 0.1 * ε / (1 - 2 * p) := by field_simp [ne_of_gt hm_real]
    _ ≤ 0.2 * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Theorem 1.2 (`thm:fptas-counting-LLL`, Deterministic Approximate Counting)**:
given a CSP formula `Φ` satisfying **Condition 1.1** (`cond:sym-counting-LLL`,
`4 e p (D+1)^2 ≤ 1`) with `q ≥ 2`, `k ≥ 2`, `D ≥ 1`, access to the evaluation oracle
`Φ.evalOracle` (**Assumption 1**, `assumption:evaluation-oracle`), and `0 < ε < 1`, the
deterministic oracle algorithm `detCountAlg Φ 𝒞 ε` outputs an estimate `Ẑ` satisfying
`(1 - ε) Z(𝒞) ≤ Ẑ ≤ (1 + ε) Z(𝒞)`,
using at most `m * q^(7 k D L)` oracle queries and `1 + n + m * (q^(7 k D L) + 3)` steps
(which is `(n D / ε)^{O(k D log q)}` since `m ≤ n (D + 1)` and `L = ⌈log_{1.1}(40 m / ε)⌉`).
The decision tree includes the rooted-tree search, boundary scans, child prefixes,
local enumeration and oracle evaluations. The initial constraint order is shared. -/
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
      (detCountAlg Φ 𝒞 ε).queries O ≤ 𝒞.card * q ^ (7 * k * D * L) ∧
      (detCountAlg Φ 𝒞 ε).steps O ≤
        1 + Fintype.card V + 𝒞.card * (q ^ (7 * k * D * L) + 3)) := by
  intro Zhat L
  have hZpos : 0 < (Φ.partitionFun 𝒞 : ℝ) :=
    Nat.cast_pos.mpr (Φ.partitionFun_pos_of_countingLLL h)
  have hcost : ∀ O : ∀ _ : CSPEvalQuery Φ, Bool,
      (detCountAlg Φ 𝒞 ε).queries O ≤ 𝒞.card * q ^ (7 * k * D * L) ∧
      (detCountAlg Φ 𝒞 ε).steps O ≤
        1 + Fintype.card V + 𝒞.card * (q ^ (7 * k * D * L) + 3) :=
    fun O => detCountAlg_cost_le Φ h hq2 hk2 hq hk ε O
  by_cases hm0 : 𝒞.card = 0
  · have hCemp : 𝒞 = ∅ := Finset.card_eq_zero.mp hm0
    have hZhat_eq : Zhat = (Φ.partitionFun 𝒞 : ℝ) := by
      dsimp only [Zhat]
      rw [hCemp, detCountAlg_eq, OracleAlg.run_mapWithCost, run_prodOneSubAlg, List.map_map,
        ← Fin.prod_univ_def, CSPFormula.partitionFun_empty, Finset.prod_eq_one, mul_one]
      intro i _
      exact absurd (by simpa only [Finset.sort_empty, List.length_nil] using i.2)
        (Nat.not_lt_zero _)
    rw [hZhat_eq]
    exact ⟨by nlinarith, by nlinarith, hcost⟩
  obtain ⟨hZhat_pos, hlog_ratio⟩ := abs_log_detCount_ratio_le Φ h hε0 hm0
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_small_approx_bounds hε0 hε1
  have hbounds := abs_le.mp hlog_ratio
  have hlo : (1 - ε) * (Φ.partitionFun 𝒞 : ℝ) ≤ Zhat := by
    have h1 : Real.exp (-(0.2 * ε)) ≤ Zhat / (Φ.partitionFun 𝒞 : ℝ) := by
      have h2 := Real.exp_le_exp.mpr hbounds.1
      rwa [Real.exp_log (div_pos hZhat_pos hZpos)] at h2
    exact (le_div_iff₀ hZpos).mp (hexp_lo.trans h1)
  have hhi : Zhat ≤ (1 + ε) * (Φ.partitionFun 𝒞 : ℝ) := by
    have h1 : Zhat / (Φ.partitionFun 𝒞 : ℝ) ≤ Real.exp (0.2 * ε) := by
      have h2 := Real.exp_le_exp.mpr hbounds.2
      rwa [Real.exp_log (div_pos hZhat_pos hZpos)] at h2
    exact (div_le_iff₀ hZpos).mp (h1.trans hexp_hi)
  exact ⟨hlo, hhi, hcost⟩

end DeterministicCountingAlgorithm

end Papers.arxiv_2608_08616
