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

public import Papers.arxiv_2608_08616.DistributionalExpansion
public import Papers.arxiv_2608_08616.RecipSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1 (Core): Tree-Weight Bounds, Moments, and Local Redraw Experiment

This module supplies the core analytical bounds and local redraw primitive for Section 6.3
(`Propose`, **Algorithm 5**, **Lemma 6.3** `lem:samp-tree-law`) and Section 6.1–6.2 (`Update`,
**Algorithm 4**, **Lemma 6.2**) of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and
Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Analytical constants and single-tree weight bound** under **Condition 1.1**
   (`cond:sym-counting-LLL`, $4 e p (D + 1)^2 \le 1$): `neg_log_one_sub_le_add_sq`,
   `lemma17_constants` ($H = (1 - 1.2 p)^{-\Gamma} < 9/8$, $e p D^2 H < 9/32$, and branching
   factor $< 97/100$), `treeWeight_le_pow` ($w_T \le (p H)^{|T|}$ via **Lemma 3.1** and
   **Lemma 5.1**), `sum_pow_Icc_le`, and the shared quadratic half-series bound
   `sum_sq_mul_half_pow_Icc_le` ($\sum_{t=1}^N t^2 (1/2)^{t-1} \le 12$).
2. **Parity-wise, total, derivative, and moment tree-weight bounds** (via **Lemma 5.5**
   `lem:rooted-tree-coefficients` and **Lemma 6.1** `lem:distributional-2-tree-expansion`):
   `SumTreeWeightBounds` / `sum_treeWeight_bounds` ($\sum_{\text{even } T} w_T \le 1.2 p$,
   $\sum_{\text{odd } T} w_T \le 1.2 p$, $\sum_T w_T \le 2.4 p < 1$),
   `sum_card_mul_pow_le` ($\sum_T |T| (p H)^{|T|} \le (7/5) p H$), and
   `SumTreeWeightMoments` / `sum_treeWeight_moments`
   ($\sum_T |T| w_T \le 2 p / (1 - 2 p D^2)$ and $\sum_T |T|^2 w_T \le 24 p$).
3. **Local redraw experiment** (Section 6.3.1): `localExpFinalDraw`, `localExpPMF`,
   `LocalExpPMFSpec`, and `localExpPMF_spec`, proving violation probability $2 p_c / (1 + p_c)$,
   satisfaction probability $(1 - p_c) / (1 + p_c)$, and expected query/step cost
   $2 / (1 + p_c) \le 2$.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Analytical Constants and Single-Tree Weight Bound -/

section TreeWeightBounds

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

/-- Elementary logarithm bound: for `0 ≤ u ≤ 1/3`, `-Real.log (1 - u) ≤ u + u^2`. -/
lemma neg_log_one_sub_le_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hsum := Real.sum_le_exp_of_nonneg (x := u + u ^ 2) (by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one] at hsum
  have hexp_ge : 1 + u + u ^ 2 + u ^ 2 / 2 ≤ Real.exp (u + u ^ 2) := by
    have : (u + u ^ 2) ^ 2 / 2 ≥ u ^ 2 / 2 := by nlinarith
    linarith
  have hprod : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
    have h1 : 1 ≤ (1 - u) * (1 + u + u ^ 2 + u ^ 2 / 2) := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_ge h1u.le)
  have hlog : 0 ≤ Real.log ((1 - u) * Real.exp (u + u ^ 2)) := by
    rw [← Real.log_one]; exact Real.log_le_log zero_lt_one hprod
  rw [Real.log_mul (ne_of_gt h1u) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

private lemma lemma17_H_lt {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    p * Γ < 1 / 10.87 ∧ p < 23 / 1000 ∧ H < 9 / 8 := by
  intro Γ H
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by dsimp only [Γ]; nlinarith
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hcond : 4 * Real.exp 1 * (p * Γ) ≤ 1 := by
    dsimp only [CountingLLLCondition] at hLLL; dsimp only [Γ]; linarith
  have hpΓ_lt : p * Γ < 1 / 10.87 := by nlinarith
  have hp_lt : p < 23 / 1000 := by nlinarith
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp only [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hlogH : Real.log H ≤ 1137 / 10000 := by
    rw [hH_eq, Real.log_inv, Real.log_pow]
    have hnl := neg_log_one_sub_le_add_sq (u := 1.2 * p) (by linarith) (by linarith)
    have hnl2 : -Real.log (1 - 1.2 * p) ≤ 1.236 * p := by nlinarith
    have hΓeq : (((D + 1) ^ 2 : ℕ) : ℝ) = Γ := by dsimp only [Γ]; push_cast; ring
    rw [hΓeq]
    have hmul : Γ * (-Real.log (1 - 1.2 * p)) ≤ Γ * (1.236 * p) :=
      mul_le_mul_of_nonneg_left hnl2 (by linarith)
    nlinarith
  have hH_lt : H < 9 / 8 := by
    have h1 : H ≤ Real.exp (1137 / 10000 : ℝ) := by
      rw [← Real.exp_log hH_pos]; exact Real.exp_le_exp.mpr hlogH
    have hb := Real.exp_bound (x := (1137 / 10000 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    have h2 := (abs_sub_le_iff.mp hb).1
    norm_num at h2
    linarith
  exact ⟨hpΓ_lt, hp_lt, hH_lt⟩

private lemma lemma17_branch_lt {p H : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hH0 : 0 ≤ H)
    (hpΓ : p * ((D : ℝ) + 1) ^ 2 < 1 / 10.87) (hp_lt : p < 23 / 1000) (hH_lt : H < 9 / 8) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    (1 + 2.4 * p) * (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H) <
      97 / 100 := by
  intro Γ
  have hD2_lt : (D : ℝ) ^ 2 < Γ := by
    dsimp only [Γ]; nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hpD2_lt : p * (D : ℝ) ^ 2 < 1 / 10.87 := by
    have : p * (D : ℝ) ^ 2 ≤ p * Γ := mul_le_mul_of_nonneg_left hD2_lt.le hp0
    linarith
  have hden_gt : (81 / 100 : ℝ) < 1 - 2 * p * (D : ℝ) ^ 2 := by linarith
  have hpΓH_le : p * Γ * H ≤ (1 / 10.87) * (9 / 8) := by
    have h1 : p * Γ * H ≤ p * Γ * (9 / 8) :=
      mul_le_mul_of_nonneg_left hH_lt.le (by positivity)
    nlinarith
  have hdiv_le : 6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) ≤
      6 * ((1 / 10.87) * (9 / 8)) / (81 / 100) := by
    have h1 : 6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) ≤
        6 * ((1 / 10.87) * (9 / 8)) / (1 - 2 * p * (D : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_gt.le)
  have hinner : 6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H ≤
      6 * ((1 / 10.87) * (9 / 8)) / (81 / 100) + (7 / 5) * ((1 / 10.87) * (9 / 8)) := by
    linarith
  have h124 : 1 + 2.4 * p < 1 + 2.4 * (23 / 1000) := by linarith
  have hinner_nn :
      0 ≤ 6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H := by
    have : 0 < 1 - 2 * p * (D : ℝ) ^ 2 := by linarith
    positivity
  calc (1 + 2.4 * p) *
          (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H)
      ≤ (1 + 2.4 * (23 / 1000)) *
          (6 * ((1 / 10.87) * (9 / 8)) / (81 / 100) + (7 / 5) * ((1 / 10.87) * (9 / 8))) :=
        mul_le_mul h124.le hinner hinner_nn (by norm_num)
    _ < 97 / 100 := by norm_num

/-- Numerical constants from Section 6.3.1 (proof of **Lemma 6.3**, `lem:samp-tree-law`,
under **Condition 1.1**, `cond:sym-counting-LLL`). -/
lemma lemma17_constants {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    p * Γ < 1 / 10.87 ∧ p < 23 / 1000 ∧
      H < 9 / 8 ∧ Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 ∧
      (1 + 2.4 * p) * (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H) <
        97 / 100 := by
  intro Γ H
  obtain ⟨hpΓ_lt, hp_lt, hH_lt⟩ := lemma17_H_lt hp0 hD hLLL
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; rw [zpow_neg]; positivity
  have hD2_lt : (D : ℝ) ^ 2 < Γ := by
    dsimp only [Γ]; nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hcond : 4 * Real.exp 1 * (p * Γ) ≤ 1 := by
    dsimp only [CountingLLLCondition] at hLLL; dsimp only [Γ]; linarith
  have hepD2_le : Real.exp 1 * p * (D : ℝ) ^ 2 ≤ 1 / 4 := by
    have : Real.exp 1 * p * (D : ℝ) ^ 2 ≤ Real.exp 1 * p * Γ :=
      mul_le_mul_of_nonneg_left hD2_lt.le (by positivity)
    linarith
  have hepD2H : Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · have hpos : 0 < Real.exp 1 * p * (D : ℝ) ^ 2 := by positivity
      calc Real.exp 1 * p * (D : ℝ) ^ 2 * H
          < Real.exp 1 * p * (D : ℝ) ^ 2 * (9 / 8) := mul_lt_mul_of_pos_left hH_lt hpos
        _ ≤ (1 / 4) * (9 / 8) := by nlinarith
        _ = 9 / 32 := by norm_num
  exact ⟨hpΓ_lt, hp_lt, hH_lt, hepD2H, lemma17_branch_lt hp0 hH_pos.le hpΓ_lt hp_lt hH_lt⟩

omit [∀ v, DecidableEq (Q v)] [Finite C] in
private lemma treeWeight_recProd_bounds (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    (0 ≤ ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹) ∧
    (∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ H ^ T.card) := by
  intro H
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp only [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hinv_ge1 : 1 ≤ (1 - 1.2 * p)⁻¹ := by
    rw [one_le_inv₀ h1m12p]; linarith [hLLL.p_nonneg]
  have hfac : ∀ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      0 ≤ (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ∧
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ (1 - 1.2 * p)⁻¹ := by
    intro i
    set 𝒟ᵢ := nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)
    set dᵢ := (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2
    have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒞 :=
      (nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)
    have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i
    have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ_sub) hdᵢ_mem
    have hr_le : Φ.marginalViolProb 𝒟ᵢ dᵢ ≤ 1.2 * p :=
      hmb.2.trans (by nlinarith [hLLL.violProb_le dᵢ (h𝒟ᵢ_sub hdᵢ_mem)])
    exact ⟨inv_nonneg.mpr (by linarith), inv_anti₀ h1m12p (by linarith)⟩
  refine ⟨Finset.prod_nonneg fun i _ => (hfac i).1, ?_⟩
  calc ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, _
      ≤ ∏ _i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, (1 - 1.2 * p)⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => (hfac i).1) (fun i _ => (hfac i).2)
    _ = ((1 - 1.2 * p)⁻¹) ^ (nbrTwoList Φ 𝒞 c₀ T).length := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((1 - 1.2 * p)⁻¹) ^ ((D + 1) ^ 2 * T.card) :=
        pow_le_pow_right₀ hinv_ge1 (nbrTwoList_length_le Φ hLLL.depDeg_le hT)
    _ = H ^ T.card := by rw [pow_mul, hH_eq, inv_pow]

omit [Finite C] in
private lemma uniformProb_treeEvent_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    uniformProb (treeEvent Φ 𝒞 c₀ T) ≤ Φ.violProb c₀ * p ^ (T.card - 1) := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, hT_tree⟩
  have h1 : uniformProb (treeEvent Φ 𝒞 c₀ T) ≤ uniformProb (Φ.allViolSet T) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by positivity)
  rw [uniformProb_allViolSet_of_indep Φ hT_sub hT_tree.indep,
    ← Finset.mul_prod_erase T _ hc₀T] at h1
  have hrest : ∏ c ∈ T.erase c₀, Φ.violProb c ≤ p ^ (T.card - 1) := by
    calc ∏ c ∈ T.erase c₀, Φ.violProb c
        ≤ ∏ _c ∈ T.erase c₀, p :=
          Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
            (fun c hc => hLLL.violProb_le c (hT_sub (Finset.mem_of_mem_erase hc)))
      _ = p ^ (T.erase c₀).card := by simp only [Finset.prod_const]
      _ = p ^ (T.card - 1) := by rw [Finset.card_erase_of_mem hc₀T]
  exact h1.trans (mul_le_mul_of_nonneg_left hrest (uniformProb_nonneg _))

omit [Finite C] in
/-- Single-tree weight bound `w_T ≤ p_{c₀} * p^{|T| - 1} * H^{|T|} ≤ (p H)^{|T|}`
(Section 6.3.1, proof of **Lemma 6.3**, using **Lemma 3.1** and **Lemma 5.1**). -/
theorem treeWeight_le_pow (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    0 ≤ treeWeight Φ 𝒞 c₀ T ∧
    treeWeight Φ 𝒞 c₀ T ≤ Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card ∧
    treeWeight Φ 𝒞 c₀ T ≤ (p * H) ^ T.card := by
  intro H
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_nn : 0 ≤ H := by dsimp only [H]; rw [zpow_neg]; positivity
  obtain ⟨hprod_nn, hprod_le⟩ := treeWeight_recProd_bounds Φ hLLL hD hT
  have hE_le := uniformProb_treeEvent_le Φ hLLL hT
  have hw0 : 0 ≤ treeWeight Φ 𝒞 c₀ T := mul_nonneg (uniformProb_nonneg _) hprod_nn
  have hw1 : treeWeight Φ 𝒞 c₀ T ≤ Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card :=
    mul_le_mul hE_le hprod_le hprod_nn
      (mul_nonneg (uniformProb_nonneg _) (pow_nonneg hLLL.p_nonneg _))
  have hw2 : Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card ≤ (p * H) ^ T.card := by
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hc₀T⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hT1
    rw [hm, Nat.add_sub_cancel, mul_pow, pow_succ' p m]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hLLL.violProb_le c₀ (hT_sub hc₀T))
        (pow_nonneg hLLL.p_nonneg m))
      (pow_nonneg hH_nn _)
  exact ⟨hw0, hw1, hw1.trans hw2⟩

/-- Geometric tail helper: for `0 ≤ r < 1`, `∑ t ∈ Icc a b, r ^ t ≤ r ^ a / (1 - r)`. -/
lemma sum_pow_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ t ∈ Finset.Icc a b, r ^ t ≤ r ^ a / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (1 - r) * ∑ t ∈ Finset.Icc a b, r ^ t ≤ r ^ a := by
    by_cases hab : a ≤ b
    · have hshift : ∑ t ∈ Finset.Icc a b, r ^ t =
          r ^ a * ∑ j ∈ Finset.range (b - a + 1), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun t => t - a) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
        · intro t₁ h₁ t₂ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp only at heq; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨a + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp only; omega
        · intro t ht; rw [Finset.mem_Icc] at ht
          rw [← pow_add, Nat.add_sub_of_le ht.1]
      rw [hshift, ← mul_assoc, mul_comm (1 - r), mul_assoc]
      have hgeom : (1 - r) * ∑ j ∈ Finset.range (b - a + 1), r ^ j = 1 - r ^ (b - a + 1) := by
        have := geom_sum_mul r (b - a + 1)
        linarith
      rw [hgeom]
      nlinarith [pow_nonneg hr0 a, pow_nonneg hr0 (b - a + 1)]
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty, mul_zero]; exact pow_nonneg hr0 a
  rwa [le_div_iff₀ h1r, mul_comm]

/-- Closed-form quadratic half-series bound (shared across Section 6.3.1 second-moment proofs):
`∑_{t=1}^N t^2 * (1/2)^{t - 1} ≤ 12` for every `N : ℕ`. -/
lemma sum_sq_mul_half_pow_Icc_le (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) ≤ 12 := by
  suffices hclosed : ∀ n : ℕ,
      ∑ t ∈ Finset.Icc 1 n, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) =
        12 - (2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * (1 / 2 : ℝ) ^ n by
    rw [hclosed N]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  intro n
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hIcc, Finset.sum_insert hnotMem, ih, Nat.add_sub_cancel]
    push_cast; rw [pow_succ]; ring

/-! ### 2. Parity-Wise, Total, Derivative, and Moment Tree-Weight Bounds -/

/-- Parity-wise and total tree-weight bounds under **Condition 1.1** (`4 e p (D + 1)^2 ≤ 1`,
Section 6.3.1, proof of **Lemma 6.3**): `∑_{even T} w_T ≤ 1.2 p`, `∑_{odd T} w_T ≤ 1.2 p`,
and `∑_T w_T ≤ 2.4 p < 1`. -/
structure SumTreeWeightBounds (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (p : ℝ) : Prop where
  /-- Sum of weights of even-sized $2$-trees is at most `1.2 * p`. -/
  even_le :
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒞 c₀ T ≤ 1.2 * p
  /-- Sum of weights of odd-sized $2$-trees is at most `1.2 * p`. -/
  odd_le :
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒞 c₀ T ≤ 1.2 * p
  /-- Total tree weight is at most `2.4 * p`. -/
  total_le :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, treeWeight Φ 𝒞 c₀ T ≤ 2.4 * p
  /-- Total tree weight is strictly less than `1`. -/
  total_lt_one :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, treeWeight Φ 𝒞 c₀ T < 1

private lemma sum_treeWeight_card_slice_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} (c₀ : C)
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T ≤
      p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (upsilon t * (p * (D : ℝ) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ (t - 1)) := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  have hp0 := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  calc ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T
      ≤ ∑ _T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), (p * H) ^ t :=
        Finset.sum_le_sum fun T hT => by
          have hT' := Finset.mem_filter.mp hT
          rw [← hT'.2]; exact (treeWeight_le_pow Φ hLLL hD hT'.1).2.2
    _ = (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) * (p * H) ^ t := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (upsilon t * ((D : ℝ) ^ 2) ^ (t - 1)) * (p * H) ^ t :=
        mul_le_mul_of_nonneg_right (card_twoTrees_size_le_upsilon Φ hLLL.depDeg_le c₀ ht)
          (pow_nonneg (mul_nonneg hp0 hH_pos.le) _)
    _ = p * H * (upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1)) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
        simp only [Nat.add_sub_cancel]; ring

private lemma sum_treeWeight_card_slice_exp_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} (c₀ : C)
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T ≤
      p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (9 / 32 : ℝ) ^ (t - 1) := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  have hp0 := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rw [← hH_def] at hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have h1 := sum_treeWeight_card_slice_le Φ c₀ hLLL hD ht
  rw [← hH_def] at h1
  have h2 : upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1) ≤ (9 / 32 : ℝ) ^ (t - 1) := by
    calc upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1)
        ≤ Real.exp 1 ^ (t - 1) * (p * (D : ℝ) ^ 2 * H) ^ (t - 1) :=
          mul_le_mul_of_nonneg_right (upsilon_le_exp_pow ht) (pow_nonneg (by positivity) _)
      _ = (Real.exp 1 * p * (D : ℝ) ^ 2 * H) ^ (t - 1) := by rw [← mul_pow]; congr 1; ring
      _ ≤ (9 / 32 : ℝ) ^ (t - 1) := pow_le_pow_left₀ (by positivity) hepD2H.le _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 hH_pos.le))

private lemma sum_treeWeight_tail_Icc_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} (c₀ : C)
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) {a : ℕ} (ha : 1 ≤ a) :
    ∑ t ∈ Finset.Icc a (max a 𝒞.card),
        ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T ≤
      p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * ((9 / 32 : ℝ) ^ (a - 1) / (1 - 9 / 32)) := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  have hp0 := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  calc ∑ t ∈ Finset.Icc a (max a 𝒞.card),
          ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T
      ≤ ∑ t ∈ Finset.Icc a (max a 𝒞.card), p * H * (9 / 32 : ℝ) ^ (t - 1) :=
        Finset.sum_le_sum fun t ht =>
          sum_treeWeight_card_slice_exp_le Φ c₀ hLLL hD (ha.trans (Finset.mem_Icc.mp ht).1)
    _ = p * H * ∑ t ∈ Finset.Icc a (max a 𝒞.card), (9 / 32 : ℝ) ^ (t - 1) := by
        rw [Finset.mul_sum]
    _ = p * H * ∑ s ∈ Finset.Icc (a - 1) (max a 𝒞.card - 1), (9 / 32 : ℝ) ^ s := by
        congr 1
        refine Finset.sum_nbij (· - 1)
          (fun t ht => by rw [Finset.mem_Icc] at ht ⊢; omega)
          (fun t₁ h₁ t₂ h₂ heq => by
            simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp only at heq; omega)
          (fun s hs => by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hs
            exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩)
          (fun _ _ => rfl)
    _ ≤ p * H * ((9 / 32 : ℝ) ^ (a - 1) / (1 - 9 / 32)) :=
        mul_le_mul_of_nonneg_left (sum_pow_Icc_le (by norm_num) (by norm_num) _ _)
          (mul_nonneg hp0 hH_pos.le)

omit [Finite C] in
private lemma sum_treeWeight_filter_card_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (P : Finset C → Prop) [DecidablePred P] (t : ℕ) :
    ∑ T ∈ ((Φ.twoTrees 𝒞 c₀).filter P).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T ≤
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun T hT => by simp only [Finset.mem_filter] at hT ⊢; exact ⟨hT.1.1, hT.2⟩)
    (fun T hT _ => (treeWeight_le_pow Φ hLLL hD (Finset.mem_filter.mp hT).1).1)

private lemma sum_treeWeight_even_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒞 c₀ T ≤ 1.2 * p := by
  have hp0 := hLLL.p_nonneg
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨_, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rw [← hH_def] at hH_lt hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hz_le : p * (D : ℝ) ^ 2 * H ≤ 104 / 1000 := by
    have h1 : Real.exp 1 * (p * (D : ℝ) ^ 2 * H) < 9 / 32 := by
      linarith [show Real.exp 1 * (p * (D : ℝ) ^ 2 * H) =
        Real.exp 1 * p * (D : ℝ) ^ 2 * H by ring]
    nlinarith [show 0 ≤ p * (D : ℝ) ^ 2 * H by positivity]
  have hfiber : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒞 c₀ T ≤
      (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = 2), treeWeight Φ 𝒞 c₀ T) +
      ∑ t ∈ Finset.Icc 4 (max 4 𝒞.card),
        ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := insert 2 (Finset.Icc 4 (max 4 𝒞.card)))]
    · have h2not : (2 : ℕ) ∉ Finset.Icc 4 (max 4 𝒞.card) := by
        simp only [Finset.mem_Icc, not_and]; omega
      rw [Finset.sum_insert h2not]
      exact add_le_add (sum_treeWeight_filter_card_le Φ hLLL hD _ 2)
        (Finset.sum_le_sum fun t _ => sum_treeWeight_filter_card_le Φ hLLL hD _ t)
    · intro T hT
      have ⟨hTmem, hev⟩ := Finset.mem_filter.mp hT
      rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hTmem with ⟨hT_sub, hc₀T, _⟩
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hc₀T⟩
      have hleC : T.card ≤ 𝒞.card := Finset.card_le_card hT_sub
      rcases hev with ⟨m, hm⟩
      by_cases hm1 : m = 1
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hleC.trans (le_max_right _ _)⟩))
  have ht2 : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = 2), treeWeight Φ 𝒞 c₀ T ≤
      p * H * (104 / 1000) := by
    have h1 := sum_treeWeight_card_slice_le Φ c₀ hLLL hD (t := 2) (by norm_num)
    have hu2 : upsilon 2 = 1 := by unfold upsilon; norm_num
    rw [← hH_def, hu2, one_mul, pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hz_le (mul_nonneg hp0 hH_pos.le))
  have ht4 := sum_treeWeight_tail_Icc_le Φ c₀ hLLL hD (a := 4) (by norm_num)
  rw [← hH_def] at ht4
  have hpH : p * H ≤ p * (9 / 8) := mul_le_mul_of_nonneg_left hH_lt.le hp0
  nlinarith

private lemma sum_treeWeight_odd_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒞 c₀ T ≤ 1.2 * p := by
  have hp0 := hLLL.p_nonneg
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨_, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rw [← hH_def] at hH_lt hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hz_le : p * (D : ℝ) ^ 2 * H ≤ 104 / 1000 := by
    have h1 : Real.exp 1 * (p * (D : ℝ) ^ 2 * H) < 9 / 32 := by
      linarith [show Real.exp 1 * (p * (D : ℝ) ^ 2 * H) =
        Real.exp 1 * p * (D : ℝ) ^ 2 * H by ring]
    nlinarith [show 0 ≤ p * (D : ℝ) ^ 2 * H by positivity]
  have hfiber : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒞 c₀ T ≤
      (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = 1), treeWeight Φ 𝒞 c₀ T) +
      (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = 3), treeWeight Φ 𝒞 c₀ T) +
      ∑ t ∈ Finset.Icc 5 (max 5 𝒞.card),
        ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t), treeWeight Φ 𝒞 c₀ T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := insert 1 (insert 3 (Finset.Icc 5 (max 5 𝒞.card))))]
    · have h1not : (1 : ℕ) ∉ insert 3 (Finset.Icc 5 (max 5 𝒞.card)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h3not : (3 : ℕ) ∉ Finset.Icc 5 (max 5 𝒞.card) := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_insert h1not, Finset.sum_insert h3not, ← add_assoc]
      exact add_le_add
        (add_le_add (sum_treeWeight_filter_card_le Φ hLLL hD _ 1)
          (sum_treeWeight_filter_card_le Φ hLLL hD _ 3))
        (Finset.sum_le_sum fun t _ => sum_treeWeight_filter_card_le Φ hLLL hD _ t)
    · intro T hT
      have ⟨hTmem, hodd⟩ := Finset.mem_filter.mp hT
      rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hTmem with ⟨hT_sub, _, _⟩
      have hleC : T.card ≤ 𝒞.card := Finset.card_le_card hT_sub
      rcases hodd with ⟨m, hm⟩
      by_cases hm0 : m = 0
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · by_cases hm1 : m = 1
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by omega))))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hleC.trans (le_max_right _ _)⟩))))
  have ht1 : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = 1), treeWeight Φ 𝒞 c₀ T ≤
      p * H := by
    have h1 := sum_treeWeight_card_slice_le Φ c₀ hLLL hD (t := 1) le_rfl
    have hu1 : upsilon 1 = 1 := by unfold upsilon; norm_num
    rw [← hH_def, hu1] at h1
    simpa only [Nat.sub_self, pow_zero, mul_one] using h1
  have ht3 : ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = 3), treeWeight Φ 𝒞 c₀ T ≤
      p * H * ((3 / 2 : ℝ) * (104 / 1000) ^ 2) := by
    have h1 := sum_treeWeight_card_slice_le Φ c₀ hLLL hD (t := 3) (by norm_num)
    have hu3 : upsilon 3 = 3 / 2 := by unfold upsilon; norm_num
    rw [← hH_def, hu3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 hH_pos.le))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz_le 2) (by norm_num)
  have ht5 := sum_treeWeight_tail_Icc_le Φ c₀ hLLL hD (a := 5) (by norm_num)
  rw [← hH_def] at ht5
  have hpH : p * H ≤ p * (9 / 8) := mul_le_mul_of_nonneg_left hH_lt.le hp0
  nlinarith

/-- **Parity-wise and total tree-weight bounds** (Section 6.3.1, proof of **Lemma 6.3**, using
**Lemma 5.5** under **Condition 1.1**):
`∑_{even T} w_T ≤ 1.2 p`, `∑_{odd T} w_T ≤ 1.2 p`, and `∑_T w_T ≤ 2.4 p < 1`. -/
theorem sum_treeWeight_bounds (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    SumTreeWeightBounds Φ 𝒞 c₀ p := by
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have heven := sum_treeWeight_even_le Φ hLLL hD (c₀ := c₀)
  have hodd := sum_treeWeight_odd_le Φ hLLL hD (c₀ := c₀)
  have htot : ∑ T ∈ Φ.twoTrees 𝒞 c₀, treeWeight Φ 𝒞 c₀ T =
      (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card), treeWeight Φ 𝒞 c₀ T) +
      (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card), treeWeight Φ 𝒞 c₀ T) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Φ.twoTrees 𝒞 c₀) (fun T => Even T.card)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter, Nat.not_even_iff_odd]
  exact ⟨heven, hodd, by linarith, by linarith⟩

omit [Fintype V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C] in
private lemma sum_twoTrees_card_fiber (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (g : ℕ → ℝ) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, g T.card =
      ∑ t ∈ Finset.Icc 1 𝒞.card,
        (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) * g t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒞.card)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul]
  · intro T hT
    rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨c₀, hc₀T⟩, Finset.card_le_card hT_sub⟩

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [LinearOrder C] in
/-- Derivative tree-series bound from Section 6.3.1 (proof of **Lemma 6.3**, using
**Lemma 5.5** under **Condition 1.1**):
`∑_{T ∈ 𝔗} |T| (p H)^{|T|} ≤ (7 / 5) * p * H`. -/
theorem sum_card_mul_pow_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card ≤ (7 / 5) * p * H := by
  intro H
  have hH_def : H = (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) := rfl
  have hp0 := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rw [← hH_def] at hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp only [H]; rw [zpow_neg]; positivity
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  rw [sum_twoTrees_card_fiber Φ 𝒞 c₀ (fun t => (t : ℝ) * (p * H) ^ t)]
  have hstep : ∑ t ∈ Finset.Icc 1 𝒞.card,
        (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) *
          ((t : ℝ) * (p * H) ^ t) ≤
      p * H * ∑ t ∈ Finset.Icc 1 𝒞.card,
        (t : ℝ) * upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have h1 := mul_le_mul_of_nonneg_right (card_twoTrees_size_le_upsilon Φ hLLL.depDeg_le c₀ ht1)
      (mul_nonneg (Nat.cast_nonneg t) (pow_nonneg (mul_nonneg hp0 hH_pos.le) t))
    refine h1.trans_eq ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    simp only [Nat.add_sub_cancel]; ring
  have hz_le : p * (D : ℝ) ^ 2 * H ≤ (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) := by
    have h1 : Real.exp 1 * (p * (D : ℝ) ^ 2 * H) < 9 / 32 := by
      linarith [show Real.exp 1 * (p * (D : ℝ) ^ 2 * H) =
        Real.exp 1 * p * (D : ℝ) ^ 2 * H by ring]
    have h2 : p * (D : ℝ) ^ 2 * H < 104 / 1000 := by
      nlinarith [show 0 ≤ p * (D : ℝ) ^ 2 * H by positivity]
    have hexp_ge : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    nlinarith
  have hderiv := sum_mul_upsilon_pow_le_of_le_mul_exp_neg (y := 1 / 8) (by norm_num) (by norm_num)
    (by positivity) hz_le 𝒞.card
  have h75 : Real.exp (1 / 8 : ℝ) / (1 - 1 / 8 : ℝ) ≤ 7 / 5 := by
    have hb := Real.exp_bound (x := (1 / 8 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    have h2 := (abs_sub_le_iff.mp hb).1
    norm_num at h2 ⊢; linarith
  calc _ ≤ p * H * ∑ t ∈ Finset.Icc 1 𝒞.card,
            (t : ℝ) * upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1) := hstep
    _ ≤ p * H * (7 / 5) :=
        mul_le_mul_of_nonneg_left (hderiv.trans h75) (mul_nonneg hp0 hH_pos.le)
    _ = (7 / 5) * p * H := by ring

/-- Weighted first and second tree-size moment bounds under **Condition 1.1** (Section 6.3.1,
proof of **Lemma 6.3**): `∑_T |T| w_T ≤ 2 p / (1 - 2 p D^2)` and `∑_T |T|^2 w_T ≤ 24 p`. -/
structure SumTreeWeightMoments (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (p : ℝ) (D : ℕ) :
    Prop where
  /-- Weighted first moment: `∑_T |T| w_T ≤ 2 p / (1 - 2 p D^2)`. -/
  first_le :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * treeWeight Φ 𝒞 c₀ T ≤
      2 * p / (1 - 2 * p * (D : ℝ) ^ 2)
  /-- Weighted second moment: `∑_T |T|^2 w_T ≤ 24 p`. -/
  second_le :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((T.card : ℝ) ^ 2) * treeWeight Φ 𝒞 c₀ T ≤ 24 * p

private lemma sum_treeWeight_first_moment_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * treeWeight Φ 𝒞 c₀ T ≤
      2 * p / (1 - 2 * p * (D : ℝ) ^ 2) := by
  have hp0 := hLLL.p_nonneg
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨hpΓ, _, hH_lt, _, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rw [← hH_def] at hH_lt
  have h1 : ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * treeWeight Φ 𝒞 c₀ T ≤
      ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card :=
    Finset.sum_le_sum fun T hT =>
      mul_le_mul_of_nonneg_left (treeWeight_le_pow Φ hLLL hD hT).2.2 (Nat.cast_nonneg _)
  have h2 : ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * treeWeight Φ 𝒞 c₀ T ≤ (7 / 5) * p * H :=
    h1.trans (sum_card_mul_pow_le Φ hLLL hD)
  have hden : 0 < 1 - 2 * p * (D : ℝ) ^ 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hD2 hp0]
  have hden1 : 1 - 2 * p * (D : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (D : ℝ)]
  have h3 : (7 / 5) * p * H ≤ 2 * p := by nlinarith
  have h4 : 2 * p ≤ 2 * p / (1 - 2 * p * (D : ℝ) ^ 2) := by
    rw [le_div_iff₀ hden]; nlinarith
  linarith

private lemma sum_treeWeight_second_moment_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((T.card : ℝ) ^ 2) * treeWeight Φ 𝒞 c₀ T ≤ 24 * p := by
  have hp0 := hLLL.p_nonneg
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨_, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  rw [← hH_def] at hH_lt hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hfiber : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((T.card : ℝ) ^ 2) * treeWeight Φ 𝒞 c₀ T ≤
      p * H * ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (9 / 32 : ℝ) ^ (t - 1) := by
    calc ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((T.card : ℝ) ^ 2) * treeWeight Φ 𝒞 c₀ T
        ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((T.card : ℝ) ^ 2) * (p * H) ^ T.card :=
          Finset.sum_le_sum fun T hT =>
            mul_le_mul_of_nonneg_left (treeWeight_le_pow Φ hLLL hD hT).2.2 (sq_nonneg _)
      _ = ∑ t ∈ Finset.Icc 1 𝒞.card,
            (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) *
              ((t : ℝ) ^ 2 * (p * H) ^ t) :=
          sum_twoTrees_card_fiber Φ 𝒞 c₀ (fun t => (t : ℝ) ^ 2 * (p * H) ^ t)
      _ ≤ p * H *
            ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (9 / 32 : ℝ) ^ (t - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have h1 := mul_le_mul_of_nonneg_right
            (card_twoTrees_size_le_exp Φ hLLL.depDeg_le c₀ ht1)
            (mul_nonneg (sq_nonneg (t : ℝ)) (pow_nonneg (mul_nonneg hp0 hH_pos.le) t))
          refine h1.trans ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
          simp only [Nat.add_sub_cancel]
          have heq :
              (Real.exp 1 * (D : ℝ) ^ 2) ^ m *
                (((m + 1 : ℕ) : ℝ) ^ 2 * (p * H) ^ (m + 1)) =
              p * H * (((m + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * p * (D : ℝ) ^ 2 * H) ^ m) := by
            rw [pow_succ', mul_pow]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hepD2H.le m) (sq_nonneg _))
            (mul_nonneg hp0 hH_pos.le)
  have hmono :
      ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (9 / 32 : ℝ) ^ (t - 1) ≤ 12 :=
    (Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (sq_nonneg _)).trans (sum_sq_mul_half_pow_Icc_le 𝒞.card)
  calc _ ≤ p * H * 12 :=
        hfiber.trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg hp0 hH_pos.le))
    _ ≤ 24 * p := by nlinarith

/-- Weighted first and second moment bounds for `w_T` (Section 6.3.1, proof of **Lemma 6.3**,
under **Condition 1.1**):
`∑_T |T| w_T ≤ 2 p / (1 - 2 p D^2)` and `∑_T |T|^2 w_T ≤ 24 p`. -/
theorem sum_treeWeight_moments (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    SumTreeWeightMoments Φ 𝒞 c₀ p D :=
  ⟨sum_treeWeight_first_moment_le Φ hLLL hD, sum_treeWeight_second_moment_le Φ hLLL hD⟩

end TreeWeightBounds

/-! ### 3. Local Redraw Experiment (Section 6.3.1) -/

section LocalExperiment

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Conditional stopping distribution of the Section 6.3.1 local redraw experiment for constraint
`c`: assignments violating `c` receive relative weight `2` and satisfying assignments receive
relative weight `1`, yielding total violation probability `2 p_c / (1 + p_c)`. -/
@[expose] noncomputable def localExpFinalDraw (Φ : CSPFormula V Q C) (c : C) :
    PMF (Assignment V Q) :=
  PMF.ofFintype (fun σ : Assignment V Q =>
    ENNReal.ofReal ((if Φ.violates c σ then (2 : ℝ) else 1) /
      ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ)))) (by
    have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Assignment V Q)
    have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)]
    have hsum : ∑ σ : Assignment V Q,
        (if Φ.violates c σ then (2 : ℝ) else 1) /
          ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ)) = 1 := by
      rw [← Finset.sum_div]
      have hnum : ∑ σ : Assignment V Q, (if Φ.violates c σ then (2 : ℝ) else 1) =
          (Fintype.card (Assignment V Q) : ℝ) + ((Φ.violSet c).card : ℝ) := by
        have hsplit : ∀ σ : Assignment V Q,
            (if Φ.violates c σ then (2 : ℝ) else 1) =
            1 + (if Φ.violates c σ then (1 : ℝ) else 0) := fun σ => by
          split_ifs <;> norm_num
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Finset.sum_boole]
        rfl
      rw [hnum]
      unfold CSPFormula.violProb uniformProb
      field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
        (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]
    rw [hsum, ENNReal.ofReal_one])

/-- Local redraw experiment (Section 6.3.1, local configurations of **Algorithm 5**, `Propose`):
draw `τ ~ ℙ` repeatedly while `τ` satisfies `c` and a fresh unbiased bit is `1`. Stops at
geometric step `j` (rate `(1 - p_c) / 2`), charging `j + 1` oracle evaluations and `j + 1`
steps. -/
@[expose] noncomputable def localExpPMF (Φ : CSPFormula V Q C) (c : C) :
    CostedPMF (Assignment V Q) :=
  let r : ℝ := (1 - Φ.violProb c) / 2
  have hr0 : 0 ≤ r := by
    have hp1 : Φ.violProb c ≤ 1 := by
      unfold CSPFormula.violProb uniformProb
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
    dsimp only [r]; linarith
  have hr1 : r < 1 := by
    have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    dsimp only [r]; linarith
  (geomPMF r hr0 hr1).bind fun j =>
    (localExpFinalDraw Φ c).map fun σ => ⟨σ, j + 1, j + 1⟩

/-- Exact output probabilities and expected query/step cost specification for `localExpPMF Φ c`
(Section 6.3.1 local redraw experiment). -/
structure LocalExpPMFSpec (Φ : CSPFormula V Q C) (c : C) : Prop where
  /-- Exact violation probability `2 p_c / (1 + p_c)`. -/
  violProb :
    pmfProb (localExpPMF Φ c) (fun s => Φ.violates c s.val = true) =
      2 * Φ.violProb c / (1 + Φ.violProb c)
  /-- Exact satisfaction probability `(1 - p_c) / (1 + p_c)`. -/
  satProb :
    pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.val = true) =
      (1 - Φ.violProb c) / (1 + Φ.violProb c)
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (localExpPMF Φ c)
  /-- Exact expected oracle queries `2 / (1 + p_c)`. -/
  expQueries : pmfExpQueries (localExpPMF Φ c) = 2 / (1 + Φ.violProb c)
  /-- Exact expected time steps `2 / (1 + p_c)`. -/
  expSteps : pmfExpSteps (localExpPMF Φ c) = 2 / (1 + Φ.violProb c)

private lemma localExpFinalDraw_violProb (Φ : CSPFormula V Q C) (c : C) :
    pmfProb (localExpFinalDraw Φ c) (fun σ => Φ.violates c σ = true) =
      2 * Φ.violProb c / (1 + Φ.violProb c) := by
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  rw [pmfProb_eq_pmfExp, pmfExp_def, tsum_fintype]
  have hterm : ∀ σ : Assignment V Q,
      (localExpFinalDraw Φ c σ).toReal * (if Φ.violates c σ = true then (1 : ℝ) else 0) =
      if Φ.violates c σ = true then
        2 / ((1 + Φ.violProb c) * (Fintype.card (Assignment V Q) : ℝ))
      else 0 := fun σ => by
    dsimp only [localExpFinalDraw, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold CSPFormula.violProb uniformProb CSPFormula.violSet
  have hden : 1 + ((Finset.univ.filter (fun σ => Φ.violates c σ = true)).card : ℝ) /
      (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by positivity
  field_simp [ne_of_gt hQpos, hden]

private lemma geomPMF_hasSum_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℕ => (geomPMF r hr0 hr1 j).toReal * ((j + 1 : ℕ) : ℝ)) (1 / (1 - r)) := by
  have hadd := (geomPMF_hasSum_coe hr0 hr1).add (geomPMF_hasSum_one hr0 hr1)
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  convert hadd using 1
  · ext j
    rw [geomPMF_toReal]
    push_cast; ring
  · field_simp [h1r]; ring

private lemma localExpPMF_violProb (Φ : CSPFormula V Q C) (c : C) :
    pmfProb (localExpPMF Φ c) (fun s => Φ.violates c s.val = true) =
      2 * Φ.violProb c / (1 + Φ.violProb c) := by
  unfold localExpPMF
  rw [pmfProb_bind]
  have hstep : ∀ j : ℕ,
      pmfProb ((localExpFinalDraw Φ c).map fun σ => CostedOutcome.mk σ (j + 1) (j + 1))
        (fun s => Φ.violates c s.val = true) =
        2 * Φ.violProb c / (1 + Φ.violProb c) := fun j => by
    rw [pmfProb_map]
    exact localExpFinalDraw_violProb Φ c
  rw [pmfExp_congr _ hstep, pmfExp_const]

private lemma localExpPMF_satProb (Φ : CSPFormula V Q C) (c : C) :
    pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.val = true) =
      (1 - Φ.violProb c) / (1 + Φ.violProb c) := by
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hcomp := pmfProb_compl (localExpPMF Φ c) (fun s => Φ.violates c s.val = true)
  have heq : pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.val = true) =
      pmfProb (localExpPMF Φ c) (fun s => ¬(Φ.violates c s.val = true)) := by
    refine pmfProb_congr (localExpPMF Φ c) fun s => ?_
    cases h : Φ.satisfies c s.val <;> simp [CSPFormula.violates, h]
  rw [heq]
  rw [localExpPMF_violProb Φ c] at hcomp
  have h1p : 1 + Φ.violProb c ≠ 0 := by linarith
  field_simp [h1p] at hcomp ⊢; linarith

private lemma localExpPMF_queries_and_steps (Φ : CSPFormula V Q C) (c : C) :
    HasFiniteCost (localExpPMF Φ c) ∧
    pmfExpQueries (localExpPMF Φ c) = 2 / (1 + Φ.violProb c) ∧
    pmfExpSteps (localExpPMF Φ c) = 2 / (1 + Φ.violProb c) := by
  have hp0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
  have hp1 : Φ.violProb c ≤ 1 := by
    unfold CSPFormula.violProb uniformProb
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
  set r : ℝ := (1 - Φ.violProb c) / 2 with hr_def
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hgeom := geomPMF_hasSum_succ hr0 hr1
  let stepPMF : ℕ → CostedPMF (Assignment V Q) :=
    fun j => (localExpFinalDraw Φ c).map fun σ => ⟨σ, j + 1, j + 1⟩
  have hdef : localExpPMF Φ c = (geomPMF r hr0 hr1).bind stepPMF := rfl
  have hin_q : ∀ j : ℕ,
      Summable (fun s => (stepPMF j s).toReal * (s.queries : ℝ)) ∧
      pmfExp (stepPMF j) (fun s => (s.queries : ℝ)) = ((j + 1 : ℕ) : ℝ) := fun j => by
    have hm := pmfExp_map_nonneg (localExpFinalDraw Φ c)
      (fun σ => CostedOutcome.mk σ (j + 1) (j + 1))
      (f := fun s : CostedOutcome (Assignment V Q) => (s.queries : ℝ))
      (fun _ => Nat.cast_nonneg _) Summable.of_finite
    refine ⟨hm.1, ?_⟩
    dsimp only [stepPMF]
    rw [hm.2]
    exact pmfExp_const (localExpFinalDraw Φ c) ((j + 1 : ℕ) : ℝ)
  have hin_t : ∀ j : ℕ,
      Summable (fun s => (stepPMF j s).toReal * (s.steps : ℝ)) ∧
      pmfExp (stepPMF j) (fun s => (s.steps : ℝ)) = ((j + 1 : ℕ) : ℝ) := fun j => by
    have hm := pmfExp_map_nonneg (localExpFinalDraw Φ c)
      (fun σ => CostedOutcome.mk σ (j + 1) (j + 1))
      (f := fun s : CostedOutcome (Assignment V Q) => (s.steps : ℝ))
      (fun _ => Nat.cast_nonneg _) Summable.of_finite
    refine ⟨hm.1, ?_⟩
    dsimp only [stepPMF]
    rw [hm.2]
    exact pmfExp_const (localExpFinalDraw Φ c) ((j + 1 : ℕ) : ℝ)
  have hq := pmfExp_bind_nonneg (geomPMF r hr0 hr1) stepPMF
    (h := fun s => (s.queries : ℝ)) (fun _ => Nat.cast_nonneg _) (fun j => (hin_q j).1)
    (by simp_rw [(hin_q _).2]; exact hgeom.summable)
  have ht := pmfExp_bind_nonneg (geomPMF r hr0 hr1) stepPMF
    (h := fun s => (s.steps : ℝ)) (fun _ => Nat.cast_nonneg _) (fun j => (hin_t j).1)
    (by simp_rw [(hin_t _).2]; exact hgeom.summable)
  have h1mr : 1 - r = (1 + Φ.violProb c) / 2 := by linarith
  have h1p : 1 + Φ.violProb c ≠ 0 := by linarith
  refine ⟨⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [pmfExpQueries_def, hdef, hq.2, pmfExp_congr _ (fun j => (hin_q j).2),
      pmfExp_def, hgeom.tsum_eq, h1mr]
    field_simp [h1p]
  · rw [pmfExpSteps_def, hdef, ht.2, pmfExp_congr _ (fun j => (hin_t j).2),
      pmfExp_def, hgeom.tsum_eq, h1mr]
    field_simp [h1p]

/-- Exact violation probability, satisfaction probability, and expected oracle/step cost
of `localExpPMF Φ c` (Section 6.3.1 local redraw experiment). -/
theorem localExpPMF_spec (Φ : CSPFormula V Q C) (c : C) :
    LocalExpPMFSpec Φ c :=
  let ⟨hfc, hq, ht⟩ := localExpPMF_queries_and_steps Φ c
  ⟨localExpPMF_violProb Φ c, localExpPMF_satProb Φ c, hfc, hq, ht⟩

end LocalExperiment

end Papers.arxiv_2608_08616
