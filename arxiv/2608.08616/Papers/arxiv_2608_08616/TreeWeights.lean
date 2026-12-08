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
public import Papers.arxiv_2608_08616.ReciprocalTest

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1 (Foundations): Tree-Weight Bounds, Local Experiments, and Costed Oracles

This module supplies the analytical and algorithmic primitives for Section 6.3 (`Propose`,
Lemma 17) and Section 6.2 (`Update`, Lemma 16) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Tree-weight bounds under `4 e p (D + 1)^2 ≤ 1`**:
   proves $H = (1 - 1.2 p)^{-\Gamma} < 9/8$, $e p D^2 H < 9/32$, $w_T \le (p H)^{|T|}$,
   $\sum_{\text{even } T} w_T \le 1.2 p$, $\sum_{\text{odd } T} w_T \le 1.2 p$,
   $\sum_T w_T \le 2.4 p < 1$, and the weighted first/second tree-size moment bounds.
2. **Local redraw experiment (`localExpPMF`)**: draws $\tau \sim \mathbb{P}$ repeatedly while
   $\tau$ satisfies $c$ and a fresh unbiased bit is $1$, proving violation probability
   $2 p_c / (1 + p_c)$, satisfaction probability $(1 - p_c) / (1 + p_c)$, and expected oracle
   cost $2 / (1 + p_c) \le 2$.
3. **Neighborhood assignment (`assignRoot`, `assignedRejected`, `assignedNbrTwo`)**: partitions
   `R(T)` (at most $D^2$ per $c \in T$) and `nbrTwoList` (at most $\Gamma$ per $c \in T$) among
   vertices $c \in T$.
4. **Short-circuiting conjunction (`shortCircuitPassPMF`) and costed `ReciprocalTest` wrapper
   (`reciprocalTestCosted`)**: bridges Lemma 19 (`reciprocalTest_correctness_and_calls`) into
   the `CostedPMF` framework with exact acceptance probability $1 / (2 B)$ and expected
   oracle calls $\le 3 / B$.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

private lemma mem_twoTrees_iff {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔
      T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma pmfProb_eq_pmfExp {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb μ P = pmfExp μ (fun x => if P x then (1 : ℝ) else 0) := by
  unfold pmfProb pmfExp
  exact tsum_congr fun x => by by_cases hx : P x <;> simp [hx]

/-! ### 1. Analytical Constants and Tree-Weight Sum Bounds -/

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

/-- Numerical constants from Section 6.3 (`main.tex:2603-2605` and `2644-2688`). -/
lemma lemma17_constants {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hLLL : CountingLLLCondition p D) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    p * Γ < 1 / 10.87 ∧ p < 23 / 1000 ∧
      H < 9 / 8 ∧ Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 ∧
      (1 + 2.4 * p) * (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H) <
        97 / 100 := by
  intro Γ H
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by dsimp [Γ]; nlinarith
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hcond : 4 * Real.exp 1 * (p * Γ) ≤ 1 := by
    dsimp [CountingLLLCondition] at hLLL; dsimp [Γ]; linarith
  have hpΓ_lt : p * Γ < 1 / 10.87 := by nlinarith
  have hp_lt : p < 23 / 1000 := by nlinarith
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hlogH : Real.log H ≤ 1137 / 10000 := by
    rw [hH_eq, Real.log_inv, Real.log_pow]
    have hnl := neg_log_one_sub_le_add_sq (u := 1.2 * p) (by linarith) (by linarith)
    have hnl2 : -Real.log (1 - 1.2 * p) ≤ 1.236 * p := by nlinarith
    have hΓeq : (((D + 1) ^ 2 : ℕ) : ℝ) = Γ := by dsimp [Γ]; push_cast; ring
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
  have hD2_lt : (D : ℝ) ^ 2 < Γ := by dsimp [Γ]; nlinarith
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
  have hbranch : (1 + 2.4 * p) *
      (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H) < 97 / 100 := by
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
  exact ⟨hpΓ_lt, hp_lt, hH_lt, hepD2H, hbranch⟩

omit [Finite C] in
/-- Single-tree weight bound `w_T ≤ p_{c₀} * p^{|T| - 1} * H^{|T|} ≤ (p H)^{|T|}`
(`main.tex:2609`). -/
theorem treeWeight_le_pow (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    0 ≤ treeWeight Φ 𝒞 c₀ T ∧
    treeWeight Φ 𝒞 c₀ T ≤ Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card ∧
    treeWeight Φ 𝒞 c₀ T ≤ (p * H) ^ T.card := by
  intro H
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    dsimp [H]
    rw [zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have h1m12p_le1 : 1 - 1.2 * p ≤ 1 := by linarith [hLLL.p_nonneg]
  have hinv_ge1 : 1 ≤ (1 - 1.2 * p)⁻¹ := by rw [one_le_inv₀ h1m12p]; exact h1m12p_le1
  have hfac_bound : ∀ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
      0 ≤ (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ∧
      (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ (1 - 1.2 * p)⁻¹ := by
    intro i
    set 𝒟ᵢ := nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1)
    set dᵢ := (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2
    have h𝒟ᵢ_sub : 𝒟ᵢ ⊆ 𝒞 :=
      (nbrTwoPrefix_subset Φ hT'.2.1 hT'.1 (i.1 + 1)).trans (Finset.erase_subset _ _)
    have hdᵢ_mem : dᵢ ∈ 𝒟ᵢ := nbrTwoList_getElem_mem_prefix Φ 𝒞 c₀ T i
    have hmb := Φ.marginalViolProb_bounds (hLLL.mono h𝒟ᵢ_sub) hdᵢ_mem
    have hr_le : Φ.marginalViolProb 𝒟ᵢ dᵢ ≤ 1.2 * p :=
      hmb.2.trans (by nlinarith [hLLL.violProb_le dᵢ (h𝒟ᵢ_sub hdᵢ_mem)])
    refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
    exact inv_anti₀ h1m12p (by linarith)
  have hprod_le :
      ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length,
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2))⁻¹ ≤ H ^ T.card := by
    calc ∏ i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, _
        ≤ ∏ _i : Fin (nbrTwoList Φ 𝒞 c₀ T).length, (1 - 1.2 * p)⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ => (hfac_bound i).1) (fun i _ => (hfac_bound i).2)
      _ = ((1 - 1.2 * p)⁻¹) ^ (nbrTwoList Φ 𝒞 c₀ T).length := by simp
      _ ≤ ((1 - 1.2 * p)⁻¹) ^ ((D + 1) ^ 2 * T.card) :=
          pow_le_pow_right₀ hinv_ge1 (nbrTwoList_length_le Φ hLLL.depDeg_le hT)
      _ = H ^ T.card := by rw [pow_mul, hH_eq, inv_pow]
  have hE_le : uniformProb (treeEvent Φ 𝒞 c₀ T) ≤ Φ.violProb c₀ * p ^ (T.card - 1) := by
    have hsub : treeEvent Φ 𝒞 c₀ T ⊆ Φ.allViolSet T := Finset.inter_subset_left
    have h1 : uniformProb (treeEvent Φ 𝒞 c₀ T) ≤ uniformProb (Φ.allViolSet T) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
    rw [uniformProb_allViolSet_of_indep Φ hT'.1 hT'.2.2.2.1,
      ← Finset.mul_prod_erase T _ hT'.2.1] at h1
    have hrest : ∏ c ∈ T.erase c₀, Φ.violProb c ≤ p ^ (T.card - 1) := by
      calc ∏ c ∈ T.erase c₀, Φ.violProb c
          ≤ ∏ _c ∈ T.erase c₀, p :=
            Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
              (fun c hc => hLLL.violProb_le c (hT'.1 (Finset.mem_of_mem_erase hc)))
        _ = p ^ (T.erase c₀).card := by simp
        _ = p ^ (T.card - 1) := by rw [Finset.card_erase_of_mem hT'.2.1]
    exact h1.trans (mul_le_mul_of_nonneg_left hrest (uniformProb_nonneg _))
  have hw0 : 0 ≤ treeWeight Φ 𝒞 c₀ T :=
    mul_nonneg (uniformProb_nonneg _) (Finset.prod_nonneg fun i _ => (hfac_bound i).1)
  have hw1 : treeWeight Φ 𝒞 c₀ T ≤ Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card :=
    mul_le_mul hE_le hprod_le (Finset.prod_nonneg fun i _ => (hfac_bound i).1)
      (mul_nonneg (uniformProb_nonneg _) (pow_nonneg hLLL.p_nonneg _))
  have hw2 : Φ.violProb c₀ * p ^ (T.card - 1) * H ^ T.card ≤ (p * H) ^ T.card := by
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hT1
    rw [hm, Nat.add_sub_cancel, mul_pow, pow_succ' p m]
    have hpc0 : Φ.violProb c₀ ≤ p := hLLL.violProb_le c₀ (hT'.1 hT'.2.1)
    have hHnn : 0 ≤ H ^ (m + 1) := by rw [hH_eq]; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpc0 (pow_nonneg hLLL.p_nonneg m)) hHnn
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
          simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at heq; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨a + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp; omega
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

/-- **Parity-wise and total tree-weight bounds (`main.tex:2611-2615`)**:
under `4 e p (D + 1)^2 ≤ 1`,
`∑_{even T} w_T ≤ 1.2 p`, `∑_{odd T} w_T ≤ 1.2 p`, and `∑_T w_T ≤ 2.4 p < 1`. -/
theorem sum_treeWeight_bounds (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Even T.card),
      treeWeight Φ 𝒞 c₀ T ≤ 1.2 * p) ∧
    (∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => Odd T.card),
      treeWeight Φ 𝒞 c₀ T ≤ 1.2 * p) ∧
    (∑ T ∈ Φ.twoTrees 𝒞 c₀, treeWeight Φ 𝒞 c₀ T ≤ 2.4 * p) ∧
    (∑ T ∈ Φ.twoTrees 𝒞 c₀, treeWeight Φ 𝒞 c₀ T < 1) := by
  have hp0 := hLLL.p_nonneg
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  obtain ⟨_, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  change H < 9 / 8 at hH_lt
  change Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 at hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp [H]; rw [zpow_neg]; positivity
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  let 𝔗 := Φ.twoTrees 𝒞 c₀
  let w := treeWeight Φ 𝒞 c₀
  -- Size-`t` slice bound: `∑_{|T|=t} w_T ≤ p H * upsilon t * (p D^2 H)^{t-1}`.
  have hslice : ∀ t : ℕ, 1 ≤ t →
      ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T ≤
      p * H * (upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1)) := by
    intro t ht
    calc ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T
        ≤ ∑ _T ∈ 𝔗.filter (fun T => T.card = t), (p * H) ^ t :=
          Finset.sum_le_sum fun T hT => by
            have hT' := Finset.mem_filter.mp hT
            rw [← hT'.2]; exact (treeWeight_le_pow Φ hLLL hD hT'.1).2.2
      _ = ((𝔗.filter (fun T => T.card = t)).card : ℝ) * (p * H) ^ t := by simp
      _ ≤ (upsilon t * ((D : ℝ) ^ 2) ^ (t - 1)) * (p * H) ^ t :=
          mul_le_mul_of_nonneg_right (card_twoTrees_size_le_upsilon Φ hLLL.depDeg_le c₀ ht)
            (pow_nonneg (mul_nonneg hp0 hH_pos.le) _)
      _ = p * H * (upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1)) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
          simp only [Nat.add_sub_cancel]; ring
  have hslice_exp : ∀ t : ℕ, 1 ≤ t →
      ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T ≤ p * H * (9 / 32 : ℝ) ^ (t - 1) := by
    intro t ht
    have h1 := hslice t ht
    have hu := upsilon_le_exp_pow ht
    have h2 : upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1) ≤ (9 / 32 : ℝ) ^ (t - 1) := by
      calc upsilon t * (p * (D : ℝ) ^ 2 * H) ^ (t - 1)
          ≤ Real.exp 1 ^ (t - 1) * (p * (D : ℝ) ^ 2 * H) ^ (t - 1) :=
            mul_le_mul_of_nonneg_right hu (pow_nonneg (by positivity) _)
        _ = (Real.exp 1 * p * (D : ℝ) ^ 2 * H) ^ (t - 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (9 / 32 : ℝ) ^ (t - 1) := pow_le_pow_left₀ (by positivity) hepD2H.le _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 hH_pos.le))
  have hz_le : p * (D : ℝ) ^ 2 * H ≤ 104 / 1000 := by
    have h1 : Real.exp 1 * (p * (D : ℝ) ^ 2 * H) < 9 / 32 := by
      linarith [show Real.exp 1 * (p * (D : ℝ) ^ 2 * H) =
        Real.exp 1 * p * (D : ℝ) ^ 2 * H by ring]
    nlinarith [show 0 ≤ p * (D : ℝ) ^ 2 * H by positivity]
  have hsub_le : ∀ (P : Finset C → Prop) [DecidablePred P] (t : ℕ),
      ∑ T ∈ (𝔗.filter P).filter (fun T => T.card = t), w T ≤
      ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T :=
    fun P _ t => Finset.sum_le_sum_of_subset_of_nonneg
      (fun T hT => by simp only [Finset.mem_filter] at hT ⊢; exact ⟨hT.1.1, hT.2⟩)
      (fun T hT _ => (treeWeight_le_pow Φ hLLL hD (Finset.mem_filter.mp hT).1).1)
  have heven_le : ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T ≤ 1.2 * p := by
    have hfiber : ∑ T ∈ 𝔗.filter (fun T => Even T.card), w T ≤
        (∑ T ∈ 𝔗.filter (fun T => T.card = 2), w T) +
        ∑ t ∈ Finset.Icc 4 (max 4 𝒞.card),
          ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (t := insert 2 (Finset.Icc 4 (max 4 𝒞.card)))]
      · rw [Finset.sum_insert (by simp)]
        exact add_le_add (hsub_le _ 2) (Finset.sum_le_sum fun t _ => hsub_le _ t)
      · intro T hT
        have ⟨hTmem, hev⟩ := Finset.mem_filter.mp hT
        have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hTmem
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩
        have hleC : T.card ≤ 𝒞.card := Finset.card_le_card hT'.1
        rcases hev with ⟨m, hm⟩
        by_cases hm1 : m = 1
        · exact Finset.mem_insert.mpr (Or.inl (by omega))
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hleC.trans (le_max_right _ _)⟩))
    have ht2 : ∑ T ∈ 𝔗.filter (fun T => T.card = 2), w T ≤ p * H * (104 / 1000) := by
      have h1 := hslice 2 (by norm_num)
      have hu2 : upsilon 2 = 1 := by unfold upsilon; norm_num
      rw [hu2, one_mul, pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hz_le (mul_nonneg hp0 hH_pos.le))
    have ht4 : ∑ t ∈ Finset.Icc 4 (max 4 𝒞.card),
          ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T ≤
        p * H * ((9 / 32 : ℝ) ^ 3 / (1 - 9 / 32)) := by
      calc _ ≤ ∑ t ∈ Finset.Icc 4 (max 4 𝒞.card), p * H * (9 / 32 : ℝ) ^ (t - 1) :=
            Finset.sum_le_sum fun t ht =>
              hslice_exp t (by have := (Finset.mem_Icc.mp ht).1; omega)
        _ = p * H * ∑ t ∈ Finset.Icc 4 (max 4 𝒞.card), (9 / 32 : ℝ) ^ (t - 1) := by
            rw [Finset.mul_sum]
        _ = p * H * ∑ s ∈ Finset.Icc 3 (max 4 𝒞.card - 1), (9 / 32 : ℝ) ^ s := by
            congr 1
            refine Finset.sum_nbij (· - 1)
              (fun t ht => by rw [Finset.mem_Icc] at ht ⊢; omega)
              (fun t₁ h₁ t₂ h₂ heq => by
                simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at heq; omega)
              (fun s hs => by
                simp only [Finset.mem_coe, Finset.mem_Icc] at hs
                exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                  rfl⟩)
              (fun _ _ => rfl)
        _ ≤ p * H * ((9 / 32 : ℝ) ^ 3 / (1 - 9 / 32)) :=
            mul_le_mul_of_nonneg_left (sum_pow_Icc_le (by norm_num) (by norm_num) _ _)
              (mul_nonneg hp0 hH_pos.le)
    have hsum_le : p * H * (104 / 1000 + (9 / 32 : ℝ) ^ 3 / (1 - 9 / 32)) ≤ 1.2 * p := by
      have hpH : p * H ≤ p * (9 / 8) := mul_le_mul_of_nonneg_left hH_lt.le hp0
      nlinarith
    linarith
  have hodd_le : ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T ≤ 1.2 * p := by
    have hfiber : ∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T ≤
        (∑ T ∈ 𝔗.filter (fun T => T.card = 1), w T) +
        (∑ T ∈ 𝔗.filter (fun T => T.card = 3), w T) +
        ∑ t ∈ Finset.Icc 5 (max 5 𝒞.card),
          ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (t := insert 1 (insert 3 (Finset.Icc 5 (max 5 𝒞.card))))]
      · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← add_assoc]
        exact add_le_add (add_le_add (hsub_le _ 1) (hsub_le _ 3))
          (Finset.sum_le_sum fun t _ => hsub_le _ t)
      · intro T hT
        have ⟨hTmem, hodd⟩ := Finset.mem_filter.mp hT
        have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hTmem
        have hleC : T.card ≤ 𝒞.card := Finset.card_le_card hT'.1
        rcases hodd with ⟨m, hm⟩
        by_cases hm0 : m = 0
        · exact Finset.mem_insert.mpr (Or.inl (by omega))
        · by_cases hm1 : m = 1
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by omega))))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hleC.trans (le_max_right _ _)⟩))))
    have ht1 : ∑ T ∈ 𝔗.filter (fun T => T.card = 1), w T ≤ p * H := by
      have h1 := hslice 1 le_rfl
      have hu1 : upsilon 1 = 1 := by unfold upsilon; norm_num
      simpa [hu1] using h1
    have ht3 : ∑ T ∈ 𝔗.filter (fun T => T.card = 3), w T ≤
        p * H * ((3 / 2 : ℝ) * (104 / 1000) ^ 2) := by
      have h1 := hslice 3 (by norm_num)
      have hu3 : upsilon 3 = 3 / 2 := by unfold upsilon; norm_num
      rw [hu3] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 hH_pos.le))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz_le 2) (by norm_num)
    have ht5 : ∑ t ∈ Finset.Icc 5 (max 5 𝒞.card),
          ∑ T ∈ 𝔗.filter (fun T => T.card = t), w T ≤
        p * H * ((9 / 32 : ℝ) ^ 4 / (1 - 9 / 32)) := by
      calc _ ≤ ∑ t ∈ Finset.Icc 5 (max 5 𝒞.card), p * H * (9 / 32 : ℝ) ^ (t - 1) :=
            Finset.sum_le_sum fun t ht =>
              hslice_exp t (by have := (Finset.mem_Icc.mp ht).1; omega)
        _ = p * H * ∑ t ∈ Finset.Icc 5 (max 5 𝒞.card), (9 / 32 : ℝ) ^ (t - 1) := by
            rw [Finset.mul_sum]
        _ = p * H * ∑ s ∈ Finset.Icc 4 (max 5 𝒞.card - 1), (9 / 32 : ℝ) ^ s := by
            congr 1
            refine Finset.sum_nbij (· - 1)
              (fun t ht => by rw [Finset.mem_Icc] at ht ⊢; omega)
              (fun t₁ h₁ t₂ h₂ heq => by
                simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at heq; omega)
              (fun s hs => by
                simp only [Finset.mem_coe, Finset.mem_Icc] at hs
                exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                  rfl⟩)
              (fun _ _ => rfl)
        _ ≤ p * H * ((9 / 32 : ℝ) ^ 4 / (1 - 9 / 32)) :=
            mul_le_mul_of_nonneg_left (sum_pow_Icc_le (by norm_num) (by norm_num) _ _)
              (mul_nonneg hp0 hH_pos.le)
    have hsum_le :
        p * H * (1 + (3 / 2 : ℝ) * (104 / 1000) ^ 2 + (9 / 32 : ℝ) ^ 4 / (1 - 9 / 32)) ≤
        1.2 * p := by
      have hpH : p * H ≤ p * (9 / 8) := mul_le_mul_of_nonneg_left hH_lt.le hp0
      nlinarith
    linarith
  have htot : ∑ T ∈ 𝔗, w T =
      (∑ T ∈ 𝔗.filter (fun T => Even T.card), w T) +
      (∑ T ∈ 𝔗.filter (fun T => Odd T.card), w T) := by
    rw [← Finset.sum_filter_add_sum_filter_not 𝔗 (fun T => Even T.card)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T; simp [Nat.not_even_iff_odd]
  refine ⟨heven_le, hodd_le, by linarith, by linarith⟩

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [LinearOrder C] in
/-- Derivative tree-series bound from Section 6.3 (`main.tex:2678`):
`∑_{T ∈ 𝔗} |T| (p H)^{|T|} ≤ (7 / 5) * p * H`. -/
theorem sum_card_mul_pow_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card ≤ (7 / 5) * p * H := by
  intro H
  have hp0 := hLLL.p_nonneg
  obtain ⟨_, hp_lt, _, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  change Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 at hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp [H]; rw [zpow_neg]; positivity
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  let 𝔗 := Φ.twoTrees 𝒞 c₀
  have hfiber : ∑ T ∈ 𝔗, (T.card : ℝ) * (p * H) ^ T.card =
      ∑ t ∈ Finset.Icc 1 𝒞.card,
        ((𝔗.filter (fun T => T.card = t)).card : ℝ) * ((t : ℝ) * (p * H) ^ t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒞.card)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
        Finset.sum_const, nsmul_eq_mul]
    · intro T hT
      have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
      exact Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩, Finset.card_le_card hT'.1⟩
  change ∑ T ∈ 𝔗, _ ≤ _
  rw [hfiber]
  have hstep : ∑ t ∈ Finset.Icc 1 𝒞.card,
        ((𝔗.filter (fun T => T.card = t)).card : ℝ) * ((t : ℝ) * (p * H) ^ t) ≤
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
  -- Apply `sum_mul_upsilon_pow_le_of_le_mul_exp_neg` with `y = 1 / 8`:
  -- `(1/8) * exp(-1/8) > 0.110 > 9 / (32 e) > p D^2 H` and `exp(1/8) / (7/8) < 7/5`.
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

/-- Weighted first and second moment bounds for `w_T`:
`∑_T |T| w_T ≤ 2 p / (1 - 2 p D^2)` and `∑_T |T|^2 w_T ≤ 24 p`. -/
theorem sum_treeWeight_moments (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    (∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * treeWeight Φ 𝒞 c₀ T ≤
      2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) ∧
    (∑ T ∈ Φ.twoTrees 𝒞 c₀, ((T.card : ℝ) ^ 2) * treeWeight Φ 𝒞 c₀ T ≤
      24 * p) := by
  have hp0 := hLLL.p_nonneg
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
  obtain ⟨hpΓ, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL.lll
  change p * ((D : ℝ) + 1) ^ 2 < 1 / 10.87 at hpΓ
  change H < 9 / 8 at hH_lt
  change Real.exp 1 * p * (D : ℝ) ^ 2 * H < 9 / 32 at hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by dsimp [H]; rw [zpow_neg]; positivity
  let 𝔗 := Φ.twoTrees 𝒞 c₀
  let w := treeWeight Φ 𝒞 c₀
  refine ⟨?_, ?_⟩
  · have h1 : ∑ T ∈ 𝔗, (T.card : ℝ) * w T ≤
        ∑ T ∈ 𝔗, (T.card : ℝ) * (p * H) ^ T.card :=
      Finset.sum_le_sum fun T hT =>
        mul_le_mul_of_nonneg_left (treeWeight_le_pow Φ hLLL hD hT).2.2 (Nat.cast_nonneg _)
    have h2 : ∑ T ∈ 𝔗, (T.card : ℝ) * w T ≤ (7 / 5) * p * H :=
      h1.trans (sum_card_mul_pow_le Φ hLLL hD)
    have hden : 0 < 1 - 2 * p * (D : ℝ) ^ 2 := by
      have hD2 : (D : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hD2 hp0]
    have hden1 : 1 - 2 * p * (D : ℝ) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (D : ℝ)]
    have h3 : (7 / 5) * p * H ≤ 2 * p := by nlinarith
    have h4 : 2 * p ≤ 2 * p / (1 - 2 * p * (D : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden]; nlinarith
    linarith
  · -- Second moment: `∑_T |T|^2 w_T ≤ p H ∑_{t=1}^m t^2 (9/32)^{t-1} ≤ 12 p H ≤ 24 p`.
    have hfiber : ∑ T ∈ 𝔗, ((T.card : ℝ) ^ 2) * w T ≤
        p * H * ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (9 / 32 : ℝ) ^ (t - 1) := by
      calc ∑ T ∈ 𝔗, ((T.card : ℝ) ^ 2) * w T
          ≤ ∑ T ∈ 𝔗, ((T.card : ℝ) ^ 2) * (p * H) ^ T.card :=
            Finset.sum_le_sum fun T hT =>
              mul_le_mul_of_nonneg_left (treeWeight_le_pow Φ hLLL hD hT).2.2 (sq_nonneg _)
        _ = ∑ t ∈ Finset.Icc 1 𝒞.card,
              ((𝔗.filter (fun T => T.card = t)).card : ℝ) *
                ((t : ℝ) ^ 2 * (p * H) ^ t) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
              (t := Finset.Icc 1 𝒞.card)]
            · refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
                Finset.sum_const, nsmul_eq_mul]
            · intro T hT
              have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
              exact Finset.mem_Icc.mpr
                ⟨Finset.card_pos.mpr ⟨c₀, hT'.2.1⟩, Finset.card_le_card hT'.1⟩
        _ ≤ p * H *
              ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (9 / 32 : ℝ) ^ (t - 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            have hcnt := card_twoTrees_size_le_exp Φ hLLL.depDeg_le c₀ ht1
            have h1 := mul_le_mul_of_nonneg_right hcnt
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
    -- Elementary identity: `∑_{t=1}^N t^2 (1/2)^{t-1} = 12 - (2N^2 + 8N + 12) / 2^N ≤ 12`.
    have hsq_half : ∀ N : ℕ,
        ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) ≤ 12 := by
      suffices hclosed : ∀ N : ℕ,
          ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) =
          12 - (2 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 12) * (1 / 2 : ℝ) ^ N by
        intro N; rw [hclosed N]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
        push_cast; rw [pow_succ]; ring
    have hmono :
        ∑ t ∈ Finset.Icc 1 𝒞.card, ((t : ℝ) ^ 2) * (9 / 32 : ℝ) ^ (t - 1) ≤ 12 :=
      (Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (sq_nonneg _)).trans (hsq_half 𝒞.card)
    calc _ ≤ p * H * 12 :=
          hfiber.trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg hp0 hH_pos.le))
      _ ≤ 24 * p := by nlinarith

end TreeWeightBounds

/-! ### 2. Local Redraw Experiment, Assignment Partition, and Costed Reciprocal Test -/

section ProposePrimitives

section LocalExperiment

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

/-- Local redraw experiment (`main.tex:2550-2556`): draw `τ ~ ℙ` repeatedly while `τ` satisfies
`c` and a fresh unbiased bit is `1`. Stops at geometric step `j` (rate `(1 - p_c)/2`), charging
`j + 1` oracle evaluations and `j + 1` steps. -/
@[expose] noncomputable def localExpPMF (Φ : CSPFormula V Q C) (c : C) :
    CostedPMF (Assignment V Q) :=
  let p := Φ.violProb c
  let r : ℝ := (1 - p) / 2
  have hr0 : 0 ≤ r := by
    have hp1 : p ≤ 1 := by
      unfold p CSPFormula.violProb uniformProb
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
    dsimp only [r]; linarith
  have hr1 : r < 1 := by
    have hp0 : 0 ≤ p := uniformProb_nonneg _
    dsimp only [r]; linarith
  -- Final draw conditioned on stopping (violating `c` w.p. `2p/(1+p)`, else uniform satisfying).
  let finalDraw : PMF (Assignment V Q) :=
    PMF.ofFintype (fun σ : Assignment V Q =>
      ENNReal.ofReal ((if Φ.violates c σ then (2 : ℝ) else 1) /
        ((1 + p) * (Fintype.card (Assignment V Q) : ℝ)))) (by
      have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Assignment V Q)
      have hp0 : 0 ≤ p := uniformProb_nonneg _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)]
      have hsum : ∑ σ : Assignment V Q,
          (if Φ.violates c σ then (2 : ℝ) else 1) /
            ((1 + p) * (Fintype.card (Assignment V Q) : ℝ)) = 1 := by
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
        unfold p CSPFormula.violProb uniformProb
        field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]
      rw [hsum, ENNReal.ofReal_one])
  (geomPMF r hr0 hr1).bind fun j =>
    finalDraw.map fun σ => (σ, j + 1, j + 1)

/-- Exact violation probability, satisfaction probability, and expected oracle/step cost
of `localExpPMF Φ c`. -/
theorem localExpPMF_spec (Φ : CSPFormula V Q C) (c : C) :
    let p := Φ.violProb c
    pmfProb (localExpPMF Φ c) (fun s => Φ.violates c s.1 = true) = 2 * p / (1 + p) ∧
    pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.1 = true) = (1 - p) / (1 + p) ∧
    Summable (fun s => (localExpPMF Φ c s).toReal * (s.2.1 : ℝ)) ∧
    pmfExpQueries (localExpPMF Φ c) = 2 / (1 + p) ∧
    Summable (fun s => (localExpPMF Φ c s).toReal * (s.2.2 : ℝ)) ∧
    pmfExpSteps (localExpPMF Φ c) = 2 / (1 + p) := by
  classical
  intro p
  have hp0 : 0 ≤ p := uniformProb_nonneg _
  have hp1 : p ≤ 1 := by
    unfold p CSPFormula.violProb uniformProb
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
  have hQpos : (0 : ℝ) < (Fintype.card (Assignment V Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Assignment V Q)
  set r : ℝ := (1 - p) / 2 with hr_def
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  let finalDraw : PMF (Assignment V Q) :=
    PMF.ofFintype (fun σ : Assignment V Q =>
      ENNReal.ofReal ((if Φ.violates c σ then (2 : ℝ) else 1) /
        ((1 + p) * (Fintype.card (Assignment V Q) : ℝ)))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)]
      have hsum : ∑ σ : Assignment V Q,
          (if Φ.violates c σ then (2 : ℝ) else 1) /
            ((1 + p) * (Fintype.card (Assignment V Q) : ℝ)) = 1 := by
        rw [← Finset.sum_div]
        have hnum : ∑ σ : Assignment V Q, (if Φ.violates c σ then (2 : ℝ) else 1) =
            (Fintype.card (Assignment V Q) : ℝ) + ((Φ.violSet c).card : ℝ) := by
          have hsplit : ∀ σ : Assignment V Q,
              (if Φ.violates c σ then (2 : ℝ) else 1) =
              1 + (if Φ.violates c σ then (1 : ℝ) else 0) := fun σ => by split_ifs <;> norm_num
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, Finset.sum_boole]; rfl
        rw [hnum]; unfold p CSPFormula.violProb uniformProb
        field_simp [ne_of_gt hQpos, show 1 + ((Φ.violSet c).card : ℝ) /
          (Fintype.card (Assignment V Q) : ℝ) ≠ 0 by positivity]
      rw [hsum, ENNReal.ofReal_one])
  let stepPMF : ℕ → CostedPMF (Assignment V Q) :=
    fun j => finalDraw.map fun σ => (σ, j + 1, j + 1)
  have hdef : localExpPMF Φ c = (geomPMF r hr0 hr1).bind stepPMF := rfl
  have hviol_fd : pmfProb finalDraw (fun σ => Φ.violates c σ = true) = 2 * p / (1 + p) := by
    rw [pmfProb_eq_pmfExp]; unfold pmfExp; rw [tsum_fintype]
    have hterm : ∀ σ : Assignment V Q,
        (finalDraw σ).toReal * (if Φ.violates c σ = true then (1 : ℝ) else 0) =
        if Φ.violates c σ = true then
          2 / ((1 + p) * (Fintype.card (Assignment V Q) : ℝ))
        else 0 := fun σ => by
      dsimp [finalDraw]
      rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
      split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold p CSPFormula.violProb uniformProb CSPFormula.violSet
    have hden : 1 + ((Finset.univ.filter (fun σ => Φ.violates c σ = true)).card : ℝ) /
        (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hQpos, hden]
  have hgeom_j : HasSum (fun j : ℕ => (geomPMF r hr0 hr1 j).toReal * ((j + 1 : ℕ) : ℝ))
      (1 / (1 - r)) := by
    have h1 : ∀ j : ℕ, (geomPMF r hr0 hr1 j).toReal * ((j + 1 : ℕ) : ℝ) =
        (1 - r) * (((j : ℝ) + 1) * r ^ j) := fun j => by
      change (ENNReal.ofReal (r ^ j * (1 - r))).toReal * ((j + 1 : ℕ) : ℝ) = _
      rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr0 j) (by linarith))]
      push_cast; ring
    simp_rw [h1]
    have hhs := hasSum_coe_mul_geometric_of_norm_lt_one (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have hhs0 := hasSum_geometric_of_lt_one hr0 hr1
    have hadd := hhs.add hhs0
    have hcomb :
        (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) = fun j : ℕ => (j : ℝ) * r ^ j + r ^ j := by
      ext j; ring
    rw [← hcomb] at hadd
    have hmul := hadd.mul_left (1 - r)
    convert hmul using 1
    field_simp [show 1 - r ≠ 0 by linarith]; ring
  have h1mr : 1 - r = (1 + p) / 2 := by linarith
  have hin_viol : ∀ j : ℕ,
      Summable (fun s =>
        (stepPMF j s).toReal * (if Φ.violates c s.1 = true then (1 : ℝ) else 0)) ∧
      pmfExp (stepPMF j) (fun s => if Φ.violates c s.1 = true then (1 : ℝ) else 0) =
        2 * p / (1 + p) := fun j => by
    have hm := pmfExp_map_nonneg finalDraw (fun σ => (σ, j + 1, j + 1))
      (f := fun s => if Φ.violates c s.1 = true then (1 : ℝ) else 0)
      (fun _ => by split_ifs <;> norm_num) Summable.of_finite
    refine ⟨hm.1, ?_⟩
    change pmfExp (finalDraw.map _) _ = _
    rw [hm.2, ← hviol_fd, pmfProb_eq_pmfExp]; rfl
  have hviol :
      pmfProb (localExpPMF Φ c) (fun s => Φ.violates c s.1 = true) = 2 * p / (1 + p) := by
    rw [pmfProb_eq_pmfExp, hdef]
    have hb := pmfExp_bind_nonneg (geomPMF r hr0 hr1) stepPMF
      (h := fun s => if Φ.violates c s.1 = true then (1 : ℝ) else 0)
      (fun _ => by split_ifs <;> norm_num) (fun j => (hin_viol j).1)
      (by simp_rw [(hin_viol _).2]; exact (pmf_toReal_summable _).mul_right _)
    rw [hb.2]; simp_rw [(hin_viol _).2]; unfold pmfExp
    rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
  have hsat :
      pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.1 = true) = (1 - p) / (1 + p) := by
    have hcomp := pmfProb_compl (localExpPMF Φ c) (fun s => Φ.violates c s.1 = true)
    have heq : pmfProb (localExpPMF Φ c) (fun s => Φ.satisfies c s.1 = true) =
        pmfProb (localExpPMF Φ c) (fun s => ¬(Φ.violates c s.1 = true)) := by
      unfold pmfProb pmfExp; refine tsum_congr fun s => ?_
      have : Φ.satisfies c s.1 = true ↔ ¬(Φ.violates c s.1 = true) := by
        cases h : Φ.satisfies c s.1 <;> simp [CSPFormula.violates, h]
      simp [this]
    rw [heq]; rw [hviol] at hcomp
    have h1p : 1 + p ≠ 0 := by linarith
    field_simp [h1p] at hcomp ⊢; linarith
  have hin_q : ∀ j : ℕ,
      Summable (fun s => (stepPMF j s).toReal * (s.2.1 : ℝ)) ∧
      pmfExp (stepPMF j) (fun s => (s.2.1 : ℝ)) = ((j + 1 : ℕ) : ℝ) := fun j => by
    have hm := pmfExp_map_nonneg finalDraw (fun σ => (σ, j + 1, j + 1))
      (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) Summable.of_finite
    refine ⟨hm.1, ?_⟩
    change pmfExp (finalDraw.map _) _ = _
    rw [hm.2]; unfold pmfExp; simp only [Function.comp_apply]
    rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
  have hin_t : ∀ j : ℕ,
      Summable (fun s => (stepPMF j s).toReal * (s.2.2 : ℝ)) ∧
      pmfExp (stepPMF j) (fun s => (s.2.2 : ℝ)) = ((j + 1 : ℕ) : ℝ) := fun j => by
    have hm := pmfExp_map_nonneg finalDraw (fun σ => (σ, j + 1, j + 1))
      (f := fun s : Assignment V Q × ℕ × ℕ => (s.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) Summable.of_finite
    refine ⟨hm.1, ?_⟩
    change pmfExp (finalDraw.map _) _ = _
    rw [hm.2]; unfold pmfExp; simp only [Function.comp_apply]
    rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
  have hq := pmfExp_bind_nonneg (geomPMF r hr0 hr1) stepPMF
    (h := fun s => (s.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) (fun j => (hin_q j).1)
    (by simp_rw [(hin_q _).2]; exact hgeom_j.summable)
  have ht := pmfExp_bind_nonneg (geomPMF r hr0 hr1) stepPMF
    (h := fun s => (s.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) (fun j => (hin_t j).1)
    (by simp_rw [(hin_t _).2]; exact hgeom_j.summable)
  refine ⟨hviol, hsat, hq.1, ?_, ht.1, ?_⟩
  · unfold pmfExpQueries; rw [hdef, hq.2]; simp_rw [(hin_q _).2]; unfold pmfExp
    rw [hgeom_j.tsum_eq, h1mr]; field_simp [show 1 + p ≠ 0 by linarith]
  · unfold pmfExpSteps; rw [hdef, ht.2]; simp_rw [(hin_t _).2]; unfold pmfExp
    rw [hgeom_j.tsum_eq, h1mr]; field_simp [show 1 + p ≠ 0 by linarith]

end LocalExperiment

section NeighborhoodAssign

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Assign each `x ∈ Γ^{≤2}_𝒞(T)` to the minimum `c ∈ T` at distance `≤ 2` from `x`
(`main.tex:2559-2560`). -/
@[expose] def assignRoot (Φ : CSPFormula V Q C) (𝒞 T : Finset C) (x : C) : Option C :=
  let S := T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c})
  if h : S.Nonempty then some (S.min' h) else none

/-- Rejected constraints `b ∈ R(T)` assigned to `c ∈ T`. -/
@[expose] def assignedRejected (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (c : C) : Finset C :=
  (canonicalRejected Φ 𝒞 c₀ T).filter (fun b => assignRoot Φ 𝒞 T b = some c)

/-- Recursive indices `i : Fin (nbrTwoList Φ 𝒞 c₀ T).length` assigned to `c ∈ T`. -/
@[expose] def assignedNbrTwo (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C)
    (c : C) : List (Fin (nbrTwoList Φ 𝒞 c₀ T).length) :=
  (List.finRange (nbrTwoList Φ 𝒞 c₀ T).length).filter
    (fun i => assignRoot Φ 𝒞 T ((nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) == some c)

lemma assignRoot_some_of_mem_inclNbrTwo (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {x : C}
    (hx : x ∈ Φ.inclNbrTwo 𝒞 T) :
    ∃ c ∈ T, assignRoot Φ 𝒞 T x = some c := by
  rw [CSPFormula.inclNbrTwo, Finset.mem_filter] at hx
  have hne : (T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c})).Nonempty := by
    rcases hx.2 with hxT | ⟨u, huT, hdist⟩
    · refine ⟨x, Finset.mem_filter.mpr ⟨hxT, ?_⟩⟩
      rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
      exact ⟨hx.1, Or.inl (Finset.mem_singleton_self x)⟩
    · refine ⟨u, Finset.mem_filter.mpr ⟨huT, ?_⟩⟩
      rw [CSPFormula.inclNbrTwo, Finset.mem_filter]
      exact ⟨hx.1, Or.inr ⟨u, Finset.mem_singleton_self u, hdist⟩⟩
  refine ⟨(T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c})).min' hne, ?_,
    by simp [assignRoot, hne]⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

omit [LinearOrder C] in
private lemma sqNbr_card_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (c : C) :
    let N1 (u : C) : Finset C := 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
    let N2 : Finset C := N1 c ∪ (N1 c).biUnion (fun w => (N1 w).erase c)
    N2.card ≤ D ^ 2 ∧ ∀ b, (sqGraph (Φ.depGraph 𝒞)).Adj c b → b ∈ N2 := by
  intro N1 N2
  constructor
  · by_cases hc : c ∈ 𝒞
    · have hN1c : (N1 c).card ≤ D := hD c hc
      rcases Nat.eq_zero_or_pos D with rfl | hD1
      · have hemp : N1 c = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hN1c)
        simp [N2, hemp]
      · have herase : ∀ w ∈ N1 c, ((N1 w).erase c).card ≤ D - 1 := fun w hw => by
          have hw' := Finset.mem_filter.mp hw
          have hc_in : c ∈ N1 w := Finset.mem_filter.mpr ⟨hc, hw'.2.symm⟩
          rw [Finset.card_erase_of_mem hc_in]
          exact Nat.sub_le_sub_right (hD w hw'.1) 1
        calc N2.card
            ≤ (N1 c).card + ((N1 c).biUnion (fun w => (N1 w).erase c)).card :=
              Finset.card_union_le _ _
          _ ≤ (N1 c).card + ∑ w ∈ N1 c, ((N1 w).erase c).card :=
              Nat.add_le_add le_rfl Finset.card_biUnion_le
          _ ≤ (N1 c).card + ∑ _w ∈ N1 c, (D - 1) :=
              Nat.add_le_add le_rfl (Finset.sum_le_sum herase)
          _ = (N1 c).card + (N1 c).card * (D - 1) := by simp
          _ = (N1 c).card * (1 + (D - 1)) := by ring
          _ = (N1 c).card * D := by rw [Nat.add_sub_of_le hD1]
          _ ≤ D * D := Nat.mul_le_mul_right D hN1c
          _ = D ^ 2 := (sq D).symm
    · have hemp : N1 c = ∅ := by
        ext w; simp only [N1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hadj; exact hc hadj.1
      simp [N2, hemp]
  · intro b hadj
    rcases hadj.2 with h1 | ⟨w, hw1, hw2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.2.1, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨hw1.2.1, hw1⟩
      · exact Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_filter.mpr ⟨hw2.2.1, hw2⟩⟩

lemma card_assignedRejected_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) (c : C) :
    (assignedRejected Φ 𝒞 c₀ T c).card ≤ D ^ 2 := by
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hspec := canonicalTreeState_spec Φ (hT'.1 hT'.2.1) hT'.2.1
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hsq := sqNbr_card_le Φ hD c
  set N1 := fun u : C => 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  set N2 := N1 c ∪ (N1 c).biUnion (fun w => (N1 w).erase c)
  have hsub : assignedRejected Φ 𝒞 c₀ T c ⊆ N2 := by
    intro b hb
    have ⟨hbR, hass⟩ := Finset.mem_filter.mp hb
    dsimp only [assignRoot] at hass
    split_ifs at hass with hne
    injection hass with hEq
    have hmin := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    rw [hEq] at hmin
    have hne_cb : c ≠ b := by
      rintro rfl
      have hdisj : Disjoint T (canonicalRejected Φ 𝒞 c₀ T) := by
        have := hspec.2.2.2.1; rwa [hfix] at this
      exact Finset.disjoint_left.mp hdisj hmin.1 hbR
    rcases (Finset.mem_filter.mp hmin.2).2 with hbc | ⟨u, hu1, hdist⟩
    · exact absurd (Finset.mem_singleton.mp hbc).symm hne_cb
    · rw [Finset.mem_singleton.mp hu1] at hdist
      exact hsq.2 b hdist.symm
  exact (Finset.card_le_card hsub).trans hsq.1

lemma length_assignedNbrTwo_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (c : C) :
    (assignedNbrTwo Φ 𝒞 c₀ T c).length ≤ (D + 1) ^ 2 := by
  have hsq := sqNbr_card_le Φ hD c
  set N1 := fun u : C => 𝒞.filter (fun w => (Φ.depGraph 𝒞).Adj u w)
  set N2 := N1 c ∪ (N1 c).biUnion (fun w => (N1 w).erase c)
  have hnodup : (assignedNbrTwo Φ 𝒞 c₀ T c).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  let f : Fin (nbrTwoList Φ 𝒞 c₀ T).length → C :=
    fun i => (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2
  have hinj : Set.InjOn f ((assignedNbrTwo Φ 𝒞 c₀ T c).toFinset : Set _) := by
    intro i _ j _ hEq
    have hnd : (nbrTwoList Φ 𝒞 c₀ T).Nodup := Finset.sort_nodup _ _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : (assignedNbrTwo Φ 𝒞 c₀ T c).toFinset.image f ⊆ insert c N2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have hass : assignRoot Φ 𝒞 T (f i) = some c := by simpa [f] using hmem
    dsimp only [assignRoot] at hass
    split_ifs at hass with hne
    injection hass with hEq
    have hmin := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    rw [hEq] at hmin
    rcases (Finset.mem_filter.mp hmin.2).2 with hbc | ⟨u, hu1, hdist⟩
    · rw [Finset.mem_singleton.mp hbc]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hu1] at hdist
      exact Finset.mem_insert_of_mem (hsq.2 (f i) hdist.symm)
  calc ((assignedNbrTwo Φ 𝒞 c₀ T c).toFinset.image f).card
      ≤ (insert c N2).card := Finset.card_le_card hsub
    _ ≤ N2.card + 1 := Finset.card_insert_le _ _
    _ ≤ D ^ 2 + 1 := Nat.add_le_add_right hsq.1 1
    _ ≤ (D + 1) ^ 2 := by
      have : (D + 1) ^ 2 = D ^ 2 + 2 * D + 1 := by ring
      omega

end NeighborhoodAssign

end ProposePrimitives

section CostedOracles

/-- Short-circuiting conjunction of a list of costed Boolean tests returning `false` (`0` = pass)
iff every test returns `false`, stopping immediately on the first `true` (`1` = fail). -/
@[expose] noncomputable def shortCircuitPassPMF : List (CostedPMF Bool) → CostedPMF Bool
  | [] => costPure false
  | μ :: rest =>
    costBind μ fun b =>
      if b then costPure true else shortCircuitPassPMF rest

/-- Exact pass probability and short-circuiting expected costs of `shortCircuitPassPMF`. -/
theorem shortCircuitPassPMF_spec (L : List (CostedPMF Bool))
    (hfin : ∀ μ ∈ L,
      Summable (fun z => (μ z).toReal * (z.2.1 : ℝ)) ∧
      Summable (fun z => (μ z).toReal * (z.2.2 : ℝ))) :
    pmfProb (shortCircuitPassPMF L) (fun z => z.1 = false) =
      (L.map (fun μ => pmfProb μ (fun z => z.1 = false))).prod ∧
    Summable (fun z => (shortCircuitPassPMF L z).toReal * (z.2.1 : ℝ)) ∧
    Summable (fun z => (shortCircuitPassPMF L z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpQueries (shortCircuitPassPMF L) =
      ∑ i : Fin L.length,
        ((L.take i.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
          pmfExpQueries (L[i.1]'i.2) ∧
    pmfExpSteps (shortCircuitPassPMF L) =
      ∑ i : Fin L.length,
        ((L.take i.1).map (fun μ => pmfProb μ (fun z => z.1 = false))).prod *
          pmfExpSteps (L[i.1]'i.2) := by
  induction L with
  | nil =>
    have hp : pmfProb (costPure false) (fun z => z.1 = false) = 1 := by
      unfold pmfProb pmfExp costPure
      rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    have hq0 :
        Summable (fun z : Bool × ℕ × ℕ => (costPure false z).toReal * (z.2.1 : ℝ)) ∧
        pmfExpQueries (costPure false) = 0 := by
      refine ⟨summable_of_ne_finset_zero (s := {(false, 0, 0)}) fun x hx => by
          simp [costPure, PMF.pure_apply, show x ≠ (false, 0, 0) by simpa using hx], ?_⟩
      unfold pmfExpQueries pmfExp costPure
      rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    have ht0 :
        Summable (fun z : Bool × ℕ × ℕ => (costPure false z).toReal * (z.2.2 : ℝ)) ∧
        pmfExpSteps (costPure false) = 0 := by
      refine ⟨summable_of_ne_finset_zero (s := {(false, 0, 0)}) fun x hx => by
          simp [costPure, PMF.pure_apply, show x ≠ (false, 0, 0) by simpa using hx], ?_⟩
      unfold pmfExpSteps pmfExp costPure
      rw [tsum_eq_single (false, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    exact ⟨by simpa [shortCircuitPassPMF] using hp, hq0.1, ht0.1,
      by simpa [shortCircuitPassPMF] using hq0.2, by simpa [shortCircuitPassPMF] using ht0.2⟩
  | cons μ rest ih =>
    have hμ := hfin μ List.mem_cons_self
    have ⟨hprob_r, hq_rs, ht_rs, hq_r, ht_r⟩ :=
      ih (fun ν hν => hfin ν (List.mem_cons_of_mem _ hν))
    let K : Bool → CostedPMF Bool :=
      fun b => if b then costPure true else shortCircuitPassPMF rest
    let shift : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Bool × ℕ × ℕ :=
      fun s z => (z.1, z.2.1 + s.2.1, z.2.2 + s.2.2)
    let f : Bool × ℕ × ℕ → CostedPMF Bool := fun s => (K s.1).map (shift s)
    have hdef : shortCircuitPassPMF (μ :: rest) = μ.bind f := rfl
    have hμ_ind : Summable
        (fun s : Bool × ℕ × ℕ => (μ s).toReal * (if s.1 = false then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun s => by have := pmf_toReal_nonneg μ s; split_ifs <;> linarith)
        (pmf_toReal_summable μ)
    have hp_in : ∀ s : Bool × ℕ × ℕ,
        Summable (fun z => (f s z).toReal * (if z.1 = false then (1 : ℝ) else 0)) ∧
        pmfExp (f s) (fun z => if z.1 = false then (1 : ℝ) else 0) =
          if s.1 = false then
            pmfProb (shortCircuitPassPMF rest) (fun z => z.1 = false)
          else 0 := fun s => by
      have hm := pmfExp_map_nonneg (K s.1) (shift s)
        (f := fun z => if z.1 = false then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
        (Summable.of_nonneg_of_le (fun _ => by dsimp only [shift]; split_ifs <;> positivity)
          (fun x => by
            dsimp only [shift]
            have := pmf_toReal_nonneg (K s.1) x; split_ifs <;> linarith)
          (pmf_toReal_summable _))
      refine ⟨hm.1, ?_⟩
      change pmfExp ((K s.1).map (shift s)) _ = _
      rw [hm.2]
      cases hsb : s.1
      · change pmfExp (shortCircuitPassPMF rest) _ = pmfProb (shortCircuitPassPMF rest) _
        rw [pmfProb_eq_pmfExp]; rfl
      · simp only [K, ↓reduceIte, Bool.true_eq_false, shift]
        unfold pmfExp costPure
        rw [tsum_eq_single (true, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    have hprob_step := pmfExp_bind_nonneg μ f
      (h := fun z => if z.1 = false then (1 : ℝ) else 0)
      (fun _ => by split_ifs <;> norm_num)
      (fun s => (hp_in s).1)
      (by
        simp_rw [(hp_in _).2]
        have hmul : (fun s : Bool × ℕ × ℕ => (μ s).toReal *
              (if s.1 = false then
                pmfProb (shortCircuitPassPMF rest) (fun z => z.1 = false)
              else 0)) =
            fun s => ((μ s).toReal * (if s.1 = false then (1 : ℝ) else 0)) *
              pmfProb (shortCircuitPassPMF rest) (fun z => z.1 = false) := by
          ext s; split_ifs <;> ring
        rw [hmul]; exact hμ_ind.mul_right _)
    have hq_in : ∀ s : Bool × ℕ × ℕ,
        Summable (fun z => (f s z).toReal * (z.2.1 : ℝ)) ∧
        pmfExp (f s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries (K s.1) := fun s => by
      have hKs : Summable (fun z => (K s.1 z).toReal * (z.2.1 : ℝ)) := by
        cases hsb : s.1
        · simpa only [K, hsb, Bool.false_eq_true, ↓reduceIte] using hq_rs
        · exact summable_of_ne_finset_zero (s := {(true, 0, 0)}) fun x hx => by
            simp [K, costPure, PMF.pure_apply, show x ≠ (true, 0, 0) by simpa using hx]
      have hsplit :
          (fun z : Bool × ℕ × ℕ => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
          fun z => (K s.1 z).toReal * (z.2.1 : ℝ) + (s.2.1 : ℝ) * (K s.1 z).toReal := by
        ext z; push_cast; ring
      have hin : Summable
          (fun z : Bool × ℕ × ℕ => (K s.1 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) := by
        rw [hsplit]; exact hKs.add ((pmf_toReal_summable _).mul_left _)
      have hm := pmfExp_map_nonneg (K s.1) (shift s)
        (f := fun z : Bool × ℕ × ℕ => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
      refine ⟨hm.1, ?_⟩
      change pmfExp ((K s.1).map (shift s)) _ = _
      rw [hm.2]; unfold pmfExpQueries pmfExp
      simp only [Function.comp_apply, shift]
      rw [hsplit, hKs.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
        pmf_toReal_tsum, mul_one]; ring
    have ht_in : ∀ s : Bool × ℕ × ℕ,
        Summable (fun z => (f s z).toReal * (z.2.2 : ℝ)) ∧
        pmfExp (f s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + pmfExpSteps (K s.1) := fun s => by
      have hKs : Summable (fun z => (K s.1 z).toReal * (z.2.2 : ℝ)) := by
        cases hsb : s.1
        · simpa only [K, hsb, Bool.false_eq_true, ↓reduceIte] using ht_rs
        · exact summable_of_ne_finset_zero (s := {(true, 0, 0)}) fun x hx => by
            simp [K, costPure, PMF.pure_apply, show x ≠ (true, 0, 0) by simpa using hx]
      have hsplit :
          (fun z : Bool × ℕ × ℕ => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
          fun z => (K s.1 z).toReal * (z.2.2 : ℝ) + (s.2.2 : ℝ) * (K s.1 z).toReal := by
        ext z; push_cast; ring
      have hin : Summable
          (fun z : Bool × ℕ × ℕ => (K s.1 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) := by
        rw [hsplit]; exact hKs.add ((pmf_toReal_summable _).mul_left _)
      have hm := pmfExp_map_nonneg (K s.1) (shift s)
        (f := fun z : Bool × ℕ × ℕ => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
      refine ⟨hm.1, ?_⟩
      change pmfExp ((K s.1).map (shift s)) _ = _
      rw [hm.2]; unfold pmfExpSteps pmfExp
      simp only [Function.comp_apply, shift]
      rw [hsplit, hKs.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
        pmf_toReal_tsum, mul_one]; ring
    have hq_true0 : pmfExpQueries (costPure true) = 0 := by
      unfold pmfExpQueries pmfExp costPure
      rw [tsum_eq_single (true, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    have ht_true0 : pmfExpSteps (costPure true) = 0 := by
      unfold pmfExpSteps pmfExp costPure
      rw [tsum_eq_single (true, 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    have hq_eq_fun :
        (fun s : Bool × ℕ × ℕ => (μ s).toReal * ((s.2.1 : ℝ) + pmfExpQueries (K s.1))) =
        fun s => (μ s).toReal * (s.2.1 : ℝ) +
          pmfExpQueries (shortCircuitPassPMF rest) *
            ((μ s).toReal * (if s.1 = false then (1 : ℝ) else 0)) := by
      ext s; cases s.1 <;> simp [K, hq_true0]; ring
    have ht_eq_fun :
        (fun s : Bool × ℕ × ℕ => (μ s).toReal * ((s.2.2 : ℝ) + pmfExpSteps (K s.1))) =
        fun s => (μ s).toReal * (s.2.2 : ℝ) +
          pmfExpSteps (shortCircuitPassPMF rest) *
            ((μ s).toReal * (if s.1 = false then (1 : ℝ) else 0)) := by
      ext s; cases s.1 <;> simp [K, ht_true0]; ring
    have hq_step := pmfExp_bind_nonneg μ f (h := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun s => (hq_in s).1)
      (by simp_rw [(hq_in _).2]; rw [hq_eq_fun]; exact hμ.1.add (hμ_ind.mul_left _))
    have ht_step := pmfExp_bind_nonneg μ f (h := fun z => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun s => (ht_in s).1)
      (by simp_rw [(ht_in _).2]; rw [ht_eq_fun]; exact hμ.2.add (hμ_ind.mul_left _))
    have hμp : (∑' s, (μ s).toReal * (if s.1 = false then (1 : ℝ) else 0)) =
        pmfProb μ (fun z => z.1 = false) := (pmfProb_eq_pmfExp μ _).symm
    refine ⟨?_, hq_step.1, ht_step.1, ?_, ?_⟩
    · rw [pmfProb_eq_pmfExp, hdef, hprob_step.2]; simp_rw [(hp_in _).2]; unfold pmfExp
      have hmul : (fun s : Bool × ℕ × ℕ => (μ s).toReal *
            (if s.1 = false then
              pmfProb (shortCircuitPassPMF rest) (fun z => z.1 = false)
            else 0)) =
          fun s => ((μ s).toReal * (if s.1 = false then (1 : ℝ) else 0)) *
            pmfProb (shortCircuitPassPMF rest) (fun z => z.1 = false) := by
        ext s; split_ifs <;> ring
      rw [hmul, tsum_mul_right, hprob_r, hμp, List.map_cons, List.prod_cons]
    · change pmfExp (shortCircuitPassPMF (μ :: rest)) _ = _
      rw [hdef, hq_step.2]; simp_rw [(hq_in _).2]; unfold pmfExp
      rw [hq_eq_fun, hμ.1.tsum_add (hμ_ind.mul_left _), tsum_mul_left, hμp]
      change pmfExpQueries μ + pmfExpQueries (shortCircuitPassPMF rest) *
        pmfProb μ (fun z => z.1 = false) = _
      rw [hq_r]; symm; refine (Fin.sum_univ_succ _).trans ?_
      simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, one_mul,
        List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.map_cons,
        List.prod_cons, List.getElem_cons_succ, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    · change pmfExp (shortCircuitPassPMF (μ :: rest)) _ = _
      rw [hdef, ht_step.2]; simp_rw [(ht_in _).2]; unfold pmfExp
      rw [ht_eq_fun, hμ.2.tsum_add (hμ_ind.mul_left _), tsum_mul_left, hμp]
      change pmfExpSteps μ + pmfExpSteps (shortCircuitPassPMF rest) *
        pmfProb μ (fun z => z.1 = false) = _
      rw [ht_r]; symm; refine (Fin.sum_univ_succ _).trans ?_
      simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, one_mul,
        List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.map_cons,
        List.prod_cons, List.getElem_cons_succ, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring

/-- Repeat a costed Boolean oracle `n` times, summing only its oracle queries and time steps. -/
@[expose] noncomputable def repeatOracleCost (𝒪 : CostedPMF Bool) : ℕ → CostedPMF Unit
  | 0 => costPure ()
  | n + 1 =>
    costBind (repeatOracleCost 𝒪 n) fun _ =>
      𝒪.map fun z => ((), z.2.1, z.2.2)

lemma repeatOracleCost_exp (𝒪 : CostedPMF Bool)
    (hq : Summable (fun z => (𝒪 z).toReal * (z.2.1 : ℝ)))
    (ht : Summable (fun z => (𝒪 z).toReal * (z.2.2 : ℝ))) (n : ℕ) :
    Summable (fun z => (repeatOracleCost 𝒪 n z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (repeatOracleCost 𝒪 n) = (n : ℝ) * pmfExpQueries 𝒪 ∧
    Summable (fun z => (repeatOracleCost 𝒪 n z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (repeatOracleCost 𝒪 n) = (n : ℝ) * pmfExpSteps 𝒪 := by
  induction n with
  | zero =>
    have hq0 : Summable (fun z : Unit × ℕ × ℕ => (costPure () z).toReal * (z.2.1 : ℝ)) ∧
        pmfExpQueries (costPure ()) = 0 := by
      refine ⟨summable_of_ne_finset_zero (s := {((), 0, 0)}) fun x hx => by
          simp [costPure, PMF.pure_apply, show x ≠ ((), 0, 0) by simpa using hx], ?_⟩
      unfold pmfExpQueries pmfExp costPure
      rw [tsum_eq_single ((), 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    have ht0 : Summable (fun z : Unit × ℕ × ℕ => (costPure () z).toReal * (z.2.2 : ℝ)) ∧
        pmfExpSteps (costPure ()) = 0 := by
      refine ⟨summable_of_ne_finset_zero (s := {((), 0, 0)}) fun x hx => by
          simp [costPure, PMF.pure_apply, show x ≠ ((), 0, 0) by simpa using hx], ?_⟩
      unfold pmfExpSteps pmfExp costPure
      rw [tsum_eq_single ((), 0, 0) (fun x hx => by simp [PMF.pure_apply, hx])]; simp
    exact ⟨hq0.1, by simpa [repeatOracleCost] using hq0.2, ht0.1,
      by simpa [repeatOracleCost] using ht0.2⟩
  | succ k ih =>
    rcases ih with ⟨hqk_s, hqk, htk_s, htk⟩
    let ν := repeatOracleCost 𝒪 k
    let g : Unit × ℕ × ℕ → Bool × ℕ × ℕ → Unit × ℕ × ℕ :=
      fun s z => ((), z.2.1 + s.2.1, z.2.2 + s.2.2)
    let f : Unit × ℕ × ℕ → CostedPMF Unit := fun s => 𝒪.map (g s)
    have hdef : repeatOracleCost 𝒪 (k + 1) = ν.bind f := by
      simp only [repeatOracleCost, costBind, addCost, ν, f, g, PMF.map_comp]; rfl
    have hq_in : ∀ s : Unit × ℕ × ℕ,
        Summable (fun z => (f s z).toReal * (z.2.1 : ℝ)) ∧
        pmfExp (f s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries 𝒪 := fun s => by
      have hsplit :
          (fun z : Bool × ℕ × ℕ => (𝒪 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) =
          fun z => (𝒪 z).toReal * (z.2.1 : ℝ) + (s.2.1 : ℝ) * (𝒪 z).toReal := by
        ext z; push_cast; ring
      have hin : Summable
          (fun z : Bool × ℕ × ℕ => (𝒪 z).toReal * ((z.2.1 + s.2.1 : ℕ) : ℝ)) := by
        rw [hsplit]; exact hq.add ((pmf_toReal_summable _).mul_left _)
      have hm := pmfExp_map_nonneg 𝒪 (g s) (f := fun z : Unit × ℕ × ℕ => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) hin
      refine ⟨hm.1, ?_⟩
      change pmfExp (𝒪.map (g s)) _ = _
      rw [hm.2]; unfold pmfExpQueries pmfExp
      simp only [Function.comp_apply, g]
      rw [hsplit, hq.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
        pmf_toReal_tsum, mul_one]; ring
    have ht_in : ∀ s : Unit × ℕ × ℕ,
        Summable (fun z => (f s z).toReal * (z.2.2 : ℝ)) ∧
        pmfExp (f s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + pmfExpSteps 𝒪 := fun s => by
      have hsplit :
          (fun z : Bool × ℕ × ℕ => (𝒪 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) =
          fun z => (𝒪 z).toReal * (z.2.2 : ℝ) + (s.2.2 : ℝ) * (𝒪 z).toReal := by
        ext z; push_cast; ring
      have hin : Summable
          (fun z : Bool × ℕ × ℕ => (𝒪 z).toReal * ((z.2.2 + s.2.2 : ℕ) : ℝ)) := by
        rw [hsplit]; exact ht.add ((pmf_toReal_summable _).mul_left _)
      have hm := pmfExp_map_nonneg 𝒪 (g s) (f := fun z : Unit × ℕ × ℕ => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) hin
      refine ⟨hm.1, ?_⟩
      change pmfExp (𝒪.map (g s)) _ = _
      rw [hm.2]; unfold pmfExpSteps pmfExp
      simp only [Function.comp_apply, g]
      rw [hsplit, ht.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
        pmf_toReal_tsum, mul_one]; ring
    have hq_split :
        (fun s : Unit × ℕ × ℕ => (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries 𝒪)) =
        fun s => (ν s).toReal * (s.2.1 : ℝ) + pmfExpQueries 𝒪 * (ν s).toReal := by
      ext s; ring
    have ht_split :
        (fun s : Unit × ℕ × ℕ => (ν s).toReal * ((s.2.2 : ℝ) + pmfExpSteps 𝒪)) =
        fun s => (ν s).toReal * (s.2.2 : ℝ) + pmfExpSteps 𝒪 * (ν s).toReal := by
      ext s; ring
    have hq_s := pmfExp_bind_nonneg ν f (h := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun s => (hq_in s).1)
      (by
        simp_rw [(hq_in _).2]; rw [hq_split]
        exact hqk_s.add ((pmf_toReal_summable _).mul_left _))
    have ht_s := pmfExp_bind_nonneg ν f (h := fun z => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun s => (ht_in s).1)
      (by
        simp_rw [(ht_in _).2]; rw [ht_split]
        exact htk_s.add ((pmf_toReal_summable _).mul_left _))
    rw [hdef]
    refine ⟨hq_s.1, ?_, ht_s.1, ?_⟩
    · change pmfExp (ν.bind f) _ = _
      rw [hq_s.2]; simp_rw [(hq_in _).2]; unfold pmfExp
      rw [hq_split, hqk_s.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
        pmf_toReal_tsum, mul_one]
      change pmfExpQueries ν + pmfExpQueries 𝒪 = _; rw [hqk]; push_cast; ring
    · change pmfExp (ν.bind f) _ = _
      rw [ht_s.2]; simp_rw [(ht_in _).2]; unfold pmfExp
      rw [ht_split, htk_s.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left,
        pmf_toReal_tsum, mul_one]
      change pmfExpSteps ν + pmfExpSteps 𝒪 = _; rw [htk]; push_cast; ring

/-- Cost-tracked wrapper around Algorithm 6 (`ReciprocalTest`, Lemma 19):
returns `true` with exact probability `1 / (2 B)` (`reciprocalTestPMF`) and charges
expected oracle calls `≤ 3 / B` (from `reciprocalTest_correctness_and_calls`) plus `O(1)`
overhead steps. -/
@[expose] noncomputable def reciprocalTestCosted (𝒪 : CostedPMF Bool) : CostedPMF Bool :=
  let B := pmfProb 𝒪 (fun z => z.1 = false)
  if hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ B then
    have hB1 : B ≤ 1 := pmfProb_le_one 𝒪 _
    let c : ℝ := max 0 (reciprocalTestExpectedCalls B)
    let m : ℕ := Nat.floor c
    let frac : ℝ := c - (m : ℝ)
    have hfrac1 : frac ≤ 1 := by
      have := Nat.lt_floor_add_one c; dsimp [frac]; linarith
    let pFrac : ℝ≥0∞ := ENNReal.ofReal frac
    let bernPMF : PMF Bool :=
      PMF.ofFintype (fun b : Bool => cond b pFrac (1 - pFrac)) (by
        rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        exact add_tsub_cancel_of_le
          (by simpa only [pFrac, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfrac1))
    let callPMF : PMF ℕ := bernPMF.map (fun b => if b then m + 1 else m)
    (reciprocalTestPMF B hBlo hB1).bind fun acc =>
      callPMF.bind fun n =>
        (repeatOracleCost 𝒪 n).map fun z => (acc, z.2.1, z.2.2 + 10)
  else
    costPure false

/-- Exact correctness and expected cost bounds for `reciprocalTestCosted` (lifting Lemma 19). -/
theorem reciprocalTestCosted_spec (𝒪 : CostedPMF Bool)
    (hBlo : Real.exp (-(3 / 10 : ℝ)) ≤ pmfProb 𝒪 (fun z => z.1 = false))
    (hq : Summable (fun z => (𝒪 z).toReal * (z.2.1 : ℝ)))
    (ht : Summable (fun z => (𝒪 z).toReal * (z.2.2 : ℝ))) :
    let B := pmfProb 𝒪 (fun z => z.1 = false)
    pmfProb (reciprocalTestCosted 𝒪) (fun z => z.1 = true) = 1 / (2 * B) ∧
    Summable (fun z => (reciprocalTestCosted 𝒪 z).toReal * (z.2.1 : ℝ)) ∧
    pmfExpQueries (reciprocalTestCosted 𝒪) ≤ (3 / B) * pmfExpQueries 𝒪 ∧
    Summable (fun z => (reciprocalTestCosted 𝒪 z).toReal * (z.2.2 : ℝ)) ∧
    pmfExpSteps (reciprocalTestCosted 𝒪) ≤ (3 / B) * pmfExpSteps 𝒪 + 10 := by
  intro B
  have hB1 : B ≤ 1 := pmfProb_le_one 𝒪 _
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hBlo
  have hL19 := reciprocalTest_correctness_and_calls hBlo hB1
  set c : ℝ := max 0 (reciprocalTestExpectedCalls B)
  have hc_le : c ≤ 3 / B := max_le (by positivity) hL19.2
  set m : ℕ := Nat.floor c
  set frac : ℝ := c - (m : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le (le_max_left _ _))
  have hfrac1 : frac ≤ 1 := by have := Nat.lt_floor_add_one c; dsimp [frac]; linarith
  let pFrac : ℝ≥0∞ := ENNReal.ofReal frac
  let bernPMF : PMF Bool :=
    PMF.ofFintype (fun b : Bool => cond b pFrac (1 - pFrac)) (by
      rw [Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]
      exact add_tsub_cancel_of_le
        (by simpa only [pFrac, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfrac1))
  let callPMF : PMF ℕ := bernPMF.map (fun b => if b then m + 1 else m)
  have hcall_exp : pmfExp callPMF (fun n => (n : ℝ)) = c := by
    rw [(pmfExp_map_nonneg bernPMF (fun b : Bool => if b then m + 1 else m)
      (f := fun n => (n : ℝ)) (fun _ => Nat.cast_nonneg _) Summable.of_finite).2]
    unfold pmfExp; rw [tsum_fintype, Fintype.sum_bool]
    simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true, bernPMF, PMF.ofFintype_apply,
      Bool.cond_true, Bool.cond_false]
    have h1 : pFrac.toReal = frac := ENNReal.toReal_ofReal hfrac0
    have h2 : (1 - pFrac).toReal = 1 - frac := by
      rw [ENNReal.toReal_sub_of_le
        (by simpa only [pFrac, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfrac1)
        ENNReal.one_ne_top, ENNReal.toReal_one, h1]
    rw [h1, h2]; push_cast; dsimp [frac]; ring
  have hcall_zero : ∀ n : ℕ, n ∉ ({m, m + 1} : Finset ℕ) → callPMF n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [callPMF, PMF.map_apply]
    rw [tsum_bool]
    simp [hn.1, hn.2]
  have hcall_summ : ∀ g : ℕ → ℝ, Summable (fun n => (callPMF n).toReal * g n) := fun g =>
    summable_of_ne_finset_zero (s := {m, m + 1}) fun n hn => by simp [hcall_zero n hn]
  let liftCost : Bool → Unit × ℕ × ℕ → Bool × ℕ × ℕ :=
    fun acc z => (acc, z.2.1, z.2.2 + 10)
  let innerPMF : Bool → CostedPMF Bool :=
    fun acc => callPMF.bind fun n => (repeatOracleCost 𝒪 n).map (liftCost acc)
  have hdef : reciprocalTestCosted 𝒪 = (reciprocalTestPMF B hBlo hB1).bind innerPMF := by
    unfold reciprocalTestCosted; simp only [hBlo, ↓reduceDIte]; rfl
  -- Inner bind over `callPMF` for fixed `acc : Bool`.
  have hinner : ∀ acc : Bool,
      pmfProb (innerPMF acc) (fun z => z.1 = true) = (if acc = true then 1 else 0) ∧
      Summable (fun z => (innerPMF acc z).toReal * (z.2.1 : ℝ)) ∧
      pmfExpQueries (innerPMF acc) = c * pmfExpQueries 𝒪 ∧
      Summable (fun z => (innerPMF acc z).toReal * (z.2.2 : ℝ)) ∧
      pmfExpSteps (innerPMF acc) = c * pmfExpSteps 𝒪 + 10 := by
    intro acc
    have hp_m : ∀ n : ℕ,
        Summable (fun z => ((repeatOracleCost 𝒪 n).map (liftCost acc) z).toReal *
          (if z.1 = true then (1 : ℝ) else 0)) ∧
        pmfExp ((repeatOracleCost 𝒪 n).map (liftCost acc))
          (fun z => if z.1 = true then (1 : ℝ) else 0) =
          if acc = true then 1 else 0 := fun n => by
      have hm := pmfExp_map_nonneg (repeatOracleCost 𝒪 n) (liftCost acc)
        (f := fun z => if z.1 = true then (1 : ℝ) else 0)
        (fun _ => by split_ifs <;> norm_num)
        (Summable.of_nonneg_of_le (fun _ => by dsimp only [liftCost]; split_ifs <;> positivity)
          (fun x => by
            dsimp only [liftCost]
            have := pmf_toReal_nonneg (repeatOracleCost 𝒪 n) x; split_ifs <;> linarith)
          (pmf_toReal_summable _))
      refine ⟨hm.1, ?_⟩
      rw [hm.2]; unfold pmfExp
      simp only [Function.comp_apply, liftCost]
      cases acc <;> simp [pmf_toReal_tsum]
    have hq_m : ∀ n : ℕ,
        Summable (fun z =>
          ((repeatOracleCost 𝒪 n).map (liftCost acc) z).toReal * (z.2.1 : ℝ)) ∧
        pmfExp ((repeatOracleCost 𝒪 n).map (liftCost acc)) (fun z => (z.2.1 : ℝ)) =
          (n : ℝ) * pmfExpQueries 𝒪 := fun n => by
      have hre := repeatOracleCost_exp 𝒪 hq ht n
      have hm := pmfExp_map_nonneg (repeatOracleCost 𝒪 n) (liftCost acc)
        (f := fun z : Bool × ℕ × ℕ => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _) hre.1
      exact ⟨hm.1, by rw [hm.2]; exact hre.2.1⟩
    have ht_m : ∀ n : ℕ,
        Summable (fun z =>
          ((repeatOracleCost 𝒪 n).map (liftCost acc) z).toReal * (z.2.2 : ℝ)) ∧
        pmfExp ((repeatOracleCost 𝒪 n).map (liftCost acc)) (fun z => (z.2.2 : ℝ)) =
          (n : ℝ) * pmfExpSteps 𝒪 + 10 := fun n => by
      have hre := repeatOracleCost_exp 𝒪 hq ht n
      have hsplit : (fun z : Unit × ℕ × ℕ =>
            (repeatOracleCost 𝒪 n z).toReal * ((z.2.2 + 10 : ℕ) : ℝ)) =
          fun z => (repeatOracleCost 𝒪 n z).toReal * (z.2.2 : ℝ) +
            10 * (repeatOracleCost 𝒪 n z).toReal := by ext z; push_cast; ring
      have hin : Summable (fun z : Unit × ℕ × ℕ =>
          (repeatOracleCost 𝒪 n z).toReal * ((z.2.2 + 10 : ℕ) : ℝ)) := by
        rw [hsplit]; exact hre.2.2.1.add ((pmf_toReal_summable _).mul_left 10)
      have hm := pmfExp_map_nonneg (repeatOracleCost 𝒪 n) (liftCost acc)
        (f := fun z : Bool × ℕ × ℕ => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hin
      refine ⟨hm.1, ?_⟩
      rw [hm.2]; unfold pmfExp
      simp only [Function.comp_apply, liftCost]
      rw [hsplit, hre.2.2.1.tsum_add ((pmf_toReal_summable _).mul_left 10),
        tsum_mul_left, pmf_toReal_tsum, mul_one]
      exact congrArg (· + 10) hre.2.2.2
    have hp := pmfExp_bind_nonneg callPMF (fun n => (repeatOracleCost 𝒪 n).map (liftCost acc))
      (h := fun z => if z.1 = true then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
      (fun n => (hp_m n).1) (hcall_summ _)
    have hq_b := pmfExp_bind_nonneg callPMF (fun n => (repeatOracleCost 𝒪 n).map (liftCost acc))
      (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun n => (hq_m n).1) (hcall_summ _)
    have ht_b := pmfExp_bind_nonneg callPMF (fun n => (repeatOracleCost 𝒪 n).map (liftCost acc))
      (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun n => (ht_m n).1) (hcall_summ _)
    refine ⟨?_, hq_b.1, ?_, ht_b.1, ?_⟩
    · rw [pmfProb_eq_pmfExp]; dsimp only [innerPMF]; rw [hp.2]
      simp_rw [(hp_m _).2]; unfold pmfExp; cases acc <;> simp [pmf_toReal_tsum]
    · change pmfExp (callPMF.bind fun n => (repeatOracleCost 𝒪 n).map (liftCost acc)) _ = _
      rw [hq_b.2]; simp_rw [(hq_m _).2]; unfold pmfExp
      have hmul : (fun n => (callPMF n).toReal * ((n : ℝ) * pmfExpQueries 𝒪)) =
          fun n => ((callPMF n).toReal * (n : ℝ)) * pmfExpQueries 𝒪 := by ext n; ring
      rw [hmul, tsum_mul_right]; exact congrArg (· * pmfExpQueries 𝒪) hcall_exp
    · change pmfExp (callPMF.bind fun n => (repeatOracleCost 𝒪 n).map (liftCost acc)) _ = _
      rw [ht_b.2]; simp_rw [(ht_m _).2]; unfold pmfExp
      have hadd : (fun n => (callPMF n).toReal * ((n : ℝ) * pmfExpSteps 𝒪 + 10)) =
          fun n => ((callPMF n).toReal * (n : ℝ)) * pmfExpSteps 𝒪 +
            10 * (callPMF n).toReal := by ext n; ring
      rw [hadd, ((hcall_summ _).mul_right _).tsum_add ((pmf_toReal_summable _).mul_left 10),
        tsum_mul_right, tsum_mul_left, pmf_toReal_tsum, mul_one]
      exact congrArg (· * pmfExpSteps 𝒪 + 10) hcall_exp
  -- Outer bind over `reciprocalTestPMF B hBlo hB1` (finite type `Bool`).
  rw [hdef]
  have hp_out := pmfExp_bind_nonneg (reciprocalTestPMF B hBlo hB1) innerPMF
    (h := fun z => if z.1 = true then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
    (fun acc => Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun x => by have := pmf_toReal_nonneg (innerPMF acc) x; split_ifs <;> linarith)
      (pmf_toReal_summable _))
    Summable.of_finite
  have hq_out := pmfExp_bind_nonneg (reciprocalTestPMF B hBlo hB1) innerPMF
    (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun acc => (hinner acc).2.1) Summable.of_finite
  have ht_out := pmfExp_bind_nonneg (reciprocalTestPMF B hBlo hB1) innerPMF
    (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun acc => (hinner acc).2.2.2.1) Summable.of_finite
  refine ⟨?_, hq_out.1, ?_, ht_out.1, ?_⟩
  · rw [pmfProb_eq_pmfExp, hp_out.2]
    simp_rw [show ∀ acc, pmfExp (innerPMF acc)
        (fun z => if z.1 = true then (1 : ℝ) else 0) = if acc = true then 1 else 0 from
      fun acc => by rw [← pmfProb_eq_pmfExp]; exact (hinner acc).1]
    unfold pmfExp; rw [tsum_fintype, Fintype.sum_bool]
    simp [reciprocalTestPMF_true B hBlo hB1]
  · change pmfExp ((reciprocalTestPMF B hBlo hB1).bind innerPMF) _ ≤ _
    rw [hq_out.2]
    simp_rw [show ∀ acc, pmfExp (innerPMF acc) (fun z => (z.2.1 : ℝ)) =
        c * pmfExpQueries 𝒪 from fun acc => (hinner acc).2.2.1]
    unfold pmfExp; rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
    exact mul_le_mul_of_nonneg_right hc_le (tsum_nonneg fun _ => by positivity)
  · change pmfExp ((reciprocalTestPMF B hBlo hB1).bind innerPMF) _ ≤ _
    rw [ht_out.2]
    simp_rw [show ∀ acc, pmfExp (innerPMF acc) (fun z => (z.2.2 : ℝ)) =
        c * pmfExpSteps 𝒪 + 10 from fun acc => (hinner acc).2.2.2.2]
    unfold pmfExp; rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
    have hnn : 0 ≤ pmfExpSteps 𝒪 := tsum_nonneg fun _ => by positivity
    linarith [mul_le_mul_of_nonneg_right hc_le hnn]

end CostedOracles

end Papers.arxiv_2608_08616
