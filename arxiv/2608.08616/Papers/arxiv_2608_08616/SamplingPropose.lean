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

public import Papers.arxiv_2608_08616.ProposeStage

import Papers.arxiv_2608_08616.UpdatePassCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Weighted 2-Tree Proposals (Algorithm 5 `Propose` & Lemma 6.3)

This module formalizes **Algorithm 5** (`Propose`, `alg:samp-propose`) and **Lemma 6.3**
(`lem:samp-tree-law`, Eq. 39) of Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and
Can Zhou, "A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`), building on
`Papers.arxiv_2608_08616.ProposeStage`:

1. **Numerical recurrence combinators**: combine Stage 1 and Stages 2–3 expected query/step bounds
   under **Condition 1.1** (`cond:sym-counting-LLL`) to close the induction at `200` oracle queries
   and `1000 * (k + 1) * (D + 1)^2` time steps.
2. **Stage 1 collapse, cancellation, and reachability**: finite-support summation collapse for
   `initialPropPMF`, Stage 1/2 factor cancellation (`initialPropPMF_cancel`), and the Stage 3
   reachability bound `(p * H)^{|T|}` (`initialPropPMF_reach_le`, via **Lemma 6.1**
   `lem:distributional-2-tree-expansion`).
3. **Stage 1 expected costs and quadratic tree-series bound**: expected query/step bounds for
   `initialPropPMF` (via **Eq. 40** `biased_selectedTreeSize_moments`) and the quadratic series
   bound `∑_T |T|^2 (p H)^{|T|} ≤ 24 p` (via **Lemma 5.5** `lem:rooted-tree-coefficients` and
   `sum_sq_mul_half_pow_Icc_le`).
4. **Stage 1–3 bind decomposition and main theorem**: `proposePMF` (**Algorithm 5**) and
   `proposePMF_correctness_and_efficiency` (**Lemma 6.3**, returning `ProposeLawSpec`).
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Numerical Recurrence Combinators (Section 6.3.1, Proof of Lemma 6.3) -/

section NumericCombinators

private lemma propose_branch_ratio_le {p : ℝ} {D : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D) :
    2 * p * ((D : ℝ) + 1) ^ 2 / (1 - 2 * p * (D : ℝ) ^ 2) ≤
      2 * (1 / 10.87) / (81 / 100) := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  obtain ⟨hpΓ, _, _, _, _⟩ := lemma17_constants hp0 hD hlll
  rw [← hΓ_def] at hpΓ
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1m2pD2 : (81 / 100 : ℝ) < 1 - 2 * p * (D : ℝ) ^ 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ Γ := by rw [hΓ_def]; nlinarith
    have hle : p * (D : ℝ) ^ 2 ≤ p * Γ := mul_le_mul_of_nonneg_left hD2 hp0
    linarith
  have h1 : 2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2) ≤
      2 * (1 / 10.87) / (1 - 2 * p * (D : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1m2pD2.le)

private lemma propose_rec_coeff_le {p : ℝ} {D : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
      (7 / 5) * p * Γ * H ≤ 97 / 100 := by
  intro Γ H
  have hΓ_def : Γ = ((D : ℝ) + 1) ^ 2 := rfl
  have hH_def : H = (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) := rfl
  obtain ⟨_, hp_lt, _, _, hbranch⟩ := lemma17_constants hp0 hD hlll
  rw [← hΓ_def, ← hH_def] at hbranch
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ_def]; exact sq_nonneg _
  have h1 : (7 / 5) * p * Γ * H ≤ (1 + 2.4 * p) * ((7 / 5) * p * Γ * H) := by
    have : 0 ≤ 2.4 * p * ((7 / 5) * p * Γ * H) := by positivity
    linarith
  have hrew : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
      (1 + 2.4 * p) * ((7 / 5) * p * Γ * H) =
      (1 + 2.4 * p) *
        (6 * p * Γ * H / (1 - 2 * p * (D : ℝ) ^ 2) + (7 / 5) * p * Γ * H) := by ring
  linarith

private lemma propose_queries_combine {p q1 q23 : ℝ} {D : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D)
    (hq1 : q1 ≤ 2 + 2 * ((D : ℝ) + 1) ^ 2 * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)))
    (hq23 : q23 ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (7 / 5) * p * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * 200) :
    q1 + q23 ≤ 200 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  have hdiv_le := propose_branch_ratio_le hp0 hD hlll
  have hcoeff := propose_rec_coeff_le hp0 hD hlll
  rw [← hΓ_def] at hdiv_le
  rw [← hΓ_def, ← hH_def] at hcoeff
  have hloc_q : 2 + 12 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) ≤ 6 := by linarith
  have hrew_loc : 2 + 2 * Γ * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) +
      (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (10 * Γ) =
      2 + 12 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) := by ring
  have hrew_rec : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * 200) +
      (7 / 5) * p * Γ * H * 200 =
      ((2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
        (7 / 5) * p * Γ * H) * 200 := by ring
  rw [mul_add] at hq23
  linarith

private lemma propose_steps_sq_term_le {p : ℝ} {D : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D) :
    let Γ : ℝ := ((D : ℝ) + 1) ^ 2
    let H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)
    (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) + (24 * p) * Γ ^ 2 ≤ 12 * Γ := by
  intro Γ H
  have hΓ_def : Γ = ((D : ℝ) + 1) ^ 2 := rfl
  have hH_def : H = (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) := rfl
  obtain ⟨hpΓ, hp_lt, hH_lt, _, _⟩ := lemma17_constants hp0 hD hlll
  rw [← hΓ_def] at hpΓ
  rw [← hH_def] at hH_lt
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ_def]; exact sq_nonneg _
  have h1 : 72 * (p * Γ) * H * (1 + 2.4 * p) ≤
      72 * (1 / 10.87) * (9 / 8) * (1 + 2.4 * (23 / 1000)) := by
    have ha : 72 * (p * Γ) ≤ 72 * (1 / 10.87) := by linarith
    have hb : H * (1 + 2.4 * p) ≤ (9 / 8) * (1 + 2.4 * (23 / 1000)) :=
      mul_le_mul hH_lt.le (by linarith) (by linarith) (by norm_num)
    have hnn : 0 ≤ H * (1 + 2.4 * p) := mul_nonneg hH_pos.le (by linarith)
    calc 72 * (p * Γ) * H * (1 + 2.4 * p)
        = (72 * (p * Γ)) * (H * (1 + 2.4 * p)) := by ring
      _ ≤ (72 * (1 / 10.87)) * ((9 / 8) * (1 + 2.4 * (23 / 1000))) :=
          mul_le_mul ha hb hnn (by norm_num)
      _ = _ := by ring
  have hcoeff : 72 * (p * Γ) * H * (1 + 2.4 * p) + 24 * (p * Γ) ≤ 12 := by linarith
  have heq : (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) + (24 * p) * Γ ^ 2 =
      (72 * (p * Γ) * H * (1 + 2.4 * p) + 24 * (p * Γ)) * Γ := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hcoeff hΓ0

private lemma propose_steps_combine {p t1 t23 : ℝ} {D k : ℕ}
    (hp0 : 0 ≤ p) (hD : 1 ≤ D) (hlll : CountingLLLCondition p D)
    (ht1 : t1 ≤ 5 * ((k : ℝ) + 1) +
      10 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)))
    (ht23 : t23 ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
        (37 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      (24 * p) * (3 * (((D : ℝ) + 1) ^ 2) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (1 + 2.4 * p)) +
      (7 / 5) * p * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1) +
      (24 * p) * (((D : ℝ) + 1) ^ 2) ^ 2) :
    t1 + t23 ≤ 1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  set T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ with hTb_def
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hΓ_ge : (4 : ℝ) ≤ Γ := by rw [hΓ_def]; nlinarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hTb0 : 0 ≤ T_bound := by rw [hTb_def]; positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv_le := propose_branch_ratio_le hp0 hD hlll
  have hcoeff := propose_rec_coeff_le hp0 hD hlll
  have hsq_term := propose_steps_sq_term_le hp0 hD hlll
  rw [← hΓ_def] at hdiv_le
  rw [← hΓ_def, ← hH_def] at hcoeff hsq_term
  have hrec_t :
      (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
      (7 / 5) * p * Γ * H * (T_bound + 1) ≤ (97 / 100 : ℝ) * (T_bound + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ T_bound + 1 by linarith)
    have hfac :
        ((2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p)) +
          (7 / 5) * p * Γ * H) * (T_bound + 1) =
        (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
          (7 / 5) * p * Γ * H * (T_bound + 1) := by ring
    linarith
  have hS1_small :
      5 * ((k : ℝ) + 1) + 10 * ((k : ℝ) + 1) * Γ * (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) ≤
      3 * ((k : ℝ) + 1) * Γ := by
    have h2 : 5 + 10 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) ≤ 3 * Γ := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)
    convert hmul using 1 <;> ring
  have h37_small : (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (37 * ((k : ℝ) + 1) * Γ) ≤
      9 * ((k : ℝ) + 1) := by
    have h2 : 37 * (2 * p * Γ / (1 - 2 * p * (D : ℝ) ^ 2)) ≤ 9 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)
    convert hmul using 1 <;> ring
  have hk4 := mul_le_mul_of_nonneg_left hΓ_ge (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)
  have hkΓ : Γ ≤ ((k : ℝ) + 1) * Γ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 hΓ0
  rw [mul_add] at ht23
  linarith

end NumericCombinators

/-! ### 2. Stage 1 Collapse, Cancellation, and Reachability Bounds -/

section Stage1Analysis

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

private lemma initialPropPMF_cancel (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) *
      ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b))) =
      uniformProb (treeEvent Φ 𝒟 c₀ T) := by
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL_D.p_nonneg hD hLLL_D.lll
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hR_sub : canonicalRejected Φ 𝒟 c₀ T ⊆ 𝒟 :=
    (canonicalTreeState_spec Φ (hT_sub hc₀T) hc₀T).rejected_sub
  rw [initialPropPMF_prob_some Φ hT]
  have h1 : (∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) *
      (∏ c ∈ T, (1 + Φ.violProb c) / 2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun c _ => ?_
    have hpc0 : 0 ≤ Φ.violProb c := uniformProb_nonneg _
    have h1p : 1 + Φ.violProb c ≠ 0 := by linarith
    field_simp [h1p]
  have h2 : (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
      (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun b hb => ?_
    have hpb0 : 0 ≤ Φ.violProb b := uniformProb_nonneg _
    have h1p : 1 + Φ.violProb b ≠ 0 := by linarith
    have h1mp : 1 - Φ.violProb b ≠ 0 := by linarith [hLLL_D.violProb_le b (hR_sub hb), hp_lt]
    field_simp [h1p, h1mp]
  calc _ = uniformProb (treeEvent Φ 𝒟 c₀ T) *
        ((∏ c ∈ T, (2 : ℝ) / (1 + Φ.violProb c)) * (∏ c ∈ T, (1 + Φ.violProb c) / 2)) *
        ((∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 - Φ.violProb b) / (1 + Φ.violProb b)) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b))) := by
        ring
    _ = uniformProb (treeEvent Φ 𝒟 c₀ T) := by rw [h1, h2, mul_one, mul_one]

omit [Finite C] in
private lemma uniformProb_treeEvent_le_pow (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ p ^ T.card := by
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, _, hT_tree⟩
  have h1 : uniformProb (treeEvent Φ 𝒟 c₀ T) ≤ uniformProb (Φ.allViolSet T) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by positivity)
  rw [uniformProb_allViolSet_of_indep Φ hT_sub hT_tree.indep] at h1
  exact h1.trans (by
    calc ∏ c ∈ T, Φ.violProb c
        ≤ ∏ _c ∈ T, p :=
          Finset.prod_le_prod₀ (fun _ _ => uniformProb_nonneg _)
            (fun c hc => hLLL_D.violProb_le c (hT_sub hc))
      _ = p ^ T.card := by simp only [Finset.prod_const])

omit [Finite C] in
private lemma one_sub_marginal_mul_one_sub_even_ge [Finite C] (Φ : CSPFormula V Q C)
    {𝒟ᵢ : Finset C} {dᵢ : C} {p : ℝ} {D : ℕ}
    (hLLL_i : Φ.SatisfiesCountingLLL 𝒟ᵢ p D) (hD : 1 ≤ D) (hdᵢ : dᵢ ∈ 𝒟ᵢ) :
    1 - 1.2 * p ≤
      (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
        (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) := by
  have hpos : ∀ ℰ ⊆ 𝒟ᵢ, 0 < Φ.partitionFun ℰ := fun ℰ hℰ =>
    Φ.partitionFun_pos_of_countingLLL (hLLL_i.mono hℰ)
  have hwb := sum_treeWeight_bounds Φ hLLL_i hD (c₀ := dᵢ)
  have hbal := sum_odd_sub_even_treeWeight Φ hdᵢ hpos
  have hWev0 : 0 ≤ ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
      treeWeight Φ 𝒟ᵢ dᵢ S :=
    Finset.sum_nonneg fun S hS =>
      (treeWeight_le_pow Φ hLLL_i hD (Finset.mem_filter.mp hS).1).1
  have hr0 : 0 ≤ Φ.marginalViolProb 𝒟ᵢ dᵢ := (Φ.marginalViolProb_bounds hLLL_i hdᵢ).1
  have hmul0 : 0 ≤ (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card),
      treeWeight Φ 𝒟ᵢ dᵢ S) * Φ.marginalViolProb 𝒟ᵢ dᵢ := mul_nonneg hWev0 hr0
  have hid : (1 - Φ.marginalViolProb 𝒟ᵢ dᵢ) *
      (1 - ∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) =
      1 - (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Odd S.card), treeWeight Φ 𝒟ᵢ dᵢ S) +
        (∑ S ∈ (Φ.twoTrees 𝒟ᵢ dᵢ).filter (fun S => Even S.card), treeWeight Φ 𝒟ᵢ dᵢ S) *
          Φ.marginalViolProb 𝒟ᵢ dᵢ := by
    linarith [hbal]
  linarith [hwb.odd_le]

omit [Finite C] in
private lemma initialPropPMF_reach_prod_le [Finite C] (Φ : CSPFormula V Q C) {𝒟 T : Finset C}
    {c₀ : C} {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    (0 ≤ ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
        ((1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
         (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))⁻¹) ∧
    (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
        ((1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
         (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))⁻¹ ≤
      ((1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card) := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL_D.p_nonneg hD hLLL_D.lll
  rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_eq : H = ((1 - 1.2 * p) ^ ((D + 1) ^ 2))⁻¹ := by
    rw [hH_def, zpow_neg, show ((D : ℤ) + 1) ^ 2 = (((D + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hfac_ge : ∀ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
      1 - 1.2 * p ≤
        (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
          ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
        (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
          treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S) := fun i =>
    one_sub_marginal_mul_one_sub_even_ge Φ
      (hLLL_D.mono ((nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)))
      hD (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i)
  have hinv_ge1 : 1 ≤ (1 - 1.2 * p)⁻¹ := by
    rw [one_le_inv₀ h1m12p]
    linarith [hLLL_D.p_nonneg]
  refine ⟨Finset.prod_nonneg fun i _ => inv_nonneg.mpr (le_trans h1m12p.le (hfac_ge i)), ?_⟩
  calc _ ≤ ∏ _i : Fin (nbrTwoList Φ 𝒟 c₀ T).length, (1 - 1.2 * p)⁻¹ :=
        Finset.prod_le_prod₀
          (fun i _ => inv_nonneg.mpr (le_trans h1m12p.le (hfac_ge i)))
          (fun i _ => inv_anti₀ h1m12p (hfac_ge i))
    _ = ((1 - 1.2 * p)⁻¹) ^ (nbrTwoList Φ 𝒟 c₀ T).length := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((1 - 1.2 * p)⁻¹) ^ ((D + 1) ^ 2 * T.card) :=
        pow_le_pow_right₀ hinv_ge1 (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)
    _ = H ^ T.card := by rw [pow_mul, hH_eq, inv_pow]

private lemma initialPropPMF_reach_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (hT : T ∈ Φ.twoTrees 𝒟 c₀) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) *
      ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
        (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
        (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
          (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹)) ≤
      (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card := by
  have hrew : pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) *
        ((∏ c ∈ T, (1 + Φ.violProb c) / 2) *
          (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b)) *
          (∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
            (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
            (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
              treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
                ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹)) =
      uniformProb (treeEvent Φ 𝒟 c₀ T) *
        ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
          ((1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
            ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)) *
           (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
            treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
              ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S))⁻¹ := by
    rw [← mul_assoc, initialPropPMF_cancel Φ hLLL_D hD hT]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (mul_inv _ _).symm
  rw [hrew]
  obtain ⟨hprod_nn, hprod_le⟩ := initialPropPMF_reach_prod_le Φ hLLL_D hD hT
  calc _ ≤ p ^ T.card * ((1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card :=
        mul_le_mul (uniformProb_treeEvent_le_pow Φ hLLL_D hT) hprod_le hprod_nn
          (pow_nonneg hLLL_D.p_nonneg _)
    _ = (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card := (mul_pow _ _ _).symm

end Stage1Analysis

/-! ### 3. Stage 1 Expected Cost Bounds and Quadratic Tree-Series Bound -/

section Stage1CostsAndSeries

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Finite C] [LinearOrder C] in
private lemma sum_card_sq_mul_pow_le [Finite C] (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        ((T.card : ℝ) ^ 2) * (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card ≤ 24 * p := by
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, hH_lt, hepD2H, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  rw [← hH_def] at hH_lt hepD2H
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hfiber : ∑ T ∈ Φ.twoTrees 𝒟 c₀, ((T.card : ℝ) ^ 2) * (p * H) ^ T.card =
      ∑ t ∈ Finset.Icc 1 𝒟.card,
        (((Φ.twoTrees 𝒟 c₀).filter (fun T => T.card = t)).card : ℝ) *
          ((t : ℝ) ^ 2 * (p * H) ^ t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 𝒟.card)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
        Finset.sum_const, nsmul_eq_mul]
    · intro T hT
      rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨c₀, hc₀T⟩, Finset.card_le_card hT_sub⟩
  rw [hfiber]
  calc _ ≤ p * H * ∑ t ∈ Finset.Icc 1 𝒟.card, ((t : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (t - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have h1 := mul_le_mul_of_nonneg_right
          (card_twoTrees_size_le_exp Φ hLLL_D.depDeg_le c₀ ht1)
          (mul_nonneg (sq_nonneg (t : ℝ)) (pow_nonneg (mul_nonneg hp0 hH_pos.le) t))
        refine h1.trans ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        simp only [Nat.add_sub_cancel]
        have heq : (Real.exp 1 * (D : ℝ) ^ 2) ^ m *
              (((m + 1 : ℕ) : ℝ) ^ 2 * (p * H) ^ (m + 1)) =
            p * H * (((m + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * p * (D : ℝ) ^ 2 * H) ^ m) := by
          rw [pow_succ', mul_pow]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) m) (sq_nonneg _))
          (mul_nonneg hp0 hH_pos.le)
    _ ≤ p * H * 12 :=
        mul_le_mul_of_nonneg_left (sum_sq_mul_half_pow_Icc_le 𝒟.card) (mul_nonneg hp0 hH_pos.le)
    _ ≤ 24 * p := by nlinarith

end Stage1CostsAndSeries

/-! ### 4. Stage 1–3 Bind Decomposition and Inductive Step Helpers -/

section Stage123Assembly

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

private lemma stage23_queries_term_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} {μ : CostedPMF (Option (Finset C))}
    (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hspec : ProposeStage23Spec Φ 𝒟 c₀ T p D k μ) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * pmfExpQueries μ ≤
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card *
        (((D : ℝ) + 1) ^ 2 * (T.card : ℝ)) * 200 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  set q₀ : ℝ := pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T)
  set P₁ : ℝ := (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
    (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b))
  set P₂ : ℝ := ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
    (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
      ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
    (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
      treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hq₀ : 0 ≤ q₀ := pmfProb_nonneg _ _
  have h1 := mul_le_mul_of_nonneg_left hspec.expQueries_le hq₀
  have hlen_le : ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) ≤ Γ * (T.card : ℝ) :=
    (Nat.cast_le (α := ℝ).mpr (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)).trans_eq
      (by rw [hΓ_def]; push_cast; rfl)
  have hr_le : q₀ * (P₁ * P₂) ≤ (p * H) ^ T.card := initialPropPMF_reach_le Φ hLLL_D hD hT
  have hterm2 := mul_le_mul_of_nonneg_right
    (mul_le_mul hr_le hlen_le (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (show (0 : ℝ) ≤ 200 by norm_num)
  have hfac : q₀ * (P₁ * ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * P₂ * 200) =
      (q₀ * (P₁ * P₂)) * ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * 200 := by ring
  rw [← hΓ_def, ← hH_def, mul_add, hfac] at h1
  linarith [h1, hterm2, mul_assoc q₀ (T.card : ℝ) (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200)]

private lemma stage23_steps_term_le (Φ : CSPFormula V Q C) {𝒟 T : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} {μ : CostedPMF (Option (Finset C))}
    (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hT : T ∈ Φ.twoTrees 𝒟 c₀)
    (hspec : ProposeStage23Spec Φ 𝒟 c₀ T p D k μ) :
    pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * pmfExpSteps μ ≤
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) *
        (37 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * ((T.card : ℝ) ^ 2) *
        (3 * (((D : ℝ) + 1) ^ 2) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p)) +
      (T.card : ℝ) * (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card *
        (((D : ℝ) + 1) ^ 2 * (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      ((T.card : ℝ) ^ 2) * (p * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ)) ^ T.card *
        (((D : ℝ) + 1) ^ 2) ^ 2 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  set T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ with hTb_def
  set q₀ : ℝ := pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T)
  set P₁ : ℝ := (∏ c ∈ T, (1 + Φ.violProb c) / 2) *
    (∏ b ∈ canonicalRejected Φ 𝒟 c₀ T, (1 + Φ.violProb b) / (1 - Φ.violProb b))
  set P₂ : ℝ := ∏ i : Fin (nbrTwoList Φ 𝒟 c₀ T).length,
    (1 - Φ.marginalViolProb (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
      ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2))⁻¹ *
    (1 - ∑ S ∈ (Φ.twoTrees (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)).filter (fun S => Even S.card),
      treeWeight Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1))
        ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) S)⁻¹
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ_def]; exact sq_nonneg _
  have hTb0 : 0 ≤ T_bound := by rw [hTb_def]; positivity
  have hq₀ : 0 ≤ q₀ := pmfProb_nonneg _ _
  have h1 := mul_le_mul_of_nonneg_left hspec.expSteps_le hq₀
  have hlen_le : ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) ≤ Γ * (T.card : ℝ) :=
    (Nat.cast_le (α := ℝ).mpr (nbrTwoList_length_le Φ hLLL_D.depDeg_le hT)).trans_eq
      (by rw [hΓ_def]; push_cast; rfl)
  have hr_le : q₀ * (P₁ * P₂) ≤ (p * H) ^ T.card := initialPropPMF_reach_le Φ hLLL_D hD hT
  have hterm2 := mul_le_mul_of_nonneg_right
    (mul_le_mul hr_le hlen_le (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    (show (0 : ℝ) ≤ T_bound + Γ * (T.card : ℝ) + 1 by positivity)
  have hfac : q₀ * (P₁ * ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * P₂ *
        (T_bound + Γ * (T.card : ℝ) + 1)) =
      (q₀ * (P₁ * P₂)) * ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) *
        (T_bound + Γ * (T.card : ℝ) + 1) := by ring
  have hexp1 : q₀ * ((T.card : ℝ) *
        (37 * ((k : ℝ) + 1) * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + Γ * (T.card : ℝ) + 1))) =
      q₀ * (T.card : ℝ) * (37 * ((k : ℝ) + 1) * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
      q₀ * ((T.card : ℝ) ^ 2) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) := by ring
  have hexp2 : (p * H) ^ T.card * (Γ * (T.card : ℝ)) * (T_bound + Γ * (T.card : ℝ) + 1) =
      (T.card : ℝ) * (p * H) ^ T.card * (Γ * (T_bound + 1)) +
      ((T.card : ℝ) ^ 2) * (p * H) ^ T.card * Γ ^ 2 := by ring
  rw [← hΓ_def, ← hH_def, ← hTb_def, mul_add, hexp1, hfac] at h1
  rw [hexp2] at hterm2
  linarith

private lemma propose_prob_some_of_stage23 (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (K : Option (Finset C) → CostedPMF (Option (Finset C))) (hK_none : K none = costPure none)
    (hKT : ∀ T ∈ Φ.twoTrees 𝒟 c₀, ProposeStage23Spec Φ 𝒟 c₀ T p D k (K (some T)))
    (T' : Finset C) :
    pmfProb (costBind (initialPropPMF Φ 𝒟 c₀) K) (fun s => s.val = some T') =
      if T' ∈ Φ.twoTrees 𝒟 c₀ then treeWeight Φ 𝒟 c₀ T' else 0 := by
  let := Fintype.ofFinite C
  have hn : pmfProb (K none) (fun s => s.val = some T') = 0 := by
    rw [hK_none, pmfProb_costPure]
    simp
  rw [pmfProb_costBind (P := fun o => o = some T'), initialPropPMF,
    (biasedTapeSpec Φ).collapse hc₀ (fun o => pmfProb (K o) (fun s => s.val = some T')) hn]
  by_cases hT' : T' ∈ Φ.twoTrees 𝒟 c₀
  · simp only [hT', ↓reduceIte]
    rw [Finset.sum_eq_single T']
    · rw [(hKT T' hT').prob_some T']
      simp only [↓reduceIte]
      erw [← mul_assoc, initialPropPMF_cancel Φ hLLL_D hD hT']
      rfl
    · intro T hT hne
      rw [(hKT T hT).prob_some T']
      simp only [Ne.symm hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd hT' h
  · simp only [hT', ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hne : T' ≠ T := fun hEq => hT' (hEq ▸ hT)
    rw [(hKT T hT).prob_some T']
    simp only [hne, ↓reduceIte, mul_zero]

private lemma propose_stage23_queries_sum_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (K : Option (Finset C) → CostedPMF (Option (Finset C)))
    (hKT : ∀ T ∈ Φ.twoTrees 𝒟 c₀, ProposeStage23Spec Φ 𝒟 c₀ T p D k (K (some T))) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) *
          pmfExpQueries (K (some T)) ≤
      (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
        (10 * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) * 200) +
      (7 / 5) * p * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * 200 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ_def]; exact sq_nonneg _
  let := Fintype.ofFinite C
  have hET_mom := biased_selectedTreeSize_moments Φ hc₀ hLLL_D hD
  calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) *
              (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
            (p * H) ^ T.card * (Γ * (T.card : ℝ)) * 200) :=
        Finset.sum_le_sum fun T hT => stage23_queries_term_le Φ hLLL_D hD hT (hKT T hT)
    _ = (∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ)) *
          (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
        (Γ * 200) * ∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun T _ => by ring
    _ ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) * (10 * Γ + 3 * Γ * H * (1 + 2.4 * p) * 200) +
        (Γ * 200) * ((7 / 5) * p * H) :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (((biasedTapeSpec Φ).sum_le_exp hc₀ (fun m => (m : ℝ))
              Nat.cast_nonneg).trans hET_mom.first_le) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_card_mul_pow_le Φ hLLL_D hD) (by positivity))
    _ = _ := by ring

private lemma propose_stage23_steps_sum_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    {p : ℝ} {D k : ℕ} (hc₀ : c₀ ∈ 𝒟) (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D)
    (K : Option (Finset C) → CostedPMF (Option (Finset C)))
    (hKT : ∀ T ∈ Φ.twoTrees 𝒟 c₀, ProposeStage23Spec Φ 𝒟 c₀ T p D k (K (some T))) :
    ∑ T ∈ Φ.twoTrees 𝒟 c₀,
        pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) *
          pmfExpSteps (K (some T)) ≤
      (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
        (37 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 +
          3 * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) * (1 + 2.4 * p) *
            (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1)) +
      (24 * p) * (3 * (((D : ℝ) + 1) ^ 2) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (1 + 2.4 * p)) +
      (7 / 5) * p * ((D : ℝ) + 1) ^ 2 * (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) *
        (1000 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 + 1) +
      (24 * p) * (((D : ℝ) + 1) ^ 2) ^ 2 := by
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  set T_bound : ℝ := 1000 * ((k : ℝ) + 1) * Γ with hTb_def
  have hp0 : 0 ≤ p := hLLL_D.p_nonneg
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hp0 hD hLLL_D.lll
  have h1m12p : 0 < 1 - 1.2 * p := by linarith
  have hH_pos : 0 < H := by rw [hH_def, zpow_neg]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ_def]; exact sq_nonneg _
  have hTb0 : 0 ≤ T_bound := by rw [hTb_def]; positivity
  let := Fintype.ofFinite C
  have hET_mom := biased_selectedTreeSize_moments Φ hc₀ hLLL_D hD
  calc _ ≤ ∑ T ∈ Φ.twoTrees 𝒟 c₀,
          (pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ) *
              (37 * ((k : ℝ) + 1) * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
           pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * ((T.card : ℝ) ^ 2) *
              (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
           (T.card : ℝ) * (p * H) ^ T.card * (Γ * (T_bound + 1)) +
           ((T.card : ℝ) ^ 2) * (p * H) ^ T.card * Γ ^ 2) :=
        Finset.sum_le_sum fun T hT => stage23_steps_term_le Φ hLLL_D hD hT (hKT T hT)
    _ = (∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * (T.card : ℝ)) *
          (37 * ((k : ℝ) + 1) * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
        (∑ T ∈ Φ.twoTrees 𝒟 c₀,
          pmfProb (initialPropPMF Φ 𝒟 c₀) (fun s => s.val = some T) * ((T.card : ℝ) ^ 2)) *
          (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
        (∑ T ∈ Φ.twoTrees 𝒟 c₀, (T.card : ℝ) * (p * H) ^ T.card) * (Γ * (T_bound + 1)) +
        (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((T.card : ℝ) ^ 2) * (p * H) ^ T.card) * Γ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (2 * p / (1 - 2 * p * (D : ℝ) ^ 2)) *
          (37 * ((k : ℝ) + 1) * Γ + 3 * Γ * H * (1 + 2.4 * p) * (T_bound + 1)) +
        (24 * p) * (3 * Γ ^ 2 * H * (1 + 2.4 * p)) +
        ((7 / 5) * p * H) * (Γ * (T_bound + 1)) + (24 * p) * Γ ^ 2 := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_right
            (((biasedTapeSpec Φ).sum_le_exp hc₀ (fun m => (m : ℝ))
              Nat.cast_nonneg).trans hET_mom.first_le) (by positivity)
        · exact mul_le_mul_of_nonneg_right
            (((biasedTapeSpec Φ).sum_le_exp hc₀ (fun m => (m : ℝ) ^ 2)
              (fun _ => sq_nonneg _)).trans hET_mom.second_le) (by positivity)
        · exact mul_le_mul_of_nonneg_right (sum_card_mul_pow_le Φ hLLL_D hD) (by positivity)
        · exact mul_le_mul_of_nonneg_right
            (sum_card_sq_mul_pow_le Φ hLLL_D hD (c₀ := c₀)) (sq_nonneg _)
    _ = _ := by ring

end Stage123Assembly

/-! ### 5. Algorithm 5 (`proposePMF`) and Lemma 6.3 (`proposePMF_correctness_and_efficiency`) -/

section ProposeMain

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Finite C] [DecidableEq C] [LinearOrder C]

/-- **Algorithm 5 (`Propose`, `alg:samp-propose`)**: recursively proposes a $2$-tree
`T ∈ 𝔗_{𝒞, c₀}` with exact probability `w_T`, or `none` with remaining probability
`1 - ∑_T w_T` (Section 6.3, **Lemma 6.3** `lem:samp-tree-law`). -/
@[expose] noncomputable def proposePMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (redraw : ScopeDraw V Q := drawVars) : CostedPMF (Option (Finset C)) :=
  if _hc₀ : c₀ ∈ 𝒞 then
    costBind (initialPropPMF Φ 𝒞 c₀ redraw) fun opt =>
      match opt with
      | none => costPure none
      | some T =>
        runProposalPlan Φ T (prepareProposal Φ 𝒞 c₀ T) (fun e =>
          if _hlt : e.1.card < 𝒞.card then proposePMF Φ e.1 e.2 redraw else costPure none) redraw
  else
    costPure none
termination_by 𝒞.card
decreasing_by exact _hlt

/-- **Lemma 6.3 (`lem:samp-tree-law`, Eq. 39)**: exact proposal law, finite expected cost,
and expected query/step bounds (`≤ 200` oracle queries and `≤ 1000 * (k + 1) * (D + 1)^2` time
steps) for **Algorithm 5** (`Propose`, `alg:samp-propose`) on every subfamily `𝒟 ⊆ 𝒞` and root
`c₀ ∈ 𝒟` under **Condition 1.1** (`cond:sym-counting-LLL`). -/
theorem proposePMF_correctness_and_efficiency (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟, ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀) := by
  let := Fintype.ofFinite C
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      ProposeLawSpec Φ 𝒟 c₀ D k (proposePMF Φ 𝒟 c₀) by
    intro 𝒟 h𝒟 c₀ hc₀
    exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    let K : Option (Finset C) → CostedPMF (Option (Finset C)) := fun opt =>
      match opt with
      | none => costPure none
      | some T =>
        if T ∈ Φ.twoTrees 𝒟 c₀ then
          proposeStage23PMF Φ 𝒟 c₀ T fun i =>
            proposePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2)
        else costPure none
    have hdef : proposePMF Φ 𝒟 c₀ = costBind (initialPropPMF Φ 𝒟 c₀) K := by
      rw [proposePMF]
      simp only [hc₀, ↓reduceDIte]
      refine costBind_congr_support _ (fun z hz => ?_)
      cases ht : z.val with
      | none => rfl
      | some T =>
        have hT := (biasedTapeSpec Φ).support_some_mem hc₀ hz ht
        obtain ⟨hs, hr, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
        have hlt := nbrTwoPrefix_card_lt Φ hr hs
        simp only [runProposalPlan_eq Φ hT, K, hT, hlt, ↓reduceDIte, ↓reduceIte]
    have hKT : ∀ T ∈ Φ.twoTrees 𝒟 c₀,
        ProposeStage23Spec Φ 𝒟 c₀ T p D k (K (some T)) := fun T hT => by
      rcases (Φ.mem_twoTrees_iff 𝒟 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
      have hK_eq : K (some T) = proposeStage23PMF Φ 𝒟 c₀ T fun i =>
          proposePMF Φ (nbrTwoPrefix Φ 𝒟 c₀ T (i.1 + 1)) ((nbrTwoList Φ 𝒟 c₀ T)[i.1]'i.2) := by
        simp only [K, hT, ↓reduceIte]
      rw [hK_eq]
      refine proposeStage23_spec Φ hLLL_D hD hT (fun c hc => hk c (h𝒟 hc)) _ fun i => ?_
      exact ih _ (hcard ▸ nbrTwoPrefix_card_lt Φ hc₀T hT_sub (i.1 + 1)) _
          (((nbrTwoPrefix_subset Φ hc₀T hT_sub (i.1 + 1)).trans (Finset.erase_subset _ _)).trans
            h𝒟) rfl _ (nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i)
    have hK_fin : ∀ opt : Option (Finset C), HasFiniteCost (K opt) := fun opt => by
      cases opt with
      | none => exact costPure_hasFiniteCost none
      | some T =>
        by_cases hT : T ∈ Φ.twoTrees 𝒟 c₀
        · exact (hKT T hT).finiteCost
        · simpa only [K, hT, ↓reduceIte] using costPure_hasFiniteCost (none : Option (Finset C))
    obtain ⟨hfin, hq, ht⟩ := initialPropPMF_cost Φ hc₀ hLLL_D.depDeg_le
      (fun c hc => hk c (h𝒟 hc))
    have hbind := costBind_fintype_spec (initialPropPMF Φ 𝒟 c₀) K hfin hK_fin
    have hET := (biased_selectedTreeSize_moments Φ hc₀ hLLL_D hD).first_le
    have hnone : K none = costPure none := rfl
    rw [hdef]
    refine
      { prob_some := propose_prob_some_of_stage23 Φ hc₀ hLLL_D hD K rfl hKT
        finiteCost := hbind.finiteCost
        expQueries_le := ?_
        expSteps_le := ?_ }
    · have hsum := (biasedTapeSpec Φ).collapse hc₀ (fun t => pmfExpQueries (K t))
        (by rw [hnone, pmfExpQueries_costPure])
      rw [hbind.expQueries, ← pmfExp_val_eq_sum_pmfProb _ (fun t => pmfExpQueries (K t))]
      erw [hsum]
      exact propose_queries_combine hLLL.p_nonneg hD hLLL.lll
        (hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hET (by positivity))))
        (propose_stage23_queries_sum_le Φ hc₀ hLLL_D hD K hKT)
    · have hsum := (biasedTapeSpec Φ).collapse hc₀ (fun t => pmfExpSteps (K t))
        (by rw [hnone, pmfExpSteps_costPure])
      rw [hbind.expSteps, ← pmfExp_val_eq_sum_pmfProb _ (fun t => pmfExpSteps (K t))]
      erw [hsum]
      exact propose_steps_combine hLLL.p_nonneg hD hLLL.lll
        (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hET (by positivity))))
        (propose_stage23_steps_sum_le Φ hc₀ hLLL_D hD K hKT)

end ProposeMain

end Papers.arxiv_2608_08616
