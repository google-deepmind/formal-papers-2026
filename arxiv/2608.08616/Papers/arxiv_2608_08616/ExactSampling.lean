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

public import Papers.arxiv_2608_08616.ExactSamplingCore

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 6.2: Dynamic Sampler (Algorithm 4 `Update`), Lemma 6.2, and Theorem 1.4

This module re-exports `Papers.arxiv_2608_08616.ExactSamplingCore` (`UpdatePassSpec` and
`updatePassPMF_spec`) and completes Section 6.2 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `updatePMF` (**Algorithm 4**, `Update`, `alg:samp-update`) and
  `update_branching_factor_lt_quarter`.
- `UpdatePMFSpec` and `updatePMF_correctness_and_efficiency` (**Lemma 6.2**,
  `lem:samp-insert-erase-completed`): exact dynamic insertion/removal transport, uniform
  `HasFiniteCost`, expected oracle queries `≤ 700`, and expected running-time steps
  `≤ 3500 * (k + 1) * (D + 1)^2` under **Condition 1.1** (`cond:sym-counting-LLL`).
- `exactSamplerPMF` and `exact_sampling_near_linear_time` (**Theorem 1.4**,
  `thm:fpaus-sampling-LLL`): exact uniform sampling from `μ_𝒞` in expected oracle cost `O(m)`
  (`≤ 700 * |𝒞|`) and expected running time `O(n + k m D^2)`
  (`≤ |V| + 3500 * (k + 1) * (D + 1)^2 * |𝒞|`).
-/

public section

open Finset Filter Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Algorithm 4 (`updatePMF`) and Branching Factor Bound -/

section UpdateAlgorithm

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- **Algorithm 4 (`Update(Φ, 𝒞, c₀, op, X)`, `alg:samp-update`, Section 6.2)**: recursive dynamic
sampler inserting (`op = true`) or removing (`op = false`) constraint `c₀ ∈ 𝒞`, iterating
`updatePassPMF` until returning `Sum.inl`. The recursive oracle `childUpd` is guarded to strict
subsets `𝒟 ⊆ 𝒞` with `d ∈ 𝒟`. -/
@[expose] noncomputable def updatePMF [Fintype C] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (op : Bool) (X : Assignment V Q) : CostedPMF (Assignment V Q) :=
  let childUpd : (𝒟 : Finset C) → (d : C) → (op' : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q) := fun 𝒟 d op' Y =>
    if _h : 𝒟.card < 𝒞.card ∧ 𝒟 ⊆ 𝒞 ∧ d ∈ 𝒟 then updatePMF Φ 𝒟 d op' Y else costPure Y
  iterLoopOrPure (updatePassPMF Φ 𝒞 c₀ op childUpd) (PMF.pure X) X
termination_by 𝒞.card
decreasing_by exact _h.1

/-- Expected number of direct recursive calls of **Algorithm 4** (`Update`) per top-level
invocation is `< 1 / 4` under **Condition 1.1** (`cond:sym-counting-LLL`, Section 6.2). -/
lemma update_branching_factor_lt_quarter [Finite C] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {p : ℝ} {D : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒞) :
    (1 - Φ.marginalViolProb 𝒞 c₀)⁻¹ *
      (∑ T ∈ Φ.twoTrees 𝒞 c₀,
        ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T) < 1 / 4 := by
  set r := Φ.marginalViolProb 𝒞 c₀
  set Γ : ℝ := ((D : ℝ) + 1) ^ 2 with hΓ_def
  set H : ℝ := (1 - 1.2 * p) ^ (-(D + 1) ^ 2 : ℤ) with hH_def
  obtain ⟨hpΓ, hp_lt, hH_lt, _, _⟩ := lemma17_constants hLLL.p_nonneg hD hLLL.lll
  rw [← hΓ_def] at hpΓ
  rw [← hH_def] at hH_lt
  have hmb := Φ.marginalViolProb_bounds hLLL hc₀
  have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL.violProb_le c₀ hc₀])
  have h1mr_gt : (9 / 10 : ℝ) < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hW_le : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T ≤
      (7 / 5) * (p * Γ * H) := by
    calc ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T
        ≤ ∑ T ∈ Φ.twoTrees 𝒞 c₀, (Γ * (T.card : ℝ)) * (p * H) ^ T.card :=
          Finset.sum_le_sum fun T hT => by
            have hlen : ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) ≤ Γ * (T.card : ℝ) := by
              have hcast : ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) ≤ (((D + 1) ^ 2 * T.card : ℕ) : ℝ) :=
                by exact_mod_cast nbrTwoList_length_le Φ hLLL.depDeg_le hT
              simpa [hΓ_def] using hcast
            exact mul_le_mul hlen (treeWeight_le_pow Φ hLLL hD hT).2.2
              (treeWeight_le_pow Φ hLLL hD hT).1 (by positivity)
      _ = Γ * ∑ T ∈ Φ.twoTrees 𝒞 c₀, (T.card : ℝ) * (p * H) ^ T.card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Γ * ((7 / 5) * p * H) :=
          mul_le_mul_of_nonneg_left (sum_card_mul_pow_le Φ hLLL hD) (sq_nonneg ((D : ℝ) + 1))
      _ = (7 / 5) * (p * Γ * H) := by ring
  have hpΓH : p * Γ * H ≤ (1 / 10.87) * (9 / 8) := by
    have := mul_le_mul_of_nonneg_left hH_lt.le
      (mul_nonneg hLLL.p_nonneg (sq_nonneg ((D : ℝ) + 1)))
    nlinarith
  have hW_lt : ∑ T ∈ Φ.twoTrees 𝒞 c₀, ((nbrTwoList Φ 𝒞 c₀ T).length : ℝ) * treeWeight Φ 𝒞 c₀ T <
      (1 - r) * (1 / 4) := by linarith
  have hmul := mul_lt_mul_of_pos_left hW_lt (inv_pos.mpr h1mr_pos)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1mr_pos), one_mul] at hmul

end UpdateAlgorithm

/-! ### 2. Lemma 6.2 (`UpdatePMFSpec` & `updatePMF_correctness_and_efficiency`) -/

section Lemma62

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Exact insertion/removal transport, finite expected cost, and expected query/step bounds for
**Algorithm 4** (`updatePMF`, `Update`, `alg:samp-update`) from **Lemma 6.2**
(`lem:samp-insert-erase-completed`, Section 6.2). -/
structure UpdatePMFSpec (Φ : CSPFormula V Q C) (𝒟 : Finset C) (c₀ : C) (D k : ℕ) : Prop where
  /-- Exact insertion transport `μ_{𝒟 \ {c₀}} → μ_𝒟`. -/
  insert_transport : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
        pmfProb (updatePMF Φ 𝒟 c₀ true X) (fun s => s.val = Y) =
      Φ.solMeasure 𝒟 Y
  /-- Exact removal transport `μ_𝒟 → μ_{𝒟 \ {c₀}}`. -/
  remove_transport : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, Φ.solMeasure 𝒟 X *
        pmfProb (updatePMF Φ 𝒟 c₀ false X) (fun s => s.val = Y) =
      Φ.solMeasure (𝒟.erase c₀) Y
  /-- Finite expected oracle queries and time steps for every `op` and `X`. -/
  finiteCost : ∀ (op : Bool) (X : Assignment V Q), HasFiniteCost (updatePMF Φ 𝒟 c₀ op X)
  /-- Average expected oracle queries for insertion (`op = true`) bounded by `700`. -/
  insert_expQueries_le :
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
      pmfExpQueries (updatePMF Φ 𝒟 c₀ true X) ≤ 700
  /-- Average expected time steps for insertion (`op = true`) bounded by
  `3500 * (k + 1) * (D + 1)^2`. -/
  insert_expSteps_le :
    ∑ X : Assignment V Q, Φ.solMeasure (𝒟.erase c₀) X *
      pmfExpSteps (updatePMF Φ 𝒟 c₀ true X) ≤ 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2
  /-- Average expected oracle queries for removal (`op = false`) bounded by `700`. -/
  remove_expQueries_le :
    ∑ X : Assignment V Q, Φ.solMeasure 𝒟 X *
      pmfExpQueries (updatePMF Φ 𝒟 c₀ false X) ≤ 700
  /-- Average expected time steps for removal (`op = false`) bounded by
  `3500 * (k + 1) * (D + 1)^2`. -/
  remove_expSteps_le :
    ∑ X : Assignment V Q, Φ.solMeasure 𝒟 X *
      pmfExpSteps (updatePMF Φ 𝒟 c₀ false X) ≤ 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2

private structure UpdateBranchSpec (K : Assignment V Q → CostedPMF (Assignment V Q))
    (μ_in μ_out : Assignment V Q → ℝ) (D k : ℕ) : Prop where
  transport : ∀ Y : Assignment V Q,
    ∑ X : Assignment V Q, μ_in X * pmfProb (K X) (fun s => s.val = Y) = μ_out Y
  finiteCost : ∀ X : Assignment V Q, HasFiniteCost (K X)
  expQueries_le : ∑ X : Assignment V Q, μ_in X * pmfExpQueries (K X) ≤ 700
  expSteps_le :
    ∑ X : Assignment V Q, μ_in X * pmfExpSteps (K X) ≤ 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2

private lemma ofReal_pow_eq {q : ℝ} (hq0 : 0 ≤ q) (j : ℕ) :
    ENNReal.ofReal (q ^ j) = (ENNReal.ofReal q) ^ j := by
  induction j with
  | zero => simp only [pow_zero, ENNReal.ofReal_one]
  | succ j' ih => rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hq0 j'), ih]

private lemma geom_ofReal_tendsto_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun j : ℕ => (ENNReal.ofReal q) ^ j) atTop (𝓝 0) := by
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  rw [ENNReal.ofReal_zero] at h1
  exact h1.congr fun j => ofReal_pow_eq hq0 j

private lemma geom_ofReal_tsum_half {r : ℝ} (hq0 : 0 ≤ (1 + r) / 2) (hq1 : (1 + r) / 2 < 1) :
    ∑' j : ℕ, (ENNReal.ofReal ((1 + r) / 2)) ^ j = ENNReal.ofReal (2 / (1 - r)) := by
  set q : ℝ := (1 + r) / 2
  have hs := hasSum_geometric_of_lt_one hq0 hq1
  have h1mq : (2 / (1 - r) : ℝ) = (1 - q)⁻¹ := by
    rw [show (1 - q : ℝ) = (1 - r) / 2 by dsimp only [q]; ring, inv_div]
  rw [h1mq, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hq0 j) hs.summable]
  exact tsum_congr fun j => (ofReal_pow_eq hq0 j).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] in
private lemma loopContMass_pure_halting_fin
    (st : Assignment V Q → CostedPMF (Assignment V Q ⊕ Assignment V Q))
    {X : Assignment V Q} (hst0 : st X = costPure (Sum.inl X)) :
    ∃ _ht : Tendsto (loopContMass st (PMF.pure X)) atTop (𝓝 0),
      ∑' j, loopContMass st (PMF.pure X) j ≠ ⊤ := by
  classical
  have hc0 : ∀ Y, stepContProb st X Y = 0 := fun Y => by
    rw [stepContProb_eq_ofReal_pmfProb, hst0, pmfProb_costPure]
    simp only [reduceCtorEq, ↓reduceIte, ENNReal.ofReal_zero]
  have hl0 : ∀ j Y, loopContLaw st (PMF.pure X) (j + 1) Y = 0 := fun j => by
    induction j with
    | zero =>
      intro Y
      rw [loopContLaw_succ]
      simp_rw [loopContLaw_zero, PMF.pure_apply]
      rw [tsum_eq_single X]
      · simp only [↓reduceIte, one_mul, hc0]
      · intro Z hZ; simp only [hZ, ↓reduceIte, zero_mul]
    | succ m ihm =>
      intro Y
      rw [loopContLaw_succ]
      exact tsum_eq_zero_iff.mpr fun Z => by rw [ihm Z, zero_mul]
  have hm0 : ∀ j, loopContMass st (PMF.pure X) (j + 1) = 0 := fun j => by
    rw [loopContMass_eq_tsum_law]
    exact tsum_eq_zero_iff.mpr (hl0 j)
  refine ⟨tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun j hj => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact (hm0 m).symm⟩), ?_⟩
  rw [tsum_eq_single 0 fun j hj => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; exact hm0 m, loopContMass_zero]
  exact ENNReal.one_ne_top

omit [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] [LinearOrder C] in
private lemma iterLoopOrPure_pw_of_geom_mass (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (st : Assignment V Q → CostedPMF (Assignment V Q ⊕ Assignment V Q))
    (hst_fin : ∀ X, HasFiniteCost (st X))
    (hst_out : ∀ X, X ∉ Φ.solSet (𝒟.erase c₀) → st X = costPure (Sum.inl X))
    {r : ℝ} (hq0 : 0 ≤ (1 + r) / 2) (hq1 : (1 + r) / 2 < 1)
    (hmass : ∀ j, loopContMass st (solMeasurePMF Φ (𝒟.erase c₀) hpos_m) j =
      (ENNReal.ofReal ((1 + r) / 2)) ^ j) :
    ∃ hterm : ∀ X, Tendsto (loopContMass st (PMF.pure X)) atTop (𝓝 0),
      (∀ X, iterLoopOrPure st (PMF.pure X) X = iterLoopPMF st (PMF.pure X) (hterm X)) ∧
      (∀ X, HasFiniteCost (iterLoopOrPure st (PMF.pure X) X)) := by
  let μ_m := solMeasurePMF Φ (𝒟.erase c₀) hpos_m
  have hgeom_lim := geom_ofReal_tendsto_zero hq0 hq1
  have hgeom_tsum := geom_ofReal_tsum_half hq0 hq1
  have hterm_fin : ∀ X, ∃ ht : Tendsto (loopContMass st (PMF.pure X)) atTop (𝓝 0),
      ∑' j, loopContMass st (PMF.pure X) j ≠ ⊤ := fun X => by
    by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
    · have hsc := pure_le_partitionFun_mul_solMeasurePMF Φ hpos_m hX
      refine ⟨loopContMass_tendsto_of_scale st (PMF.pure X) μ_m _ (ENNReal.natCast_ne_top _) hsc
        (hgeom_lim.congr fun j => (hmass j).symm), ?_⟩
      have hle : ∀ j, loopContMass st (PMF.pure X) j ≤
          (Φ.partitionFun (𝒟.erase c₀) : ℝ≥0∞) * (ENNReal.ofReal ((1 + r) / 2)) ^ j := fun j => by
        rw [← hmass j, loopContMass_eq_tsum_law, loopContMass_eq_tsum_law, ← ENNReal.tsum_mul_left]
        exact tsum_le_tsum fun Y => loopContLaw_mono_scale st _ _ _ hsc j Y
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (hgeom_tsum ▸ (@ENNReal.ofReal_ne_top (2 / (1 - r)))))
        ((tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_left)
    · exact loopContMass_pure_halting_fin st (hst_out X hX)
  refine ⟨fun X => (hterm_fin X).choose, fun X => iterLoopOrPure_eq_iterLoopPMF st _ _ _,
    fun X => ?_⟩
  rw [iterLoopOrPure_eq_iterLoopPMF st _ _ (hterm_fin X).choose]
  exact iterLoopPMF_hasFiniteCost_of_contMass_tsum st X _ (hterm_fin X).choose_spec hst_fin

omit [∀ v, Nonempty (Q v)] [Fintype C] [LinearOrder C] in
private lemma update_wald_avg_le (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C}
    (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    (st : Assignment V Q → CostedPMF (Assignment V Q ⊕ Assignment V Q))
    (μ₀ : PMF (Assignment V Q))
    (hterm₀ : Tendsto (loopContMass st μ₀) atTop (𝓝 0))
    (hterm : ∀ X, Tendsto (loopContMass st (PMF.pure X)) atTop (𝓝 0))
    {r : ℝ} (h1mr_pos : 0 < 1 - r)
    (hocc : ∀ X, ∑' j, loopContLaw st μ₀ j X =
      ENNReal.ofReal (2 / (1 - r)) * solMeasurePMF Φ (𝒟.erase c₀) hpos_m X)
    (f : ℕ × ℕ → ℕ) (hf0 : f (0, 0) = 0)
    (hf_add : ∀ p₁ p₂, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂)
    (hst_s : ∀ X, Summable (fun z => (st X z).toReal * (f (z.queries, z.steps) : ℝ)))
    (hlp_s : ∀ X, Summable (fun z =>
      (iterLoopPMF st (PMF.pure X) (hterm X) z).toReal * (f (z.queries, z.steps) : ℝ)))
    {B_pass B_tot : ℝ} (hB0 : 0 ≤ B_tot)
    (havg : ∑ X, Φ.solMeasure (𝒟.erase c₀) X *
      pmfExp (st X) (fun z => (f (z.queries, z.steps) : ℝ)) ≤ B_pass)
    (hB_le : (2 / (1 - r)) * B_pass ≤ B_tot) :
    ∑ X, (μ₀ X).toReal * pmfExp (iterLoopPMF st (PMF.pure X) (hterm X))
      (fun z => (f (z.queries, z.steps) : ℝ)) ≤ B_tot := by
  refine iterLoopPMF_cost_avg_le st μ₀ hterm₀ hterm f hf0 hf_add hlp_s hB0 ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, hocc, mul_assoc]
  rw [tsum_fintype, ← Finset.mul_sum]
  have hrew : ∀ X, solMeasurePMF Φ (𝒟.erase c₀) hpos_m X *
        (∑' w, st X w * (f (w.queries, w.steps) : ℝ≥0∞)) =
      ENNReal.ofReal (Φ.solMeasure (𝒟.erase c₀) X *
        pmfExp (st X) (fun w => (f (w.queries, w.steps) : ℝ))) := fun X => by
    rw [solMeasurePMF_apply,
      tsum_ennreal_eq_ofReal_pmfExp (st X) (fun w => f (w.queries, w.steps)) (hst_s X),
      ENNReal.ofReal_mul (solMeasure_nonneg Φ (𝒟.erase c₀) X)]
  simp_rw [hrew]
  have hnn : ∀ X ∈ (Finset.univ : Finset (Assignment V Q)),
      0 ≤ Φ.solMeasure (𝒟.erase c₀) X *
        pmfExp (st X) (fun w => (f (w.queries, w.steps) : ℝ)) :=
    fun X _ => mul_nonneg (solMeasure_nonneg Φ (𝒟.erase c₀) X)
      (pmfExp_nonneg _ fun _ => Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left havg (by positivity)).trans hB_le)

private lemma update_cost_of_occupancy (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀)) (op : Bool)
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)}
    (hpass : UpdatePassSpec Φ 𝒟 c₀ D k childUpd 700 (3500 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2)))
    (μ₀ : PMF (Assignment V Q))
    (hterm₀ : Tendsto (loopContMass (updatePassPMF Φ 𝒟 c₀ op childUpd) μ₀) atTop (𝓝 0))
    (hterm : ∀ X, Tendsto (loopContMass (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X))
      atTop (𝓝 0))
    (hfin : ∀ X, HasFiniteCost (iterLoopPMF (updatePassPMF Φ 𝒟 c₀ op childUpd)
      (PMF.pure X) (hterm X)))
    (h1mr_gt : (9 / 10 : ℝ) < 1 - Φ.marginalViolProb 𝒟 c₀)
    (hbr : (1 - Φ.marginalViolProb 𝒟 c₀)⁻¹ *
      (∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T) < 1 / 4)
    (hocc : ∀ X, ∑' j, loopContLaw (updatePassPMF Φ 𝒟 c₀ op childUpd) μ₀ j X =
      ENNReal.ofReal (2 / (1 - Φ.marginalViolProb 𝒟 c₀)) * solMeasurePMF Φ (𝒟.erase c₀) hpos_m X) :
    (∑ X, (μ₀ X).toReal *
        pmfExpQueries (iterLoopPMF (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X) (hterm X)) ≤
      700) ∧
    (∑ X, (μ₀ X).toReal *
        pmfExpSteps (iterLoopPMF (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X) (hterm X)) ≤
      3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) := by
  set r : ℝ := Φ.marginalViolProb 𝒟 c₀
  set S : ℝ := ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2
  set W_br : ℝ := ∑ T ∈ Φ.twoTrees 𝒟 c₀, ((nbrTwoList Φ 𝒟 c₀ T).length : ℝ) * treeWeight Φ 𝒟 c₀ T
  have h1mr_pos : 0 < 1 - r := by linarith
  have h2mr_le : 2 / (1 - r) ≤ 20 / 9 := by
    rw [div_le_div_iff₀ h1mr_pos (by norm_num)]; linarith
  have hbr_eq : (2 / (1 - r)) * ((1 / 2 : ℝ) * W_br) = (1 - r)⁻¹ * W_br := by
    field_simp [ne_of_gt h1mr_pos]
  have hS_nn : 0 ≤ S := by positivity
  refine ⟨?_, ?_⟩
  · refine update_wald_avg_le Φ hpos_m _ μ₀ hterm₀ hterm h1mr_pos hocc Prod.fst rfl
      (fun _ _ => rfl) (fun X => (hpass.finiteCost op X).summable_queries)
      (fun X => (hfin X).summable_queries) (by positivity) (hpass.expQueries_le op) ?_
    have heq : (2 / (1 - r)) * (204 + (1 / 2) * W_br * 700) =
        (2 / (1 - r)) * 204 + ((1 - r)⁻¹ * W_br) * 700 := by rw [← hbr_eq]; ring
    linarith
  · rw [show 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 = 3500 * S by dsimp only [S]; ring]
    refine update_wald_avg_le Φ hpos_m _ μ₀ hterm₀ hterm h1mr_pos hocc Prod.snd rfl
      (fun _ _ => rfl) (fun X => (hpass.finiteCost op X).summable_steps)
      (fun X => (hfin X).summable_steps) (by positivity)
      (hpass.expSteps_le op) ?_
    have heq : (2 / (1 - r)) * (1005 * S + (1 / 2) * W_br * (3500 * S)) =
        (2 / (1 - r)) * 1005 * S + ((1 - r)⁻¹ * W_br) * (3500 * S) := by rw [← hbr_eq]; ring
    nlinarith [h2mr_le, hbr, hS_nn]

private lemma update_insert_branch (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_p : 0 < Φ.partitionFun 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)}
    (hpass : UpdatePassSpec Φ 𝒟 c₀ D k childUpd 700 (3500 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2))) :
    UpdateBranchSpec
      (fun X => iterLoopOrPure (updatePassPMF Φ 𝒟 c₀ true childUpd) (PMF.pure X) X)
      (Φ.solMeasure (𝒟.erase c₀)) (Φ.solMeasure 𝒟) D k := by
  set step_t := updatePassPMF Φ 𝒟 c₀ true childUpd
  let μ_p := solMeasurePMF Φ 𝒟 hpos_p
  let μ_m := solMeasurePMF Φ (𝒟.erase c₀) hpos_m
  set r : ℝ := Φ.marginalViolProb 𝒟 c₀
  set q : ℝ := (1 + r) / 2
  set s_ret : ℝ := (1 - r) / 2
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL_D.p_nonneg hD hLLL_D.lll
  have hmb := Φ.marginalViolProb_bounds hLLL_D hc₀
  have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL_D.violProb_le c₀ hc₀])
  have h1mr_gt : (9 / 10 : ℝ) < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith [hmb.1]
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hs_pos : 0 < s_ret := by dsimp only [s_ret]; linarith
  have hret_t : ∀ Y, ∑' X, μ_m X * stepRetProb step_t X Y = ENNReal.ofReal s_ret * μ_p Y := by
    intro Y; rw [tsum_fintype]
    simp_rw [μ_m, μ_p, solMeasurePMF_apply, stepRetProb_eq_ofReal_pmfProb,
      ← ENNReal.ofReal_mul (solMeasure_nonneg Φ (𝒟.erase c₀) _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ =>
      mul_nonneg (solMeasure_nonneg Φ (𝒟.erase c₀) X) (pmfProb_nonneg _ _)),
      hpass.true_prob_inl Y, ENNReal.ofReal_mul hs_pos.le]
  have hcont_t : ∀ Y, ∑' X, μ_m X * stepContProb step_t X Y = ENNReal.ofReal q * μ_m Y := by
    intro Y; rw [tsum_fintype]
    simp_rw [μ_m, solMeasurePMF_apply, stepContProb_eq_ofReal_pmfProb,
      ← ENNReal.ofReal_mul (solMeasure_nonneg Φ (𝒟.erase c₀) _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ =>
      mul_nonneg (solMeasure_nonneg Φ (𝒟.erase c₀) X) (pmfProb_nonneg _ _)),
      hpass.true_prob_inr Y, ENNReal.ofReal_mul hq0]
  have hlaw_t : ∀ j Y, loopContLaw step_t μ_m j Y = (ENNReal.ofReal q) ^ j * μ_m Y := fun j => by
    induction j with
    | zero => intro Y; rw [loopContLaw_zero, pow_zero, one_mul]
    | succ m ihm =>
      intro Y; rw [loopContLaw_succ]; simp_rw [ihm, mul_assoc]
      rw [ENNReal.tsum_mul_left, hcont_t Y, ← mul_assoc, ← pow_succ]
  have hmass_t : ∀ j, loopContMass step_t μ_m j = (ENNReal.ofReal q) ^ j := fun j => by
    rw [loopContMass_eq_tsum_law]; simp_rw [hlaw_t]
    rw [ENNReal.tsum_mul_left, μ_m.tsum_coe, mul_one]
  have hterm_t0 : Tendsto (loopContMass step_t μ_m) atTop (𝓝 0) :=
    (geom_ofReal_tendsto_zero hq0 hq1).congr fun j => (hmass_t j).symm
  obtain ⟨hterm_t, hdef_t, hfin_t⟩ := iterLoopOrPure_pw_of_geom_mass Φ hpos_m step_t
    (hpass.finiteCost true) (fun _ hX => ite_eq_right hX) hq0 hq1 hmass_t
  have hcost := update_cost_of_occupancy Φ hpos_m true hpass μ_m hterm_t0 hterm_t
    (fun X => hdef_t X ▸ hfin_t X) h1mr_gt
    (update_branching_factor_lt_quarter Φ hLLL_D hD hc₀) fun X => by
      have hlaw' : ∀ j, loopContLaw (updatePassPMF Φ 𝒟 c₀ true childUpd) μ_m j X =
          (ENNReal.ofReal q) ^ j * μ_m X := fun j => hlaw_t j X
      simp_rw [hlaw']; rw [ENNReal.tsum_mul_right, geom_ofReal_tsum_half hq0 hq1]
  refine ⟨fun Y => ?_, hfin_t, ?_, ?_⟩
  · simp_rw [← solMeasurePMF_toReal Φ hpos_m, hdef_t]
    rw [iterLoopPMF_marginal_avg step_t μ_m hterm_t0 hterm_t Y]
    have hrl : ∀ j, loopRetLaw step_t μ_m j Y =
        (ENNReal.ofReal q) ^ j * (ENNReal.ofReal s_ret * μ_p Y) := fun j => by
      rw [loopRetLaw_eq]; simp_rw [hlaw_t, mul_assoc]; rw [ENNReal.tsum_mul_left, hret_t Y]
    simp_rw [hrl]
    rw [ENNReal.tsum_mul_right, geom_ofReal_tsum_half hq0 hq1, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 / (1 - r)) * s_ret = 1 by dsimp only [s_ret]; field_simp [ne_of_gt h1mr_pos],
      ENNReal.ofReal_one, one_mul, solMeasurePMF_toReal]
  · simpa only [μ_m, solMeasurePMF_toReal, step_t, ← hdef_t] using hcost.1
  · simpa only [μ_m, solMeasurePMF_toReal, step_t, ← hdef_t] using hcost.2

private lemma update_remove_cont_eq (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    (hpos_p : 0 < Φ.partitionFun 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hpass : UpdatePassSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd)
    (hs_nn : 0 ≤ (1 - Φ.marginalViolProb 𝒟 c₀) / 2) :
    let step_f := updatePassPMF Φ 𝒟 c₀ false childUpd
    let μ_p := solMeasurePMF Φ 𝒟 hpos_p
    let μ_m := solMeasurePMF Φ (𝒟.erase c₀) hpos_m
    (∀ Y, ENNReal.ofReal ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * μ_p Y +
        ∑' X, μ_m X * stepContProb step_f X Y = μ_m Y) ∧
    (∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y ∉ Φ.solSet (𝒟.erase c₀),
      stepContProb step_f X Y = 0) := by
  intro step_f μ_p μ_m
  have hcont_f_m : ∀ Y, ENNReal.ofReal ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * μ_p Y +
      ∑' X, μ_m X * stepContProb step_f X Y = μ_m Y := fun Y => by
    have hreal : ((1 - Φ.marginalViolProb 𝒟 c₀) / 2) * Φ.solMeasure 𝒟 Y +
        ∑ X, Φ.solMeasure (𝒟.erase c₀) X * pmfProb (step_f X) (fun s => s.val = Sum.inr Y) =
        Φ.solMeasure (𝒟.erase c₀) Y := by linarith [hpass.false_prob_inr Y]
    have h1 := congrArg ENNReal.ofReal hreal
    rw [ENNReal.ofReal_add (mul_nonneg hs_nn (solMeasure_nonneg Φ 𝒟 Y))
      (Finset.sum_nonneg fun X _ => mul_nonneg (solMeasure_nonneg Φ (𝒟.erase c₀) X)
        (pmfProb_nonneg _ _)),
      ENNReal.ofReal_mul hs_nn,
      ENNReal.ofReal_sum_of_nonneg fun X _ => mul_nonneg (solMeasure_nonneg Φ (𝒟.erase c₀) X)
        (pmfProb_nonneg _ _),
      ← solMeasurePMF_apply Φ hpos_m Y, ← solMeasurePMF_apply Φ hpos_p Y] at h1
    rw [tsum_fintype]
    simpa only [μ_m, μ_p, ENNReal.ofReal_mul (solMeasure_nonneg Φ (𝒟.erase c₀) _),
      ← solMeasurePMF_apply Φ hpos_m, ← stepContProb_eq_ofReal_pmfProb] using h1
  refine ⟨hcont_f_m, fun X hX Y hY => ?_⟩
  have hμm_supp : μ_m Y = 0 := by
    rw [solMeasurePMF_apply, CSPFormula.solMeasure, ite_eq_right hY, ENNReal.ofReal_zero]
  have h0 := hcont_f_m Y
  rw [hμm_supp] at h0
  have hts := (tsum_eq_zero_iff.mp (add_eq_zero.mp h0).2) X
  have hμX_ne : μ_m X ≠ 0 := by
    rw [solMeasurePMF_apply]
    refine ne_of_gt (ENNReal.ofReal_pos.mpr ?_)
    unfold CSPFormula.solMeasure
    rw [ite_eq_left hX]
    positivity
  exact (mul_eq_zero.mp hts).resolve_left hμX_ne

private lemma update_remove_supp_and_mass (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {D k : ℕ}
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)} {Q_upd T_upd : ℝ}
    (hpass : UpdatePassSpec Φ 𝒟 c₀ D k childUpd Q_upd T_upd)
    (hstep_supp : ∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y ∉ Φ.solSet (𝒟.erase c₀),
      stepContProb (updatePassPMF Φ 𝒟 c₀ false childUpd) X Y = 0)
    (ν : PMF (Assignment V Q)) (hν : ∀ Y ∉ Φ.solSet (𝒟.erase c₀), ν Y = 0) :
    let step_f := updatePassPMF Φ 𝒟 c₀ false childUpd
    (∀ j, ∀ Y ∉ Φ.solSet (𝒟.erase c₀), loopContLaw step_f ν j Y = 0) ∧
    (∀ j, loopContMass step_f ν j = (ENNReal.ofReal ((1 + Φ.marginalViolProb 𝒟 c₀) / 2)) ^ j) := by
  intro step_f
  have hcont_sum : ∀ X ∈ Φ.solSet (𝒟.erase c₀),
      ∑' Y, stepContProb step_f X Y = ENNReal.ofReal ((1 + Φ.marginalViolProb 𝒟 c₀) / 2) :=
    fun X hX => by
      rw [tsum_fintype]
      simp_rw [stepContProb_eq_ofReal_pmfProb]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pmfProb_nonneg _ _, hpass.false_cont_mass X hX]
  have hsup : ∀ j, ∀ Y ∉ Φ.solSet (𝒟.erase c₀), loopContLaw step_f ν j Y = 0 := fun j => by
    induction j with
    | zero => intro Y hY; rw [loopContLaw_zero]; exact hν Y hY
    | succ m ihm =>
      intro Y hY; rw [loopContLaw_succ]; refine tsum_eq_zero_iff.mpr fun X => ?_
      by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
      · rw [hstep_supp X hX Y hY, mul_zero]
      · rw [ihm X hX, zero_mul]
  refine ⟨hsup, fun j => ?_⟩
  induction j with
  | zero => rw [loopContMass_zero, pow_zero]
  | succ m ihm =>
    rw [loopContMass_eq_tsum_law]; simp_rw [loopContLaw_succ]; rw [tsum_comm]
    have hstep_q : ∀ X, ∑' Y, loopContLaw step_f ν m X * stepContProb step_f X Y =
        loopContLaw step_f ν m X * ENNReal.ofReal ((1 + Φ.marginalViolProb 𝒟 c₀) / 2) :=
      fun X => by
        by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
        · rw [ENNReal.tsum_mul_left, hcont_sum X hX]
        · rw [hsup m X hX, zero_mul]; exact tsum_eq_zero_iff.mpr fun _ => zero_mul _
    simp_rw [hstep_q]
    rw [ENNReal.tsum_mul_right, ← loopContMass_eq_tsum_law, ihm, pow_succ]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] in
private lemma update_remove_telescoping_occ
    (st : Assignment V Q → CostedPMF (Assignment V Q ⊕ Assignment V Q))
    (μ_p μ_m : PMF (Assignment V Q)) {s_ret q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcont_m : ∀ Y, ENNReal.ofReal s_ret * μ_p Y + ∑' X, μ_m X * stepContProb st X Y = μ_m Y)
    (hmass_m : ∀ j, loopContMass st μ_m j = (ENNReal.ofReal q) ^ j)
    (Y : Assignment V Q) :
    ∑' j, ENNReal.ofReal s_ret * loopContLaw st μ_p j Y = μ_m Y := by
  have htele : ∀ j Z, ENNReal.ofReal s_ret * loopContLaw st μ_p j Z +
      loopContLaw st μ_m (j + 1) Z = loopContLaw st μ_m j Z := fun j => by
    induction j with
    | zero =>
      intro Z
      rw [loopContLaw_zero, loopContLaw_zero, loopContLaw_succ]
      simp_rw [loopContLaw_zero]
      exact hcont_m Z
    | succ m ihm =>
      intro Z
      have hmul : ∑' X, (ENNReal.ofReal s_ret * loopContLaw st μ_p m X +
          loopContLaw st μ_m (m + 1) X) * stepContProb st X Z =
          ∑' X, loopContLaw st μ_m m X * stepContProb st X Z :=
        tsum_congr fun X => by rw [ihm X]
      simp_rw [add_mul] at hmul
      rw [tsum_add] at hmul
      simp_rw [mul_assoc] at hmul
      rw [ENNReal.tsum_mul_left, ← loopContLaw_succ, ← loopContLaw_succ, ← loopContLaw_succ] at hmul
      exact hmul
  have htele_sum : ∀ N, (∑ j ∈ Finset.range N, ENNReal.ofReal s_ret * loopContLaw st μ_p j Y) +
      loopContLaw st μ_m N Y = μ_m Y := fun N => by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, loopContLaw_zero]
    | succ M ihM => rw [Finset.sum_range_succ, add_assoc, htele M Y, ihM]
  have htsum : Tendsto (fun N => ∑ j ∈ Finset.range N, ENNReal.ofReal s_ret *
      loopContLaw st μ_p j Y) atTop (𝓝 (∑' j, ENNReal.ofReal s_ret * loopContLaw st μ_p j Y)) :=
    CompleteLattice.summable.hasSum.tendsto_sum_nat
  have hlaw_lim : Tendsto (fun N => loopContLaw st μ_m N Y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (geom_ofReal_tendsto_zero hq0 hq1)
      (fun _ => zero_le) fun N => by
        rw [← hmass_m N, loopContMass_eq_tsum_law]
        exact le_tsum (loopContLaw st μ_m N) Y
  have hadd := htsum.add hlaw_lim
  simp_rw [htele_sum] at hadd
  rw [add_zero] at hadd
  exact tendsto_nhds_unique hadd tendsto_const_nhds

private lemma update_remove_branch (Φ : CSPFormula V Q C) {𝒟 : Finset C} {c₀ : C} {p : ℝ}
    {D k : ℕ} (hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D) (hD : 1 ≤ D) (hc₀ : c₀ ∈ 𝒟)
    (hpos_p : 0 < Φ.partitionFun 𝒟) (hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀))
    {childUpd : (ℰ : Finset C) → (d : C) → (op : Bool) → Assignment V Q →
      CostedPMF (Assignment V Q)}
    (hpass : UpdatePassSpec Φ 𝒟 c₀ D k childUpd 700 (3500 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2))) :
    UpdateBranchSpec
      (fun X => iterLoopOrPure (updatePassPMF Φ 𝒟 c₀ false childUpd) (PMF.pure X) X)
      (Φ.solMeasure 𝒟) (Φ.solMeasure (𝒟.erase c₀)) D k := by
  set step_f := updatePassPMF Φ 𝒟 c₀ false childUpd
  let μ_p := solMeasurePMF Φ 𝒟 hpos_p
  let μ_m := solMeasurePMF Φ (𝒟.erase c₀) hpos_m
  set r : ℝ := Φ.marginalViolProb 𝒟 c₀
  set q : ℝ := (1 + r) / 2
  set s_ret : ℝ := (1 - r) / 2
  obtain ⟨_, hp_lt, _, _, _⟩ := lemma17_constants hLLL_D.p_nonneg hD hLLL_D.lll
  have hmb := Φ.marginalViolProb_bounds hLLL_D hc₀
  have hr_le : r ≤ 1.2 * p := hmb.2.trans (by nlinarith [hLLL_D.violProb_le c₀ hc₀])
  have h1mr_gt : (9 / 10 : ℝ) < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith [hmb.1]
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hs_nn : 0 ≤ s_ret := by dsimp only [s_ret]; linarith
  obtain ⟨hcont_f_m, hstep_supp⟩ := update_remove_cont_eq Φ hpos_p hpos_m hpass hs_nn
  have hμm_supp : ∀ Y ∉ Φ.solSet (𝒟.erase c₀), μ_m Y = 0 := fun Y hY => by
    rw [solMeasurePMF_apply, CSPFormula.solMeasure, ite_eq_right hY, ENNReal.ofReal_zero]
  have hμp_supp : ∀ Y ∉ Φ.solSet (𝒟.erase c₀), μ_p Y = 0 := fun Y hY => by
    rw [solMeasurePMF_apply, CSPFormula.solMeasure, ite_eq_right (fun h =>
      hY ((CSPFormula.mem_solSet_iff Φ _ Y).mpr fun c hc =>
        (CSPFormula.mem_solSet_iff Φ 𝒟 Y).mp h c (Finset.mem_of_mem_erase hc))),
      ENNReal.ofReal_zero]
  have hsm_m := update_remove_supp_and_mass Φ hpass hstep_supp μ_m hμm_supp
  have hsm_p := update_remove_supp_and_mass Φ hpass hstep_supp μ_p hμp_supp
  have hterm_f0 : Tendsto (loopContMass step_f μ_p) atTop (𝓝 0) :=
    (geom_ofReal_tendsto_zero hq0 hq1).congr fun j => (hsm_p.2 j).symm
  obtain ⟨hterm_f, hdef_f, hfin_f⟩ := iterLoopOrPure_pw_of_geom_mass Φ hpos_m step_f
    (hpass.finiteCost false) (fun _ hX => ite_eq_right hX) hq0 hq1 hsm_m.2
  have hsum_occ := update_remove_telescoping_occ step_f μ_p μ_m hq0 hq1 hcont_f_m hsm_m.2
  have hret_pt : ∀ X ∈ Φ.solSet (𝒟.erase c₀), ∀ Y,
      stepRetProb step_f X Y = if Y = X then ENNReal.ofReal s_ret else 0 := fun X hX Y => by
    rw [stepRetProb_eq_ofReal_pmfProb, hpass.false_prob_inl_pt X hX Y]
    by_cases hYX : Y = X
    · simp only [hYX, ↓reduceIte, s_ret, r]
    · simp only [hYX, ↓reduceIte, ENNReal.ofReal_zero]
  have hcost := update_cost_of_occupancy Φ hpos_m false hpass μ_p hterm_f0 hterm_f
    (fun X => hdef_f X ▸ hfin_f X) h1mr_gt
    (update_branching_factor_lt_quarter Φ hLLL_D hD hc₀) fun X => by
      have h1 := hsum_occ X; rw [ENNReal.tsum_mul_left] at h1
      have h2 := congrArg (ENNReal.ofReal (2 / (1 - r)) * ·) h1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (2 / (1 - r)) * s_ret = 1 by dsimp only [s_ret]; field_simp [ne_of_gt h1mr_pos],
        ENNReal.ofReal_one, one_mul] at h2
      exact h2
  refine ⟨fun Y => ?_, hfin_f, ?_, ?_⟩
  · simp_rw [← solMeasurePMF_toReal Φ hpos_p, hdef_f]
    rw [iterLoopPMF_marginal_avg step_f μ_p hterm_f0 hterm_f Y]
    have hrl : ∀ j, loopRetLaw step_f μ_p j Y = ENNReal.ofReal s_ret * loopContLaw step_f μ_p j Y :=
      fun j => by
        rw [loopRetLaw_eq]
        by_cases hY : Y ∈ Φ.solSet (𝒟.erase c₀)
        · rw [tsum_eq_single Y]
          · rw [hret_pt Y hY Y, ite_eq_left rfl, mul_comm]
          · intro X hXY
            by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
            · rw [hret_pt X hX Y, ite_eq_right (Ne.symm hXY), mul_zero]
            · rw [hsm_p.1 j X hX, zero_mul]
        · rw [hsm_p.1 j Y hY, mul_zero]
          refine tsum_eq_zero_iff.mpr fun X => ?_
          by_cases hX : X ∈ Φ.solSet (𝒟.erase c₀)
          · rw [hret_pt X hX Y, ite_eq_right (fun h : Y = X => hY (h ▸ hX)), mul_zero]
          · rw [hsm_p.1 j X hX, zero_mul]
    simp_rw [hrl]; rw [hsum_occ Y, solMeasurePMF_toReal]
  · simpa only [μ_p, solMeasurePMF_toReal, step_f, ← hdef_f] using hcost.1
  · simpa only [μ_p, solMeasurePMF_toReal, step_f, ← hdef_f] using hcost.2

/-- **Lemma 6.2 (`lem:samp-insert-erase-completed`)**: exactness and efficiency of **Algorithm 4**
(`updatePMF`, `Update`, `alg:samp-update`). Under **Condition 1.1**
(`Φ.SatisfiesCountingLLL 𝒞 p D`) with `1 ≤ D` and maximum constraint width `k`, for every `𝒟 ⊆ 𝒞`
and `c₀ ∈ 𝒟`:
1. `op = true` transports `μ_{𝒟 \ {c₀}}` exactly to `μ_𝒟`;
2. `op = false` transports `μ_𝒟` exactly to `μ_{𝒟 \ {c₀}}`;
3. `HasFiniteCost (updatePMF Φ 𝒟 c₀ op X)` holds for every `op` and `X`;
4. Averaged over the input distribution, `updatePMF` uses `≤ 700` expected oracle queries and
   `≤ 3500 * (k + 1) * (D + 1)^2` expected steps. -/
theorem updatePMF_correctness_and_efficiency (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟, UpdatePMFSpec Φ 𝒟 c₀ D k := by
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟, UpdatePMFSpec Φ 𝒟 c₀ D k by
    intro 𝒟 h𝒟 c₀ hc₀
    exact h 𝒟.card 𝒟 h𝒟 rfl c₀ hc₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hLLL_D : Φ.SatisfiesCountingLLL 𝒟 p D := hLLL.mono h𝒟
    have hk_D : ∀ c ∈ 𝒟, (Φ.vbl c).card ≤ k := fun c hc => hk c (h𝒟 hc)
    have hpos_p : 0 < Φ.partitionFun 𝒟 := Φ.partitionFun_pos_of_countingLLL hLLL_D
    have hpos_m : 0 < Φ.partitionFun (𝒟.erase c₀) :=
      Φ.partitionFun_pos_of_countingLLL (hLLL_D.mono (Finset.erase_subset c₀ 𝒟))
    let childUpd : (ℰ : Finset C) → (d : C) → (op' : Bool) → Assignment V Q →
        CostedPMF (Assignment V Q) := fun ℰ d op' Y =>
      if h : ℰ.card < 𝒟.card ∧ ℰ ⊆ 𝒟 ∧ d ∈ ℰ then updatePMF Φ ℰ d op' Y else costPure Y
    have hchild_eq : ∀ ℰ ⊆ 𝒟, ℰ.card < 𝒟.card → ∀ d ∈ ℰ, ∀ op' X,
        childUpd ℰ d op' X = updatePMF Φ ℰ d op' X := fun ℰ hℰ hlt d hd _ _ =>
      dite_eq_left (⟨hlt, hℰ, hd⟩ : ℰ.card < 𝒟.card ∧ ℰ ⊆ 𝒟 ∧ d ∈ ℰ)
    have hchild_ih :
        ChildUpdOK Φ 𝒟 childUpd 700 (3500 * (((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2)) :=
      { insert_transport := fun ℰ hℰ hlt d hd Y => by
          simpa only [hchild_eq ℰ hℰ hlt d hd] using
            (ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd).insert_transport Y
        remove_transport := fun ℰ hℰ hlt d hd Y => by
          simpa only [hchild_eq ℰ hℰ hlt d hd] using
            (ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd).remove_transport Y
        insert_queries_le := fun ℰ hℰ hlt d hd => by
          simpa only [hchild_eq ℰ hℰ hlt d hd] using
            (ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd).insert_expQueries_le
        insert_steps_le := fun ℰ hℰ hlt d hd => by
          simpa only [hchild_eq ℰ hℰ hlt d hd, mul_assoc] using
            (ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd).insert_expSteps_le
        remove_queries_le := fun ℰ hℰ hlt d hd => by
          simpa only [hchild_eq ℰ hℰ hlt d hd] using
            (ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd).remove_expQueries_le
        remove_steps_le := fun ℰ hℰ hlt d hd => by
          simpa only [hchild_eq ℰ hℰ hlt d hd, mul_assoc] using
            (ih ℰ.card (hcard ▸ hlt) ℰ (hℰ.trans h𝒟) rfl d hd).remove_expSteps_le }
    have hchild_fin : ChildUpdFiniteCost childUpd := fun ℰ d op' X => by
      dsimp only [childUpd]; split_ifs with h
      · exact (ih ℰ.card (hcard ▸ h.1) ℰ (h.2.1.trans h𝒟) rfl d h.2.2).finiteCost op' X
      · exact costPure_hasFiniteCost X
    have hpass := updatePassPMF_spec Φ hLLL_D hD hc₀ hk_D childUpd hchild_ih hchild_fin
    have hins := update_insert_branch Φ hLLL_D hD hc₀ hpos_p hpos_m hpass
    have hrem := update_remove_branch Φ hLLL_D hD hc₀ hpos_p hpos_m hpass
    have hdef : ∀ op X, updatePMF Φ 𝒟 c₀ op X =
        iterLoopOrPure (updatePassPMF Φ 𝒟 c₀ op childUpd) (PMF.pure X) X :=
      fun _ _ => by rw [updatePMF]
    exact
      { insert_transport := fun Y => by simp_rw [hdef]; exact hins.transport Y
        remove_transport := fun Y => by simp_rw [hdef]; exact hrem.transport Y
        finiteCost := fun
          | false, X => by rw [hdef]; exact hrem.finiteCost X
          | true, X => by rw [hdef]; exact hins.finiteCost X
        insert_expQueries_le := by simp_rw [hdef]; exact hins.expQueries_le
        insert_expSteps_le := by simp_rw [hdef]; exact hins.expSteps_le
        remove_expQueries_le := by simp_rw [hdef]; exact hrem.expQueries_le
        remove_expSteps_le := by simp_rw [hdef]; exact hrem.expSteps_le }

end Lemma62

/-! ### 3. Theorem 1.4 (`exactSamplerPMF` & `exact_sampling_near_linear_time`) -/

section Theorem14

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
  [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]

/-- Exact uniform CSP sampler (**Theorem 1.4**, `thm:fpaus-sampling-LLL`): draw a uniformly random
assignment `X₀` (charging `0` queries and `|V|` steps) and sequentially insert the constraints of
`𝒞` using **Algorithm 4** (`updatePMF`). -/
@[expose] noncomputable def exactSamplerPMF (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    CostedPMF (Assignment V Q) :=
  let L := 𝒞.sort (· ≤ ·)
  let initPMF : CostedPMF (Assignment V Q) :=
    (uniformPMF (Assignment V Q)).map fun X => ⟨X, 0, Fintype.card V⟩
  let insList : List (Assignment V Q → CostedPMF (Assignment V Q)) :=
    (List.finRange L.length).map fun i =>
      updatePMF Φ ((L.take (i.1 + 1)).toFinset) (L[i.1]'i.2) true
  costBind initPMF (seqKernel insList)

private structure InitSamplerSpec (Φ : CSPFormula V Q C)
    (initPMF : CostedPMF (Assignment V Q)) : Prop where
  prob : ∀ X : Assignment V Q, pmfProb initPMF (fun s => s.val = X) = Φ.solMeasure ∅ X
  finiteCost : HasFiniteCost initPMF
  expQueries : pmfExpQueries initPMF = 0
  expSteps : pmfExpSteps initPMF = (Fintype.card V : ℝ)

omit [Fintype C] [DecidableEq C] [LinearOrder C] in
private lemma initSamplerPMF_spec (Φ : CSPFormula V Q C) :
    InitSamplerSpec Φ ((uniformPMF (Assignment V Q)).map fun X => ⟨X, 0, Fintype.card V⟩) := by
  let gInit : Assignment V Q → CostedOutcome (Assignment V Q) := fun X => ⟨X, 0, Fintype.card V⟩
  let initPMF : CostedPMF (Assignment V Q) := (uniformPMF (Assignment V Q)).map gInit
  have hsol0 : Φ.solSet ∅ = Finset.univ := by ext X; simp [CSPFormula.mem_solSet_iff]
  have hq := pmfExp_map_nonneg (uniformPMF (Assignment V Q)) gInit
    (f := fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable
  have ht := pmfExp_map_nonneg (uniformPMF (Assignment V Q)) gInit
    (f := fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _) (hasSum_fintype _).summable
  refine ⟨fun X => ?_, ⟨hq.1, ht.1⟩, ?_, ?_⟩
  · rw [pmfProb_eq_pmfExp, (pmfExp_map_nonneg (uniformPMF (Assignment V Q)) gInit
      (fun _ => by split_ifs <;> norm_num) (hasSum_fintype _).summable).2, pmfExp_def,
      tsum_fintype, Finset.sum_eq_single X
        (fun _ _ hne => by simp only [Function.comp_apply, gInit, hne, ↓reduceIte, mul_zero])
        (fun h => absurd (Finset.mem_univ X) h)]
    simp only [Function.comp_apply, gInit, ↓reduceIte, mul_one, uniformPMF_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    unfold CSPFormula.solMeasure CSPFormula.partitionFun
    rw [hsol0, ite_eq_left (Finset.mem_univ X), Finset.card_univ, one_div]
  · rw [pmfExpQueries_def, hq.2, pmfExp_def]
    simp only [Function.comp_apply, gInit, Nat.cast_zero, mul_zero, tsum_zero]
  · rw [pmfExpSteps_def, ht.2, pmfExp_def]
    simp only [Function.comp_apply, gInit]
    rw [tsum_mul_right, pmf_toReal_tsum, one_mul]

omit [Fintype C] in
private lemma sort_take_prefix_props (𝒞 : Finset C) (i : Fin (𝒞.sort (· ≤ ·)).length) :
    let L := 𝒞.sort (· ≤ ·)
    L[i.1]'i.2 ∈ (L.take (i.1 + 1)).toFinset ∧
    ((L.take (i.1 + 1)).toFinset).erase (L[i.1]'i.2) = (L.take i.1).toFinset := by
  intro L
  have hnd : L.Nodup := Finset.sort_nodup 𝒞 (· ≤ ·)
  have htake_eq : L.take (i.1 + 1) = L.take i.1 ++ [L[i.1]'i.2] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.2]; rfl
  have hnot : L[i.1]'i.2 ∉ L.take i.1 := fun hm => by
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_take, min_eq_left (le_of_lt i.2)] at hj_lt
    rw [List.getElem_take] at hj_eq
    have := (List.Nodup.getElem_inj_iff hnd).mp hj_eq
    omega
  refine ⟨List.mem_toFinset.mpr (htake_eq ▸ List.mem_append_right _ (List.mem_singleton_self _)),
    ?_⟩
  ext c
  simp only [htake_eq, Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨hne, hc⟩ => hc.elim id (absurd · hne),
    fun hc => ⟨fun he => hnot (he ▸ hc), Or.inl hc⟩⟩

/-- **Theorem 1.4 (`thm:fpaus-sampling-LLL`)**: exact uniform sampling from the solution space of
a CSP satisfying **Condition 1.1** (`cond:sym-counting-LLL`, `1 ≤ D`, width `≤ k`), using
`≤ 700 * |𝒞|` expected oracle queries and `≤ |V| + 3500 * (k + 1) * (D + 1)^2 * |𝒞|` expected
running-time steps. -/
theorem exact_sampling_near_linear_time (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p : ℝ} {D k : ℕ} (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    (∀ Y : Assignment V Q,
      pmfProb (exactSamplerPMF Φ 𝒞) (fun s => s.val = Y) = Φ.solMeasure 𝒞 Y) ∧
    HasFiniteCost (exactSamplerPMF Φ 𝒞) ∧
    pmfExpQueries (exactSamplerPMF Φ 𝒞) ≤ 700 * (𝒞.card : ℝ) ∧
    pmfExpSteps (exactSamplerPMF Φ 𝒞) ≤
      (Fintype.card V : ℝ) + 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2 * (𝒞.card : ℝ) := by
  set L := 𝒞.sort (· ≤ ·)
  have hlen : L.length = 𝒞.card := Finset.length_sort (· ≤ ·)
  have hsub : ∀ j : ℕ, (L.take j).toFinset ⊆ 𝒞 := fun j c hc =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
  have hpos_C : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟 := fun 𝒟 h𝒟 =>
    Φ.partitionFun_pos_of_countingLLL (hLLL.mono h𝒟)
  let insList : List (Assignment V Q → CostedPMF (Assignment V Q)) :=
    (List.finRange L.length).map fun i =>
      updatePMF Φ ((L.take (i.1 + 1)).toFinset) (L[i.1]'i.2) true
  have hins_len : insList.length = L.length := by
    simp only [insList, List.length_map, List.length_finRange]
  let laws : Fin (insList.length + 1) → PMF (Assignment V Q) := fun j =>
    solMeasurePMF Φ ((L.take j.1).toFinset) (hpos_C _ (hsub j.1))
  have hupd := updatePMF_correctness_and_efficiency Φ hLLL hD hk
  have htr := seqKernel_transport insList laws (fun _ => 700)
    (fun _ => 3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2) fun i => by
      have hi_lt : i.1 < L.length := hins_len ▸ i.2
      have hget : insList[i.1]'i.2 =
          updatePMF Φ ((L.take (i.1 + 1)).toFinset) (L[i.1]'hi_lt) true := by
        simp only [insList, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      obtain ⟨hmem, herase⟩ := sort_take_prefix_props 𝒞 ⟨i.1, hi_lt⟩
      have h := hupd _ (hsub _) _ hmem
      refine ⟨fun Y => ?_, fun X => by rw [hget]; exact h.finiteCost true X, ?_, ?_⟩
      · simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc, Fin.val_succ]
        rw [← herase]; exact h.insert_transport Y
      · simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc]
        rw [← herase]; exact h.insert_expQueries_le
      · simp only [hget, laws, solMeasurePMF_toReal, Fin.val_castSucc]
        rw [← herase]; exact h.insert_expSteps_le
  have hlast : (L.take insList.length).toFinset = 𝒞 := by
    rw [hins_len, List.take_length]; ext c; simp [L]
  let initPMF : CostedPMF (Assignment V Q) :=
    (uniformPMF (Assignment V Q)).map fun X => ⟨X, 0, Fintype.card V⟩
  have hinit : InitSamplerSpec Φ initPMF := initSamplerPMF_spec Φ
  have hb := costBind_fintype_spec initPMF (seqKernel insList) hinit.finiteCost htr.finiteCost
  have hdef : exactSamplerPMF Φ 𝒞 = costBind initPMF (seqKernel insList) := rfl
  have hlaw0 : ∀ X, (laws 0 X).toReal = Φ.solMeasure ∅ X := fun X => by
    simp only [laws, Fin.val_zero, List.take_zero, List.toFinset_nil, solMeasurePMF_toReal]
  have hlawL : ∀ Y, (laws (Fin.last insList.length) Y).toReal = Φ.solMeasure 𝒞 Y := fun Y => by
    simp only [laws, Fin.val_last, hlast, solMeasurePMF_toReal]
  have hcsum : ∀ c : ℝ, ∑ _i : Fin insList.length, c = c * (𝒞.card : ℝ) := fun c => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hins_len, hlen]
    ring
  rw [hdef]
  refine ⟨fun Y => ?_, hb.finiteCost, ?_, ?_⟩
  · rw [hb.prob (fun x => x = Y)]; simp_rw [hinit.prob, ← hlaw0]
    exact (htr.transport Y).trans (hlawL Y)
  · rw [hb.expQueries, hinit.expQueries, zero_add]; simp_rw [hinit.prob, ← hlaw0]
    exact htr.expQueries_le.trans_eq (hcsum 700)
  · rw [hb.expSteps, hinit.expSteps]; simp_rw [hinit.prob, ← hlaw0]
    linarith [htr.expSteps_le, hcsum (3500 * ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 2)]

end Theorem14

end Papers.arxiv_2608_08616
