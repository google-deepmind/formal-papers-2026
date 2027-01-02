/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleOptimality
public import Papers.arxiv_2612_50207.GaussianCompactScoreLimits
public import Papers.arxiv_2612_50207.SphericalOracleUnitAction
public import Papers.arxiv_2612_50207.OracleDecisionBounds
public import Papers.arxiv_2612_50207.OracleMinimaxLimit
public import Papers.arxiv_2612_50207.OracleScoreIdentity
import Mathlib.Tactic

/-! # The limiting score of a fixed ridge rule is bounded by the oracle value -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp NormedSpace
open scoped Topology RealInnerProductSpace

/-- Leading direction at the fixed penalty pair. -/
noncomputable def fixedDirection (n p q : ℕ) (z : ℝ × ℝ) (d : SphericalSample n p q) :=
  selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE (by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega))
    (empiricalGram (fun i ↦ (d i).ofLp))

/-- Pair of directions at the fixed penalty pair. -/
noncomputable def fixedAction (n p q : ℕ) (z : ℝ × ℝ) (d : SphericalSample n p q) :
    SphericalParameters p q :=
  let w := fixedDirection n p q z d
  let x := toLp 2 (w ∘ Sum.inl)
  let y := toLp 2 (w ∘ Sum.inr)
  (⟨unitBlock x, mem_sphere_zero_iff_norm.mpr (norm_unitBlock x)⟩,
   ⟨unitBlock y, mem_sphere_zero_iff_norm.mpr (norm_unitBlock y)⟩)

theorem measurable_fixedAction (n p q : ℕ) (z : ℝ × ℝ) : Measurable (fixedAction n p q z) := by
  let D := SphericalSample n p q
  have hS : Continuous (fun d : D ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : D ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
    fun_prop
  have hw : Measurable (fixedDirection n p q z) :=
    (measurable_selectedRidgeDirection _ _ _).comp hS.measurable
  have block {j : ℕ} (f : Fin (j+1) → Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun d : D ↦ unitBlock (toLp 2 (fixedDirection n p q z d ∘ f))) :=
    (measurable_unitBlock j).comp ((MeasurableEquiv.toLp 2 (Fin (j+1) → ℝ)).measurable.comp
      (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hw))
  exact (block Sum.inl).subtype_mk.prodMk (block Sum.inr).subtype_mk

theorem score_le_completed (n p q : ℕ) (ρ : ℝ) (z : ℝ × ℝ) (d : SphericalSample n p q)
    (θ : SphericalParameters p q) :
    let w := fixedDirection n p q z d
    scoreCorrSq 1 (ρ • vecMulVec θ.1.val.ofLp θ.2.val.ofLp) 1 (w ∘ Sum.inl) (w ∘ Sum.inr) ≤
      ρ^2 * sphericalAlignmentUtility (fixedAction n p q z d) θ := by
  intro w
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  let x := toLp 2 a
  let y := toLp 2 b
  have eqn : scoreCorrSq 1 (ρ • vecMulVec θ.1.val.ofLp θ.2.val.ofLp) 1 a b =
      ρ^2 * (⟪normalize x,θ.1.val⟫^2 * ⟪normalize y,θ.2.val⟫^2) := by
    dsimp only [x,y]
    rw [← sq_dot_div_eq_normalized_inner_sq, ← sq_dot_div_eq_normalized_inner_sq]
    simp only [scoreCorrSq, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_smul]
    change (ρ * ((a ⬝ᵥ θ.1.val.ofLp) * (θ.2.val.ofLp ⬝ᵥ b))) ^ 2 / _ = _
    rw [dotProduct_comm θ.2.val.ofLp b]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  change scoreCorrSq _ _ _ a b ≤ _
  rw [eqn]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
  change _ ≤ ⟪unitBlock x,θ.1.val⟫^2 * ⟪unitBlock y,θ.2.val⟫^2
  by_cases hx : x = 0
  · simp only [hx, normalize_zero_eq_zero, inner_zero_left, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  by_cases hy : y = 0
  · simp only [hy, normalize_zero_eq_zero, inner_zero_left, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  simp [unitBlock, hx, hy]

/-- At any positive penalty pair, the limiting fresh-score squared correlation cannot exceed
the limiting decision value of Theorem 4.1 multiplied by the squared signal strength. -/
theorem limitingScoreCorrSq_le_oracle
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k U : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n : ℕ ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    (hD : SphericalOracleDecisionLimits p q ρ false U) {z : ℝ × ℝ}
    (hx : 0 < z.1) (hy : 0 < z.2) : limitingScoreCorrSq g k ρ z ≤ ρ^2 * U := by
  classical
  let L := limitingScoreCorrSq g k ρ z
  let C := 1 + |L|
  have hC : 0 < C := by dsimp [C]; positivity
  have hρ₂ : 0 < ρ^2 := sq_pos_of_pos hρ
  let a n := fixedAction n (p n) (q n) z
  let F n (θ : SphericalParameters (p n) (q n)) := sphericalFixedRuleUtility n (p n) (q n) ρ false (a n) θ
  have allDir (θ : ∀ n, SphericalParameters (p n) (q n)) (b : ℝ) (hb : b < L) :
      ∀ᶠ n in atTop, b ≤ ρ^2 * F n (θ n) := by
    let P n := sphericalSamplingKernel n (p n) (q n) ρ (θ n)
    let V n (d : SphericalSample n (p n) (q n)) := sphericalAlignmentUtility (a n d) (θ n)
    -- Completing a zero coefficient block can only increase the utility. Its shortfall
    -- below the limiting score is therefore enough for a lower bound on expected utility.
    let D n (d : SphericalSample n (p n) (q n)) := max 0 (L - ρ^2 * V n d) / C
    have hm n : Measurable (V n) := measurable_alignment (measurable_fixedAction ..) measurable_const
    have hu n d : V n d ∈ Icc (0:ℝ) 1 := alignment_bounds _ _
    have hDm n : Measurable (D n) :=
      (measurable_const.max (measurable_const.sub (measurable_const.mul (hm n)))).div_const _
    have hDb n d : D n d ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (le_max_left ..) hC.le, (div_le_iff₀ hC).mpr ?_⟩
      rw [one_mul]
      exact max_le hC.le ((sub_le_self _ (mul_nonneg hρ₂.le (hu n d).1)).trans
        ((le_abs_self L).trans (by dsimp [C]; linarith)))
    have ha : |ρ| < 1 := by simpa only [abs_of_pos hρ] using hρ₁
    have hz : ({z} : Set (ℝ × ℝ)) ⊆ Ioi 0 ×ˢ Ioi 0 := by rintro _ rfl; exact ⟨hx,hy⟩
    have fit := (gaussian_paired_score_limits_uniform_on_compacts hFSW P
      (fun _ i d ↦ d i) (fun _ ↦ 0) (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val)
      (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
      (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) ha
      (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
      (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2)
      hg hk hp hq isCompact_singleton hz).1
    have prob : TendsToZeroInProbability P D := by
      intro ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (fit _ (mul_pos hε hC))
        (fun _ ↦ zero_le)
      intro n
      apply measure_mono
      intro d hd
      let w := fixedDirection n (p n) (q n) z d
      refine ⟨false,z,rfl,w,?_,Or.inr ?_⟩
      · simp only [ccaAnalysisRows, Bool.false_eq_true, ite_false, sub_zero]
        exact selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _) _ hx hy
      · let Q := scoreCorrSq 1 (ρ • vecMulVec (θ n).1.val.ofLp (θ n).2.val.ofLp) 1
          (w ∘ Sum.inl) (w ∘ Sum.inr)
        change ε * C ≤ |Q-L|
        change ε ≤ |D n d| at hd
        rw [abs_of_nonneg (hDb n d).1] at hd
        have hh := (le_div_iff₀ hC).mp hd
        rcases le_max_iff.mp hh with bad | good
        · exact ((mul_pos hε hC).not_ge bad).elim
        have hub : Q ≤ ρ^2*V n d := score_le_completed n (p n) (q n) ρ z d (θ n)
        rw [abs_sub_comm]
        exact (good.trans (sub_le_sub_left hub _)).trans (le_abs_self _)
    have mean := trueOverlap_mean_of_bounded_tendsToZero P D hDm hDb prob
    filter_upwards [mean.eventually_lt_const (div_pos (sub_pos.mpr hb) hC)] with n hn
    have int {f : SphericalSample n (p n) (q n) → ℝ} (hm' : Measurable f)
        (hb' : ∀ d, f d ∈ Icc (0:ℝ) 1) : Integrable f (P n) :=
      Integrable.of_bound hm'.aestronglyMeasurable 1 (.of_forall fun d ↦
        (Real.norm_of_nonneg (hb' d).1).trans_le (hb' d).2)
    have h := integral_mono (μ := P n) (f := fun _ ↦ L) (integrable_const _)
      (((int (hm n) (hu n)).const_mul (ρ^2)).add ((int (hDm n) (hDb n)).const_mul C))
      (fun d ↦ by
        change L ≤ ρ^2 * V n d + C * (max 0 (L-ρ^2*V n d)/C)
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC.ne']
        linarith only [le_max_right 0 (L-ρ^2*V n d)])
    change (∫ _, L ∂P n) ≤ ∫ d, ρ^2 * V n d + C * D n d ∂P n at h
    rw [integral_add ((int (hm n) (hu n)).const_mul _) ((int (hDm n) (hDb n)).const_mul _),
      integral_const_mul, integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    have hF : F n (θ n) = ∫ d, V n d ∂P n := by simp [F,sphericalFixedRuleUtility,V,P]
    rw [hF]
    have hsmall := (lt_div_iff₀ hC).mp hn
    linarith only [h, hsmall, mul_comm (∫ d, D n d ∂P n) C]
  by_contra! hbad
  change ρ^2 * U < L at hbad
  let b := (L + ρ^2 * U)/2
  have hb : b < L := by dsimp [b]; linarith
  have hb' : U < b/ρ^2 := (lt_div_iff₀ hρ₂).mpr (by dsimp [b]; nlinarith only [hbad])
  -- Any failure of uniformity selects a deterministic sequence of population directions.
  let θ (n : ℕ) : SphericalParameters (p n) (q n) :=
    if h : ∃ θ, ρ^2*F n θ < b then h.choose else Classical.arbitrary _
  obtain ⟨n,hn,hv⟩ := ((allDir θ b hb).and
    (hD.2.1.eventually_const_lt (show 1-b/ρ^2 < 1-U by linarith))).exists
  have every (v : SphericalParameters (p n) (q n)) : b/ρ^2 ≤ F n v := by
    apply (div_le_iff₀ hρ₂).mpr
    rw [mul_comm]
    by_contra! h
    have ex : ∃ v, ρ^2*F n v < b := ⟨v,h⟩
    exact hn.not_gt (by simpa only [θ,dite_eq_left ex] using ex.choose_spec)
  let R := SphericalRandomizedRule.ofDeterministic (a n) (measurable_fixedAction ..)
  have worst : sphericalWorstLoss n (p n) (q n) ρ false R ≤ 1-b/ρ^2 := by
    apply ciSup_le
    intro v
    rw [pure_fixed]
    exact sub_le_sub_left (every v) _
  have lower : BddBelow (range (sphericalWorstLoss n (p n) (q n) ρ false)) :=
    ⟨_,by rintro _ ⟨rule,rfl⟩; exact worst_lower n (p n) (q n) ρ false rule⟩
  exact hv.not_ge ((ciInf_le lower R).trans worst)

end Papers.arxiv_2612_50207.SphericalDesign
