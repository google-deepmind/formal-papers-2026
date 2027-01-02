/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleFreshScoreLimit
public import Papers.arxiv_2612_50207.SubcriticalOracleFreshScore
public import Papers.arxiv_2612_50207.SphericalSupercriticalOracleRegret
import Mathlib.Tactic

/-! # The sharp expected posterior utility in the strict regimes of Theorem 4.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set SphericalDesign
open scoped Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)
local notation "Q[" n "," p "," q "," ρ "," c "]" =>
  (fun z : SphericalSample n p q × SphericalParameters p q ↦
    sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c (Prod.fst z)) (Prod.snd z))
attribute [local irreducible] sphericalOracleFreshScoreSquaredCorrelation sphericalOracleSquaredOverlaps

theorem prior_score_measurable (n p q : ℕ) (ρ : ℝ) (c : Bool) :
    Measurable Q[n,p,q,ρ,c] :=
  (measurable_sphericalOracleFreshScoreSquaredCorrelation n p q ρ).comp
    (((measurable_sphericalAnalysisSample n p q c).comp measurable_fst).prodMk measurable_snd)

theorem prior_score_unit (n p q : ℕ) {ρ : ℝ} (ha : |ρ| ≤ 1) (c : Bool)
    (z : SphericalSample n p q × SphericalParameters p q) : Q[n,p,q,ρ,c] z ∈ Icc 0 1 := by
  have h := sphericalOracleSquaredOverlaps_mem_unit n p q ρ (sphericalAnalysisSample c z.1) z.2
  change sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c z.1) z.2 ∈ Icc 0 1
  rw [sphericalOracleFreshScoreSquaredCorrelation_eq]
  have hr := (sq_le_one_iff_abs_le_one ρ).mpr ha
  refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) h.1.1) h.2.1, ?_⟩
  exact (mul_le_of_le_one_left h.2.1 ((mul_le_of_le_one_left h.1.1 hr).trans h.1.2)).trans h.2.2

theorem score_mean_of_mean_square (p q : ℕ → ℕ) {ρ : ℝ} (ha : |ρ| ≤ 1)
    (c : Bool) (t : ℝ) (ht : t ∈ Icc 0 1)
    (h : Tendsto (fun n ↦ ∫ z, (Q[n,p n,q n,ρ,c] z-t)^2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, Q[n,p n,q n,ρ,c] z ∂J[n,p n,q n,ρ]) atTop (𝓝 t) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  rw [Real.sqrt_zero] at hs
  rw [Metric.tendsto_nhds] at hs ⊢
  intro ε hε
  filter_upwards [hs ε hε] with n hn
  let μ := J[n,p n,q n,ρ]
  let F := Q[n,p n,q n,ρ,c]
  have hm : Measurable F := prior_score_measurable n (p n) (q n) ρ c
  have hu (z) : F z ∈ Icc 0 1 := prior_score_unit n (p n) (q n) ha c z
  have hi : Integrable F μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hu z).1]; exact (hu z).2)
  have h2 : Integrable (fun z ↦ (F z-t)^2) μ := by
    apply Integrable.of_bound ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable 1
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),sq_le_one_iff_abs_le_one,abs_le]
    change -1 ≤ F z - t ∧ F z - t ≤ 1
    constructor <;> linarith [(hu z).1,(hu z).2,ht.1,ht.2]
  have hh := (integrable_sqrt_mean_le μ _ h2 fun _ ↦ sq_nonneg _).2
  simp only [Real.sqrt_sq_eq_abs] at hh
  change dist (Real.sqrt (∫ z, (F z-t)^2 ∂μ)) 0 < ε at hn
  rw [Real.dist_eq,sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  change dist (∫ z, F z ∂μ) t < ε
  have hav : (∫ _ : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n), t ∂μ) = t := by simp
  rw [Real.dist_eq, ← hav, ← integral_sub hi (integrable_const _)]
  exact lt_of_le_of_lt ((abs_integral_le_integral_abs).trans hh) hn

section Limits
variable (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
include hFSW hρ hρ₁ hg hk hp hq

/-- Under the spherical prior, the mean oracle score divided by ρ² tends to the
product of the informative overlaps for either centering convention. -/
theorem spherical_supercritical_prior_score_div_mean {X Y : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) :
    Tendsto (fun n ↦ (∫ z, Q[n,p n,q n,ρ,c] z ∂J[n,p n,q n,ρ]) / ρ^2) atTop (𝓝 (X*Y)) := by
  have ha := (abs_of_pos hρ).trans_le hρ₁.le
  have ht : ρ^2*X*Y ∈ Icc 0 1 :=
    ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hX.1.le) hY.1.le,
      (mul_le_of_le_one_left hY.1.le ((mul_le_of_le_one_left hX.1.le
        ((sq_le_one_iff_abs_le_one _).mpr ha)).trans hX.2.le)).trans hY.2.le⟩
  have h := (score_mean_of_mean_square p q ha c _ ht
    (spherical_prior_oracle_fresh_score_mean_square hFSW p q hρ hρ₁ hg hk hp hq hX hY he c)).div_const (ρ^2)
  rwa [show ρ^2*X*Y/ρ^2 = X*Y by rw [mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hρ.ne')]] at h

/-- Below threshold, the prior expected oracle utility tends to zero, written as the
mean fresh-score squared correlation divided by the squared signal strength. -/
theorem spherical_subcritical_prior_score_div_mean (ht : (ρ^2)^2 < g*k) (c : Bool) :
    Tendsto (fun n ↦ (∫ z, Q[n,p n,q n,ρ,c] z ∂J[n,p n,q n,ρ]) / ρ^2) atTop (𝓝 0) := by
  have h := spherical_prior_subcritical_oracle_fresh_score_mean_square
    hFSW p q hρ.le hρ₁ hg hk hp hq ht c
  have he := score_mean_of_mean_square p q ((abs_of_pos hρ).trans_le hρ₁.le) c 0 ⟨le_rfl,zero_le_one⟩
    (by simpa only [sub_zero] using h)
  simpa only [zero_div] using he.div_const (ρ^2)

end Limits

theorem posterior_value_split (n p q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ d, sphericalOptimalUtility n p q ρ d ∂sphericalDataLaw n p q ρ) =
    (∫ d, sphericalOracleRegret n p q ρ d ∂sphericalDataLaw n p q ρ) +
      (∫ z, Q[n,p,q,ρ,false] z ∂J[n,p,q,ρ]) / ρ^2 := by
  let μ := J[n,p,q,ρ]
  let O := Function.uncurry (sphericalOracleSquaredOverlaps n p q ρ)
  let U := fun z ↦ (O z).1 * (O z).2
  have hm : Measurable O := measurable_sphericalOracleSquaredOverlaps n p q ρ
  have hU : Integrable U μ := by
    refine Integrable.of_bound (hm.fst.mul hm.snd).aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
    have hu := sphericalOracleSquaredOverlaps_mem_unit n p q ρ z.1 z.2
    change (O z).1 ∈ Icc 0 1 ∧ (O z).2 ∈ Icc 0 1 at hu
    change ‖(O z).1 * (O z).2‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg hu.1.1 hu.2.1)]
    exact (mul_le_of_le_one_left hu.2.1 hu.1.2).trans hu.2.2
  let V := sphericalOptimalUtility n p q ρ
  have hi : Integrable V μ.fst := by
    apply Integrable.of_bound (measurable_sphericalOptimalUtility n p q ρ).aestronglyMeasurable 1
    refine .of_forall fun d ↦ ?_
    have h := sphericalOptimalUtility_mem_Icc n p q ρ d
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hscore : Q[n,p,q,ρ,false] = fun z ↦ ρ^2 * U z := by
    funext z
    simp only [sphericalAnalysisSample_false,sphericalOracleFreshScoreSquaredCorrelation_eq,mul_assoc]
    rfl
  rw [hscore,integral_const_mul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hρ.ne')]
  rw [← Measure.integral_condKernel hU]
  have hreg : sphericalOracleRegret n p q ρ = fun d ↦ V d - ∫ θ, U (d,θ) ∂μ.condKernel d := by
    funext d
    simp only [U,O,Function.uncurry_apply_pair,sphericalOracleSquaredOverlaps]
    rfl
  rw [hreg]
  change (∫ d, V d ∂μ.fst) = (∫ d, V d - (∫ θ, U (d,θ) ∂μ.condKernel d) ∂μ.fst) + _
  rw [integral_sub hi hU.integral_condKernel,sub_add_cancel]

/-- The mean optimum of the posterior given the full observations tends to θₓθᵧ.
It therefore bounds competitors using either the raw or the centered observations
at the same asymptotic value. -/
theorem spherical_supercritical_expected_posterior_value
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (ht : g*k < (ρ^2)^2) :
    Tendsto (fun n ↦ ∫ d, sphericalOptimalUtility n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 (X*Y)) := by
  have hR := (spherical_prior_supercritical_expected_oracle_regret hFSW p q
    hρ hρ₁ hg hk hp hq ht).2
  have hU := spherical_supercritical_prior_score_div_mean hFSW p q hρ hρ₁ hg hk hp hq hX hY he false
  have h := hR.add hU
  rw [zero_add] at h
  exact h.congr (fun n ↦ (posterior_value_split n (p n) (q n) hρ).symm)

end Papers.arxiv_2612_50207
