/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
import Mathlib.Tactic

/-! # Expected optimal posterior utility below the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable (n p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "Post" => Measure.condKernel (dataParameterLaw (sphericalDirectionPrior p q)
  (sphericalSamplingKernel n p q ρ))

/-- The best conditional expected product of squared alignments, given the observed rows. -/
noncomputable abbrev sphericalOptimalUtility (d : D) : ℝ :=
  posteriorOptimalUtility (Post d) U V

/-- The posterior optimum is a utility in the unit interval for every observation. -/
theorem sphericalOptimalUtility_mem_Icc (d : D) : sphericalOptimalUtility n p q ρ d ∈ Icc 0 1 := by
  let := sphericalActions_nonempty p q
  obtain ⟨a,b⟩ := sphericalActions_nonempty p q
  have h := posteriorUtility_le_optimal (Post d) U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    a.val b.val a.property b.property
  exact ⟨(integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans h,
    ciSup_le (sphericalUtility_le_one p q (Post d))⟩

/-- Lemma A.1 bounds every action at once when the least eigenvalue is at least `c>0`. -/
theorem sphericalOptimalUtility_le_residual_div (d : D) {c : ℝ} (hc : 0 < c)
    (hκ : c ≤ (sphericalPosteriorLowEigenvalues n p q ρ d).1) :
    sphericalOptimalUtility n p q ρ d ≤ sphericalPosteriorResidual n p q ρ d / c := by
  let Z := fun i ↦ (d i).ofLp
  let S := empiricalGram Z
  let γx := ((p + 1 : ℕ) : ℝ) / n
  let γy := ((q + 1 : ℕ) : ℝ) / n
  have hS := (empiricalGram_posSemidef Z).isHermitian
  have hK := posteriorOracleMatrix_isHermitian S hS γx γy ρ
  have hleast := isLeast_spectrum_last_eigenvalue _ hK (by simp)
  exact posterior_conditional_full_gap (Post d) U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property) S hS γx γy ρ hc
    (fun i ↦ (hκ.trans (hleast.2 (hK.eigenvalues_mem_spectrum_real i))).trans (le_abs_self _))

/-- Off the event where Lemma A.1 applies, the utility is at most one. -/
theorem spherical_expected_optimal_utility_le (hρ : |ρ| < 1) {c : ℝ} (hc : 0 < c) :
    let P := sphericalDataLaw n p q ρ
    (∫ d, sphericalOptimalUtility n p q ρ d ∂P) ≤
      (∫ d, sphericalPosteriorResidual n p q ρ d ∂P) / c +
        P.real {d | (sphericalPosteriorLowEigenvalues n p q ρ d).1 ≤ c} := by
  classical
  intro P
  let B := {d : D | (sphericalPosteriorLowEigenvalues n p q ρ d).1 ≤ c}
  let T := toMeasurable P B
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  let I := T.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable I P := (integrable_const _).indicator hT
  have hd : Integrable (fun d ↦ sphericalPosteriorResidual n p q ρ d / c) P :=
    (integrable_sphericalPosteriorResidual n p q ρ hρ).div_const c
  have hle : (∫ d, sphericalOptimalUtility n p q ρ d ∂P) ≤
      ∫ d, sphericalPosteriorResidual n p q ρ d / c + I d ∂P := by
    apply integral_mono_of_nonneg (.of_forall fun d ↦ (sphericalOptimalUtility_mem_Icc n p q ρ d).1)
      (hd.add hi)
    apply Eventually.of_forall
    intro d
    change sphericalOptimalUtility n p q ρ d ≤ sphericalPosteriorResidual n p q ρ d / c + I d
    by_cases h : d ∈ T
    · rw [show I d = 1 from indicator_of_mem h _]
      exact (sphericalOptimalUtility_mem_Icc n p q ρ d).2.trans
        (le_add_of_nonneg_left (div_nonneg (sphericalPosteriorResidual_nonneg _ _ _ _ _) hc.le))
    · rw [show I d = 0 from indicator_of_notMem h _, add_zero]
      have h' : d ∉ B := fun h' ↦ h (subset_toMeasurable P B h')
      exact sphericalOptimalUtility_le_residual_div n p q ρ d hc (lt_of_not_ge h').le
  rw [integral_add hd hi, integral_div] at hle
  simpa [I, integral_indicator hT, T, B, measureReal_def] using hle

/-- The residual mean bound in (A.3) makes the contribution from the gap event explicit. -/
theorem spherical_expected_optimal_utility_le_explicit (hn : 0 < n) (hρ : |ρ| < 1)
    {c : ℝ} (hc : 0 < c) :
    let P := sphericalDataLaw n p q ρ
    (∫ d, sphericalOptimalUtility n p q ρ d ∂P) ≤
      (2 / (n : ℝ) + 2 * Real.sqrt (ρ^2 / (n * (1-ρ^2)))) / c +
        P.real {d | (sphericalPosteriorLowEigenvalues n p q ρ d).1 ≤ c} := by
  exact (spherical_expected_optimal_utility_le n p q ρ hρ hc).trans
    (add_le_add (div_le_div_of_nonneg_right
      (spherical_gaussian_mean_posterior_residual_le n p q ρ hn hρ).2 hc.le) le_rfl)

/-- If the least posterior eigenvalue exceeds a fixed positive threshold with probability
tending to one, the expected optimal utility tends to zero under the spherical prior. -/
theorem spherical_expected_optimal_utility_tendsto_zero_of_floor (p q : ℕ → ℕ) (ρ : ℝ)
    (hρ : |ρ| < 1) {c : ℝ} (hc : 0 < c)
    (hfloor : Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ
      {d | (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d).1 ≤ c}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ d, sphericalOptimalUtility n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0) := by
  have hd := (spherical_gaussian_mean_residual_tendsto_zero p q ρ hρ).div_const c
  have hp := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ _)).mpr hfloor
  apply squeeze_zero (fun n ↦ integral_nonneg fun d ↦
    (sphericalOptimalUtility_mem_Icc n (p n) (q n) ρ d).1)
    (fun n ↦ spherical_expected_optimal_utility_le n (p n) (q n) ρ hρ hc)
  simpa [measureReal_def] using hd.add hp

end Papers.arxiv_2612_50207
