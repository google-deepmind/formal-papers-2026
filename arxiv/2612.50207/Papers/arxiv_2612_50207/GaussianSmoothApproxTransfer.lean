/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! # Passing a centered MGF bound to Lipschitz functions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_lipschitz_of_integrable_id {f : E → ℝ} {K : ℝ≥0}
    (hi : Integrable id μ) (hf : LipschitzWith K f) : Integrable f μ := by
  have major : Integrable (fun x : E ↦ (K:ℝ)*‖x‖ + ‖f 0‖) μ :=
    (hi.norm.const_mul _).add (integrable_const _)
  apply major.mono' hf.continuous.aestronglyMeasurable
  filter_upwards with x
  have hl : ‖f x-f 0‖ ≤ (K:ℝ)*‖x‖ := by simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul x 0
  exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add_left hl _)

omit [FiniteDimensional ℝ E] in
/-- A common centered sub-Gaussian bound for smooth Lipschitz functions extends to
all functions with that Lipschitz constant, under any law with finite first moment. -/
theorem centered_subgaussian_of_smooth_approx {K c : ℝ≥0} (hi : Integrable id μ)
    (hs : ∀ g : E → ℝ, ContDiff ℝ 1 g → LipschitzWith K g →
      HasSubgaussianMGF (fun x ↦ g x - ∫ z, g z ∂μ) c μ)
    {f : E → ℝ} (hf : LipschitzWith K f)
    (ha : ∀ r : ℝ, 0 < r → ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith K g ∧
      ∀ x, dist (g x) (f x) ≤ K*r) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ z, f z ∂μ) c μ := by
  let Z (x : E) := f x - ∫ z, f z ∂μ
  have bound (t r : ℝ) (hr : 0 < r) :
      Integrable (fun x ↦ Real.exp (t * Z x)) μ ∧
      mgf Z μ t ≤ Real.exp (|t| * (2*(K:ℝ)*r)) * Real.exp (c*t^2/2) := by
    obtain ⟨g,hgC,hg,hclose⟩ := ha r hr
    have hiF := integrable_lipschitz_of_integrable_id hi hf
    have hiG := integrable_lipschitz_of_integrable_id hi hg
    have hmean : |(∫ z, g z ∂μ) - ∫ z, f z ∂μ| ≤ K*r := by
      rw [← integral_sub hiG hiF, ← Real.norm_eq_abs]
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun x ↦ g x - f x) (ae_of_all μ fun x ↦ hclose x)
    let Y := fun x ↦ g x - ∫ z, g z ∂μ
    let a := Real.exp (|t| * (2*(K:ℝ)*r))
    have hdom (x) : Real.exp (t*Z x) ≤ a * Real.exp (t*Y x) := by
      have hdist : |Z x - Y x| ≤ 2*(K:ℝ)*r := by
        have hd : |f x-g x| ≤ K*r := by simpa only [Real.dist_eq, abs_sub_comm] using hclose x
        calc
          _ = |(f x-g x) + ((∫ z, g z ∂μ) - ∫ z, f z ∂μ)| := by dsimp [Z,Y]; congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hd,hmean])
      change Real.exp (t*Z x) ≤ Real.exp (|t| * (2*(K:ℝ)*r)) * Real.exp (t*Y x)
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [(le_abs_self (t*(Z x-Y x))).trans
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hdist (abs_nonneg t)))]
    have hY := hs g hgC hg
    have hmaj : Integrable (fun x ↦ a * Real.exp (t*Y x)) μ :=
      (hY.integrable_exp_mul t).const_mul _
    have hZ : Integrable (fun x ↦ Real.exp (t*Z x)) μ := by
      apply hmaj.mono' ((Real.continuous_exp.comp (continuous_const.mul
        (hf.continuous.sub continuous_const))).aestronglyMeasurable)
      filter_upwards with x
      change ‖Real.exp (t*Z x)‖ ≤ a * Real.exp (t*Y x)
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hdom x
    refine ⟨hZ, (integral_mono hZ hmaj hdom).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hY.mgf_le t) (Real.exp_nonneg _)
  refine ⟨fun t ↦ (bound t 1 zero_lt_one).1, fun t ↦ ?_⟩
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (|t| * (2*(K:ℝ)*r)) * Real.exp (c*t^2/2)) := by
    fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp (|t| * (2*(K:ℝ)*r)) * Real.exp (c*t^2/2))
      (𝓝[>] 0) (𝓝 (Real.exp (c*t^2/2))) := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with r hr
  exact (bound t r hr).2

end Papers.arxiv_2612_50207
