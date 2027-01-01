/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeLocalEstimate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

/-- `kernel` is given by `(2*π)⁻¹ * poissonKernel 0 w (circle t)`. -/
def kernel (w : ℂ) (t : ℝ) := (2*π)⁻¹ * poissonKernel 0 w (circle t)

/-- `mean` is given by `∫⁻ t, ENNReal.ofReal (kernel w t) * F (circle t) ∂angles`. -/
def mean (w : ℂ) (F : ℂ → ℝ≥0∞) :=
  ∫⁻ t, ENNReal.ofReal (kernel w t) * F (circle t) ∂angles

theorem kernel_positive (hw : w ∈ ball (0 : ℂ) 1) (t : ℝ) : 0 ≤ kernel w t := by
  rw [kernel,poissonKernel_def,sub_zero,sub_zero,circle_norm,one_pow]
  rw [mem_ball,dist_zero_right] at hw
  have hp := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw.le (n:=2))
  positivity

theorem kernel_continuous (hw : w ∈ ball (0 : ℂ) 1) : Continuous (kernel w) := by
  have hh : ContinuousOn (poissonKernel 0 w) (sphere 0 |(1:ℝ)|) :=
    continuousOn_poissonKernel_sphere (by rw [abs_one,mem_sphere];exact (mem_ball.mp hw).ne)
  rw [abs_one] at hh
  exact continuous_const.mul (hh.comp_continuous circle_continuous circle_sphere)

theorem kernel_integrable (hw : w ∈ ball (0 : ℂ) 1)
    {F : ℂ → ℝ} (hf : ContinuousOn F (closedBall 0 1)) :
    Integrable (fun t => kernel w t * F (circle t)) angles := by
  have hh := hf.comp_continuous circle_continuous (fun t => sphere_subset_closedBall (circle_sphere
      t))
  exact ((kernel_continuous hw).mul hh).intervalIntegrable _ _ |>.1

theorem support_identity (hw : w ∈ ball (0 : ℂ) 1)
    {F : ℂ → ℝ} (hf : HarmonicOnNhd F (closedBall 0 1)) :
    (∫ t, kernel w t * F (circle t) ∂angles) = F w := by
  have hh := hf.circleAverage_poissonKernel_smul hw
  rw [circle_average] at hh
  simpa only [kernel,mul_assoc,integral_const_mul,Pi.mul_apply,smul_eq_mul] using hh

theorem mean_integral (hw : w ∈ ball (0 : ℂ) 1)
    {F : ℂ → ℝ} (hf : ContinuousOn F (closedBall 0 1)) (hp : ∀ z, 0 ≤ F z) :
    mean w (fun z => ENNReal.ofReal (F z)) =
      ENNReal.ofReal (∫ t, kernel w t * F (circle t) ∂angles) := by
  rw [ofReal_integral_eq_lintegral_ofReal (kernel_integrable hw hf)
    (.of_forall fun t => mul_nonneg (kernel_positive hw t) (hp _))]
  simp only [mean,ENNReal.ofReal_mul (kernel_positive hw _)]

theorem kernel_mass (hw : w ∈ ball (0 : ℂ) 1) : ∫⁻ t, ENNReal.ofReal (kernel w t) ∂angles = 1 := by
  have he : HarmonicOnNhd (fun _ : ℂ => (1:ℝ)) (closedBall 0 1) := by
    intro z _
    exact (analyticAt_const (𝕜:=ℂ) (v:=(1:ℂ))).harmonicAt_re
  have h := mean_integral hw (F:=fun _ => 1) continuousOn_const (fun _ => zero_le_one)
  rw [support_identity hw he] at h
  simpa only [mean,ENNReal.ofReal_one,mul_one] using h

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
