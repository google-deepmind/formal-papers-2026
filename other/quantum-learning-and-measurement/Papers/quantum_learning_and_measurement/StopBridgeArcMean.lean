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

public import Papers.quantum_learning_and_measurement.StopBridgeArcFatou

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

theorem circle_average (u : ℂ → ℝ) :
    circleAverage u 0 1 = (2 * π)⁻¹ * ∫ t, u (circle t) ∂angles := by
  rw [circleAverage,intervalIntegral.integral_of_le (by positivity),smul_eq_mul]
  rfl

theorem radial_average (hr : band r) (u : ℂ → ℝ) :
    (∫ t, radial r t * u (circle t) ∂angles) =
      circleAverage (poissonKernel 0 (r:ℂ) • u) 0 1 / (1-r) := by
  simp only [poisson_radial hr,mul_assoc,circle_average,Pi.mul_apply,smul_eq_mul,
    integral_const_mul]
  ring

theorem band.kernel (hr : band r) :
    ContinuousOn (poissonKernel 0 (r:ℂ)) (sphere 0 |(1:ℝ)|) := by
  apply continuousOn_poissonKernel_sphere
  rw [abs_one,mem_sphere]
  exact (mem_ball.mp hr.ball).ne

theorem radial_integrable {u : ℂ → ℝ} (hr : band r) (h : CircleIntegrable u 0 1) :
    Integrable (fun t => radial r t * u (circle t)) angles := by
  have hh := h.continuousOn_mul hr.kernel
  simp only [poisson_radial hr,mul_assoc]
  exact hh.1.const_mul _

theorem inside.log_integrable (hf : inside f) :
    CircleIntegrable (fun z => log ‖f z‖) 0 1 := by
  apply MeromorphicOn.circleIntegrable_log_norm
  rw [abs_one]
  exact (AnalyticOnNhd.mono hf sphere_subset_closedBall).meromorphicOn

theorem inside.log_measurable (hf : inside f) :
    Measurable (fun t => log ‖f (circle t)‖) := by
  have hh := (AnalyticOnNhd.continuousOn hf).comp_continuous circle_continuous
    (fun t => sphere_subset_closedBall (circle_sphere t))
  exact hh.measurable.norm.log

theorem log_integral (hr : band r) (f : ℂ → ℂ) :
    (∫ t, radial r t * log ‖f (circle t)‖ ∂angles) = logMean f r / (1-r) :=
  radial_average hr (fun z => Real.log ‖f z‖)

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
