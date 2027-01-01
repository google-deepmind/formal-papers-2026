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

public import Papers.quantum_learning_and_measurement.StopBridgeScalarKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

/-- `shapeIntegral` is given by `∫ t, radial r t * shape (f (circle t)) ∂angles`. -/
def shapeIntegral (f : ℂ → ℂ) (r : ℝ) :=
  ∫ t, radial r t * shape (f (circle t)) ∂angles

theorem shape_split (f : ℂ → ℂ) (r t : ℝ) :
    radial r t * shape (f (circle t)) =
      radial r t * residual (f (circle t)) +
      2 * (radial r t * (f (circle t)-1).re - radial r t * log ‖f (circle t)‖) := by
  rw [decompose,offset]
  ring

theorem shape_integrable (hf : inside f) (hr : band r) :
    Integrable (fun t => radial r t * shape (f (circle t))) angles := by
  simp only [shape_split]
  exact (error_integrable (AnalyticOnNhd.continuousOn hf) hr).add
    (((offset_integrable hf hr).sub (radial_integrable hr hf.log_integrable)).const_mul 2)

theorem shape_mean (hf : inside f) (hr : band r) (hn : f r ≠ 0) :
    shapeIntegral f r ≤ errorIntegral f r + correction f r := by
  have hi := error_integrable (AnalyticOnNhd.continuousOn hf) hr
  have hj := offset_integrable hf hr
  have hk := radial_integrable hr hf.log_integrable
  simp only [shapeIntegral,shape_split]
  rw [integral_add hi ((hj.sub' hk).const_mul 2),integral_const_mul,integral_sub hj hk,
    real_mean hf hr,log_integral hr,errorIntegral,correction,offset,
    mul_div_assoc,sub_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (jensen hf hr.ball hn)
      (sub_nonneg.mpr hr.2.le)) _) (by norm_num))

theorem analytic_mean (hf : inside f) (hr : band r) (hn : f r ≠ 0) :
    approached (loss f) r ≤ ENNReal.ofReal (errorIntegral f r + correction f r) := by
  have hz := boundary_nonzero hf (ball_subset_closedBall hr.ball) hn
  have hm : loss f ≤ᵐ[angles] (fun t => ENNReal.ofReal (shape (f (circle t)))) := by
    filter_upwards [hz] with t ht
    exact (ite_eq_right ht).le
  have hp : 0 ≤ᵐ[angles] fun t => shape (f (circle t)) := by
    filter_upwards [hz] with t ht
    exact shape_nonneg ht
  refine (approached_mono r hm).trans ?_
  rw [approached_integral hr hp (shape_integrable hf hr)]
  exact ENNReal.ofReal_le_ofReal (shape_mean hf hr hn)

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
