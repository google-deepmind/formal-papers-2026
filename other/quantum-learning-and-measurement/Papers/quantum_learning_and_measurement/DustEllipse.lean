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

public import Papers.quantum_learning_and_measurement.DustIsotropic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact second moment of the east component on the contact ellipse
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

/-- `stretch` is given by `‖endpoint Complex.I‖^2/detPlane^3`. -/
def stretch := ‖endpoint Complex.I‖^2/detPlane^3

theorem position_component (z : ℂ) :
    wedge (transport z) (endpoint Complex.I) = detPlane*z.re := by
  have hv : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul]
  have ht : transport z = z.re • endpoint 1 + z.im • endpoint Complex.I := by
    conv_lhs => rw [hv,map_add,map_smul,map_smul]
    rfl
  rw [ht,plane_formula]
  simp only [wedge,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem transport_integral (r : ℝ) {f : ℂ → ℝ} (hc : Continuous f) :
    (∫ z in meets r, f (transport z)) = detPlane⁻¹ * ∫ z in reference r, f z := by
  have hp : LinearMap.det transport ≠ 0 := area_positive.ne'
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  have h := setIntegral_map (μ := volume) (g := transport) hm hc.aestronglyMeasurable
    transport.continuous_of_finiteDimensional.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hp,Measure.restrict_smul,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,← detPlane,
    abs_of_pos (inv_pos.mpr area_positive)] at h
  exact h.symm

theorem moment_ellipse (hr : 0 < r) :
    (∫ z in meets r, z.re^2) = stretch*(π*r^4/4) := by
  have he := transport_integral r (wedge_cont (endpoint Complex.I))
  simp only [position_component,mul_pow,integral_const_mul,wedge_moment hr] at he
  have hp := area_positive
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [he]
  unfold stretch
  field_simp

theorem moment_east (hr : 0 < r) :
    (∫ z in reference r, z.re^2) = π*r^4/4 := by
  simpa [wedge] using wedge_moment hr Complex.I

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
