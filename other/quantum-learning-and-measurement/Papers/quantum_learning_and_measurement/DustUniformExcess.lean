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

public import Papers.quantum_learning_and_measurement.DustUniformRadius

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform error in the positive part of the radial excess
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

open scoped Real

theorem reciprocal_error {x y : ℝ} (hx : 9 / 16 ≤ x)
    (hl : |x - 1 + y| ≤ 5 * p.ξ ^ 2) (hu : |x - 1| ≤ 9 / 4 * p.ξ) :
    |x⁻¹ - 1 - y| ≤ 14*p.ξ^2 := by
  have hp : 0 < x := by linarith
  have he : x⁻¹ - 1 - y = (x-1)^2/x - (x-1+y) := by field_simp; ring
  rw [he]
  apply (abs_sub _ _).trans
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hu'
  have hr : |(x-1)^2/x| ≤ 9*p.ξ^2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hp]
    linarith only [hu',mul_le_mul_of_nonneg_left hx (sq_nonneg p.ξ)]
  linarith only [hr,hl]

/-- `linearExcess` is given by `max (2*p.magnitude*Real.cos (2*θ)) 0`. -/
def linearExcess (θ : ℝ) := max (2*p.magnitude*Real.cos (2*θ)) 0

theorem excess_error (θ : ℝ) : |p.radialExcess p.axis θ - p.linearExcess θ| ≤ 14*p.ξ^2 := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  exact p.reciprocal_error (p.ray_square p.axis θ).1 (p.radial_miss θ) (p.ray_square p.axis θ).2

theorem along_cont (a : Circle) : Continuous (p.along a) := by
  have hc := p.transport.continuous_of_finiteDimensional
  unfold along ray
  fun_prop

theorem excess_cont (a : Circle) : Continuous (p.radialExcess a) := by
  exact (((((p.along_cont a).pow 2).inv₀ (fun θ => pow_ne_zero _ (p.along_pos a θ).ne')).sub
    continuous_const).max continuous_const)
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
