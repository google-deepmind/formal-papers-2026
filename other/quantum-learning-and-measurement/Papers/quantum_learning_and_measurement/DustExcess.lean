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

public import Papers.quantum_learning_and_measurement.DustRadius

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the radial length to the area in a direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

theorem reciprocal_error {x y : ℝ} (hx : 1 / 4 ≤ x)
    (hl : |x - 1 + y| ≤ 2 / 10 ^ 63) (hu : |x - 1| ≤ 5 / 10 ^ 34) :
    |x⁻¹ - 1 - y| ≤ 3/10^63 := by
  have hp : 0 < x := by linarith
  have he : x⁻¹ - 1 - y = (x-1)^2/x - (x-1+y) := by field_simp; ring
  rw [he]
  apply (abs_sub _ _).trans
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hu'
  have hr : |(x-1)^2/x| ≤ 1/10^63 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hp]
    linarith only [hu',hx]
  linarith only [hr,hl]

/-- `linearExcess` is given by `max (2*magnitude*Real.cos (2*θ)) 0`. -/
def linearExcess (θ : ℝ) := max (2*magnitude*Real.cos (2*θ)) 0

theorem excess_error (θ : ℝ) : |radialExcess axis θ - linearExcess θ| ≤ 3/10^63 := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply reciprocal_error _ (radial_miss θ).1 (radial_miss θ).2
  have h := pow_le_pow_left₀ (by norm_num) (along_lower axis θ) 2
  norm_num at h
  exact h

theorem along_cont (a : Circle) : Continuous (along a) := by
  have hc := transport.continuous_of_finiteDimensional
  unfold along ray
  fun_prop

theorem excess_cont (a : Circle) : Continuous (radialExcess a) := by
  exact (((((along_cont a).pow 2).inv₀ (fun θ => pow_ne_zero _ (along_pos a θ).ne')).sub
    continuous_const).max continuous_const)

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
