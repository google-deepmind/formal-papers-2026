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

public import Papers.quantum_learning_and_measurement.DustUniformWindow
public import Papers.quantum_learning_and_measurement.DustAngleIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# New contacts along each ray of the sampled disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

open scoped Real

/-- `along` is given by `‖p.transport (ray a θ)‖`. -/
def along (a : Circle) (θ : ℝ) := ‖p.transport (ray a θ)‖
/-- `fresh` is given by `rotation a ⁻¹' (p.meets r \ reference r)`. -/
def fresh (a : Circle) (r : ℝ) : Set ℂ := rotation a ⁻¹' (p.meets r \ reference r)

theorem along_lower (a : Circle) (θ : ℝ) : 1/2 ≤ p.along a θ := by
  have h := p.outside (ray a θ)
  rw [ray_unit] at h
  rw [along,transport_apply]
  linarith

theorem along_pos (a : Circle) (θ : ℝ) : 0 < p.along a θ :=
  lt_of_lt_of_le (by norm_num) (p.along_lower a θ)

theorem on_ray (a : Circle) (r θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ,θ) ∈ around (p.fresh a r) ↔ ρ ∈ Ioc r (r / p.along a θ) := by
  change rotation a (Complex.polarCoord.symm (ρ,θ)) ∈ p.meets r \ reference r ↔ _
  rw [rotated_point,mem_sdiff,reference_member,not_le,norm_smul,ray_unit,Real.norm_eq_abs,
    abs_of_pos hρ,mul_one,meets,mem_preimage,reference_member,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos hρ,mem_Ioc,le_div_iff₀ (p.along_pos a θ),along,and_comm]

theorem fresh_meas (a : Circle) (r : ℝ) : MeasurableSet (p.fresh a r) :=
  ((p.meets_meas r).diff measurableSet_closedBall).preimage (rotation a).continuous.measurable

theorem fresh_inside (a : Circle) (r : ℝ) : p.fresh a r ⊆ impact r := by
  intro z hz
  change rotation a z ∈ p.meets r \ reference r at hz
  have he := impact_member.mp (p.enclosed r hz.1)
  rw [LinearIsometryEquiv.norm_map] at he
  exact impact_member.mpr he
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
