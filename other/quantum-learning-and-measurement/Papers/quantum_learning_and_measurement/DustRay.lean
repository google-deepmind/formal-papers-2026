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

public import Papers.quantum_learning_and_measurement.DustPolarArea

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The radial interval of new encounters after a rotation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

/-- `ray` is given by `rotation a (Circle.exp θ : ℂ)`. -/
def ray (a : Circle) (θ : ℝ) := rotation a (Circle.exp θ : ℂ)
/-- `along` is given by `‖transport (ray a θ)‖`. -/
def along (a : Circle) (θ : ℝ) := ‖transport (ray a θ)‖
/-- `fresh` is given by `rotation a ⁻¹' (meets r \ reference r)`. -/
def fresh (a : Circle) (r : ℝ) : Set ℂ := rotation a ⁻¹' (meets r \ reference r)

theorem ray_unit (a : Circle) (θ : ℝ) : ‖ray a θ‖ = 1 := by
  rw [ray,LinearIsometryEquiv.norm_map,Circle.norm_coe]

theorem along_lower (a : Circle) (θ : ℝ) : 1/2 ≤ along a θ := by
  have h := outside (ray a θ)
  rw [ray_unit] at h
  rw [along,transport_apply]
  linarith

theorem along_pos (a : Circle) (θ : ℝ) : 0 < along a θ :=
  lt_of_lt_of_le (by norm_num) (along_lower a θ)

theorem rotated_point (a : Circle) (ρ θ : ℝ) :
    rotation a (Complex.polarCoord.symm (ρ,θ)) = ρ • ray a θ := by
  rw [ray,← map_smul,Complex.polarCoord_symm_apply,Circle.coe_exp,Complex.exp_mul_I]
  simp only [Complex.real_smul,Complex.ofReal_cos,Complex.ofReal_sin]

theorem on_ray (a : Circle) (r θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ,θ) ∈ around (fresh a r) ↔ ρ ∈ Ioc r (r / along a θ) := by
  change rotation a (Complex.polarCoord.symm (ρ,θ)) ∈ meets r \ reference r ↔ _
  rw [rotated_point,mem_sdiff,reference_member,not_le,norm_smul,ray_unit,Real.norm_eq_abs,
    abs_of_pos hρ,mul_one,meets,mem_preimage,reference_member,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos hρ,mem_Ioc,le_div_iff₀ (along_pos a θ),along,and_comm]

theorem fresh_meas (a : Circle) (r : ℝ) : MeasurableSet (fresh a r) :=
  ((meets_meas r).diff measurableSet_closedBall).preimage (rotation a).continuous.measurable

theorem fresh_inside (a : Circle) (r : ℝ) : fresh a r ⊆ impact r := by
  intro z hz
  change rotation a z ∈ meets r \ reference r at hz
  have he := impact_member.mp (enclosed r hz.1)
  rw [LinearIsometryEquiv.norm_map] at he
  exact impact_member.mpr he

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
