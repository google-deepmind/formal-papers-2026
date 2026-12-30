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

public import Papers.quantum_learning_and_measurement.DustFocusOpposite
public import Papers.quantum_learning_and_measurement.DustProbability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Contact probabilities for an affine separation map and an integrable selection function
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

open scoped Real

/-- `action` is given by `Matrix.toLin Complex.basisOneI Complex.basisOneI A`. -/
def action (A : Mat) : ℂ →ₗ[ℝ] ℂ := Matrix.toLin Complex.basisOneI Complex.basisOneI A

/-- `probability` is given by `(∫ z in reference R, k (action A z + y)) / volume.real (reference
R)`. -/
def probability (R : ℝ) (k : ℂ → ℝ) (A : Mat) (y : ℂ) :=
  (∫ z in reference R, k (action A z + y)) / volume.real (reference R)

/-- The entire selected population is included, with no clipping at the edge. -/
def Includes (R : ℝ) (k : ℂ → ℝ) (A : Mat) (y : ℂ) :=
  ∀ z ∉ reference R, k (action A z + y) = 0

variable {R : ℝ} {A : Mat} {k : ℂ → ℝ} {y : ℂ}

theorem area_action (A : Mat) : LinearMap.det (action A) = A.det :=
  LinearMap.det_toLin _ _

theorem whole_integral (hk : Integrable k) (ha : 0 < A.det) (y : ℂ) :
    (∫ z : ℂ, k (action A z + y)) = A.det⁻¹*(∫ z, k z) := by
  have hd : LinearMap.det (action A) ≠ 0 := by rw [area_action]; exact ha.ne'
  have hem := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [area_action,abs_of_pos (inv_pos.mpr ha)] at hem
  have hc : AEStronglyMeasurable (fun z => k (z+y)) (Measure.map (action A) volume) := by
    rw [hem]
    exact ((hk.comp_add_right y).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  have e := integral_map (action A).continuous_of_finiteDimensional.aemeasurable hc
  rw [hem,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    smul_eq_mul,integral_add_right_eq_self] at e
  exact e.symm

theorem affine (hr : 0 < R) (hk : Integrable k) (ha : 0 < A.det) (hi : Includes R k A y) :
    probability R k A y = ((∫ z, k z)/(π*R^2)) / A.det := by
  have hv : volume.real (reference R) = R^2*π := disk_area hr.le
  unfold probability
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hi,whole_integral hk ha,hv]
  ring

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
