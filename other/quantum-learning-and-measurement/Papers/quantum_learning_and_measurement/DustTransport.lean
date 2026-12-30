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

public import Papers.quantum_learning_and_measurement.DustEndpoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The real linear map from one transverse impact plane to the next
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


theorem add_motion (z w : ℂ) :
    Trajectory vacuum earth finish (track z + track w) (speed z + speed w) := by
  have h := (motion z).1
  have g := (motion w).1
  refine ⟨fun t ht => (h.position t ht).add (g.position t ht),fun t ht => ?_⟩
  simpa only [vacuum,pull,Pi.add_apply,map_add,mul_add,zero_add] using!
    (h.acceleration t ht).add (g.acceleration t ht)

theorem scale_motion (c : ℝ) (z : ℂ) :
    Trajectory vacuum earth finish (c • track z) (c • speed z) := by
  have h := (motion z).1
  refine ⟨fun t ht => (h.position t ht).const_smul c,fun t ht => ?_⟩
  have he : c • (vacuum t (track z t) (speed z t) + pull (earth t) (track z t)) =
      vacuum t ((c • track z) t) ((c • speed z) t) + pull (earth t) ((c • track z) t) := by
    simp only [vacuum,pull,zero_add,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  rw [← he]
  exact (h.acceleration t ht).const_smul c

/-- `transport` in the real linear map from one transverse impact plane to the next. -/
def transport : ℂ →ₗ[ℝ] ℂ where
  toFun := endpoint
  map_add' z w := by
    have he := agrees (z := z+w) (add_motion z w)
      (by simp only [Pi.add_apply,(motion z).2.1,(motion w).2.1])
      (by simp only [Pi.add_apply,(motion z).2.2,(motion w).2.2,add_zero])
    exact (he (right_mem_Icc.mpr duration_pos.le)).symm
  map_smul' c z := by
    have he := agrees (z := c • z) (scale_motion c z)
      (by simp only [Pi.smul_apply,(motion z).2.1])
      (by simp only [Pi.smul_apply,(motion z).2.2,smul_zero])
    exact (he (right_mem_Icc.mpr duration_pos.le)).symm

theorem transport_apply (z : ℂ) : transport z = endpoint z := rfl

/-- `detPlane` is given by `LinearMap.det transport`. -/
def detPlane := LinearMap.det transport

theorem plane_formula :
    detPlane = (endpoint 1).re*(endpoint Complex.I).im -
      (endpoint Complex.I).re*(endpoint 1).im := by
  rw [detPlane,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,transport_apply]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
