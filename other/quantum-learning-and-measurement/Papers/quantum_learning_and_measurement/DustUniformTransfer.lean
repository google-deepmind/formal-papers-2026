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

public import Papers.quantum_learning_and_measurement.DustUniformPath

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The real linear map for an arbitrary receiving interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

theorem add_motion (z w : ℂ) :
    Trajectory vacuum p.E p.T (p.track z + p.track w) (p.speed z + p.speed w) := by
  have h := (p.motion z).1
  have g := (p.motion w).1
  refine ⟨fun t ht => (h.position t ht).add (g.position t ht),fun t ht => ?_⟩
  simpa only [vacuum,pull,Pi.add_apply,map_add,mul_add,zero_add] using!
    (h.acceleration t ht).add (g.acceleration t ht)

theorem scale_motion (c : ℝ) (z : ℂ) :
    Trajectory vacuum p.E p.T (c • p.track z) (c • p.speed z) := by
  have h := (p.motion z).1
  refine ⟨fun t ht => (h.position t ht).const_smul c,fun t ht => ?_⟩
  have he : c • (vacuum t (p.track z t) (p.speed z t) + pull (p.E t) (p.track z t)) =
      vacuum t ((c • p.track z) t) ((c • p.speed z) t) + pull (p.E t) ((c • p.track z) t) := by
    simp only [vacuum,pull,zero_add,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  rw [← he]
  exact (h.acceleration t ht).const_smul c

/-- `transport` in the real linear map for an arbitrary receiving interval. -/
def transport : ℂ →ₗ[ℝ] ℂ where
  toFun := p.endpoint
  map_add' z w := by
    have he := p.agrees (z := z+w) (p.add_motion z w)
      (by simp only [Pi.add_apply,(p.motion z).2.1,(p.motion w).2.1])
      (by simp only [Pi.add_apply,(p.motion z).2.2,(p.motion w).2.2,add_zero])
    exact (he p.last_time).symm
  map_smul' c z := by
    have he := p.agrees (z := c • z) (p.scale_motion c z)
      (by simp only [Pi.smul_apply,(p.motion z).2.1])
      (by simp only [Pi.smul_apply,(p.motion z).2.2,smul_zero])
    exact (he p.last_time).symm

theorem transport_apply (z : ℂ) : p.transport z = p.endpoint z := rfl

/-- `detJ` is given by `LinearMap.det p.transport`. -/
def detJ := LinearMap.det p.transport

theorem plane_formula :
    p.detJ = (p.endpoint 1).re*(p.endpoint Complex.I).im -
      (p.endpoint Complex.I).re*(p.endpoint 1).im := by
  rw [detJ,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,transport_apply]
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
