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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Canonical commutation relations on homogeneous sectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

namespace Sector
variable (S : Sector E n)

theorem ext_power {L K : S.Space →L[ℂ] H}
    (h : ∀ x, L (S.power x) = K (S.power x)) : L = K := by
  have hh : L.adjoint = K.adjoint := by
    ext u
    apply S.detects
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right,h,ContinuousLinearMap.adjoint_inner_right]
  exact ContinuousLinearMap.adjoint.injective hh

theorem destroy_create_power (x f g : E) :
    S.destroy f (S.create g (S.power x)) =
      inner ℂ f g • S.power x + inner ℂ f x • S.tangent x g := by
  have h₁ : HasDerivAt (fun t : ℂ => inner ℂ f (x + t • g)) (inner ℂ f g) 0 := by
    simp_rw [inner_add_right,inner_smul_right]
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (inner ℂ f g)).const_add (inner ℂ f x)
  have h₂ := (h₁.const_mul (scale n)).smul (S.has_tangent x g)
  have h := (S.destroy f).hasFDerivAt.comp_hasDerivAt 0 (S.higher.has_tangent x g)
  simp only [Function.comp_def,destroy_power,derivative,map_smul] at h
  have hh := h.unique h₂
  simp only [zero_smul,add_zero,mul_smul,← smul_add] at hh
  rw [add_comm (inner ℂ f g • S.power x)]
  exact smul_right_injective _ (scale_ne n) hh

theorem commute_annihilation (f g : E) (v : S.higher.higher.Space) :
    S.destroy f (S.higher.destroy g v) = S.destroy g (S.higher.destroy f v) := by
  suffices (S.destroy f).comp (S.higher.destroy g) =
      (S.destroy g).comp (S.higher.destroy f) from
    DFunLike.congr_fun this v
  apply S.higher.higher.ext_power
  intro x
  simp only [ContinuousLinearMap.comp_apply,destroy_power,map_smul,smul_smul]
  congr 1
  ring

theorem commute_mixed (f g : E) (v : S.higher.Space) :
    S.higher.destroy f (S.higher.create g v) =
      inner ℂ f g • v + S.create g (S.destroy f v) := by
  suffices (S.higher.destroy f).comp (S.higher.create g) =
      inner ℂ f g • ContinuousLinearMap.id ℂ S.higher.Space +
        (S.create g).comp (S.destroy f) from
    DFunLike.congr_fun this v
  apply S.higher.ext_power
  intro x
  change S.higher.destroy f (S.higher.create g (S.higher.power x)) =
    inner ℂ f g • S.higher.power x + S.create g (S.destroy f (S.higher.power x))
  rw [destroy_create_power,destroy_power,derivative,map_smul,smul_smul]
  rw [mul_comm _ (scale n)]

theorem commute_ground (f g : E) (v : (ground E).Space) :
    (ground E).destroy f ((ground E).create g v) = inner ℂ f g • v := by
  suffices ((ground E).destroy f).comp ((ground E).create g) =
      inner ℂ f g • ContinuousLinearMap.id ℂ (ground E).Space from
    DFunLike.congr_fun this v
  apply (ground E).ext_power
  intro x
  have ht : (ground E).tangent x g = 0 := deriv_const _ (1:ℂ)
  rw [ContinuousLinearMap.comp_apply,destroy_create_power,ht,smul_zero,add_zero]
  rfl


end Sector
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
