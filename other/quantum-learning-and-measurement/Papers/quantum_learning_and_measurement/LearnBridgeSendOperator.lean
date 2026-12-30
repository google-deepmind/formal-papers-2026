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

public import Papers.quantum_learning_and_measurement.LearnBridgeFinitePolicy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Effects on the accessible register act continuously on the joint state
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
namespace Readout

theorem send_le (A : H →L[ℂ] G) : ‖send (E := E) A‖ ≤ ‖A‖ :=
  (action_bound (ContinuousLinearMap.id ℂ E) A).trans
    (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le)

/-- `sendL` in effects on the accessible register act continuously on the joint state. -/
def sendL : (H →L[ℂ] G) →L[ℂ] (Joint E H →L[ℂ] Joint E G) :=
  LinearMap.mkContinuous
    { toFun := send
      map_add' := by
        intro A B
        apply Joint.ext
        intro x h
        simp only [add_apply,send_atom,atom_add]
      map_smul' := by
        intro c A
        apply Joint.ext
        intro x h
        simp only [RingHom.id_apply,smul_apply,send_atom,atom_smul] } 1
    (by intro A; rw [one_mul]; exact send_le A)

theorem send_one (v : Joint E H) : send (1:Op H) v = v := by
  have he : send (E := E) (1:Op H) = 1 := by
    apply Joint.ext
    intro x h
    rw [send_atom]
    rfl
  rw [he]
  rfl

theorem atom_eq {v w : Joint E H}
    (he : ∀ x h, inner ℂ (atom x h) v = inner ℂ (atom x h) w) : v = w := by
  have h : innerSL ℂ v = innerSL ℂ w := by
    apply Joint.ext
    intro x h
    exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) (he x h)).trans
      (inner_conj_symm _ _))
  apply ext_inner_right ℂ
  intro u
  exact DFunLike.congr_fun h u

variable [CompleteSpace H] [CompleteSpace G]

theorem send_adjoint (A : H →L[ℂ] G) :
    (send (E := E) A).adjoint = send A.adjoint := by
  apply Joint.ext
  intro x u
  apply atom_eq
  intro y v
  rw [ContinuousLinearMap.adjoint_inner_right,send_atom,send_atom]
  simp only [atom,Completion.inner_coe,TensorProduct.inner_tmul,
    ContinuousLinearMap.adjoint_inner_right]

/-- `effect` is given by `A.adjoint.comp A`. -/
def effect (A : H →L[ℂ] G) := A.adjoint.comp A

theorem send_effect (A : H →L[ℂ] G) (v : Joint E H) :
    send (effect A) v = (send A).adjoint (send A v) := by
  rw [send_adjoint]
  have he : send (E := E) (effect A) = (send A.adjoint).comp (send A) := by
    apply Joint.ext
    intro x h
    rw [ContinuousLinearMap.comp_apply,send_atom,send_atom,send_atom]
    rfl
  exact DFunLike.congr_fun he v


end Readout
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
