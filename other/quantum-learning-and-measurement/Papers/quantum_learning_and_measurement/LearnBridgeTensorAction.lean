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

public import Papers.quantum_learning_and_measurement.LearnBridgeDysonRepresentative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounded operators on the completed joint tensor product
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
namespace Joint

/-- `atom` is given by `↑(v ⊗ₜ[ℂ] h)`. -/
def atom (v : E) (h : H) : Joint E H := ↑(v ⊗ₜ[ℂ] h)

/-- `pair` is given by `Completion.toComplL.comp ((TensorProduct.mkL ℂ E H).flip h)`. -/
def pair (h : H) : E →L[ℂ] Joint E H :=
  Completion.toComplL.comp ((TensorProduct.mkL ℂ E H).flip h)

theorem pair_apply (h : H) (v : E) : pair h v = atom v h := rfl

theorem atom_norm (v : E) (h : H) : ‖atom v h‖ = ‖v‖ * ‖h‖ := by
  rw [atom,Completion.norm_coe,TensorProduct.norm_tmul]

theorem atom_add (v : E) (x y : H) : atom v (x+y) = atom v x + atom v y := by
  simp only [atom,TensorProduct.tmul_add,Completion.coe_add]

theorem add_atom (x y : E) (v : H) : atom (x+y) v = atom x v + atom y v := by
  simp only [atom,TensorProduct.add_tmul,Completion.coe_add]

theorem atom_smul (v : E) (x : H) (c : ℂ) : atom v (c • x) = c • atom v x := by
  rw [atom,atom,TensorProduct.tmul_smul,Completion.coe_smul]

theorem smul_atom (v : E) (x : H) (c : ℂ) : atom (c • v) x = c • atom v x :=
  map_smul (pair x) c v

theorem ext {A B : Joint E H →L[ℂ] G} (h : ∀ v x, A (atom v x) = B (atom v x)) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  refine Completion.induction_on u (p := fun u => A u = B u)
    (isClosed_eq A.continuous B.continuous) ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul v x => exact h v x
  | add _ _ h₁ h₂ => rw [Completion.coe_add,map_add,map_add,h₁,h₂]

/-- `action` is given by `(TensorProduct.mapL A B).completion`. -/
def action (A : E →L[ℂ] F) (B : H →L[ℂ] G) : Joint E H →L[ℂ] Joint F G :=
  (TensorProduct.mapL A B).completion

theorem action_atom (A : E →L[ℂ] F) (B : H →L[ℂ] G) (v : E) (x : H) :
    action A B (atom v x) = atom (A v) (B x) := by
  rw [action,atom,ContinuousLinearMap.completion_apply_coe,TensorProduct.mapL_tmul]
  rfl

theorem action_bound (A : E →L[ℂ] F) (B : H →L[ℂ] G) : ‖action A B‖ ≤ ‖A‖*‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  refine Completion.induction_on x (p := fun x => ‖action A B x‖ ≤ ‖A‖*‖B‖*‖x‖)
    (isClosed_le (action A B).continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro t
  rw [action,ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
  exact (TensorProduct.mapL A B).le_of_opNorm_le (TensorProduct.norm_mapL_le A B) _


end Joint
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
