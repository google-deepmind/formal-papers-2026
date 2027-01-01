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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranchDilation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Control conserves all incoming joint masses, including subnormalized records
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
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback


variable {l r b : ℝ}

theorem action_self (M : Bath E a) (S : Bath H 1) (t : ℝ) (j : Fin 3) :
    star (action (M.field j t) (S.field j t)) = action (M.field j t) (S.field j t) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply Joint.ext
  intro x u
  apply atom_eq
  intro y v
  rw [ContinuousLinearMap.adjoint_inner_right,action_atom,action_atom]
  simp only [atom,Completion.inner_coe,TensorProduct.inner_tmul,M.hermitian,S.hermitian]

theorem interaction_skew (M : Bath E a) (S : Bath H 1) :
    Skew (interaction S M) := by
  intro t
  simp only [interaction,star_sum,coupling,star_smul,star_neg,Complex.star_def,
    Complex.conj_I,action_self,neg_neg,neg_smul,sum_neg_distrib]

theorem operator_iso [CompleteSpace E] (U : Op E) (hi : U.adjoint * U = 1)
    (v : E) : ‖U v‖ = ‖v‖ := by
  have he : inner ℂ (U v) (U v) = inner ℂ v v := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun L : Op E => inner ℂ v (L v)) hi
  have hh := congrArg RCLike.re he
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem outgoing_norm (M : Bath E a) (S : Bath H 1)
    (h : l ≤ r) (v : Joint E H) : ‖outgoing M S l r v‖ = ‖v‖ :=
  operator_iso (evolve (interaction S M) l r)
    (norm_preserving (interaction_generator S M) (interaction_skew M S) h 1 (by simp)) v


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
