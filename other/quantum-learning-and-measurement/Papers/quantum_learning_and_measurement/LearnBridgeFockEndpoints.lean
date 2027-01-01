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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockWickRule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Removing labelled endpoints, including repeated values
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
variable {α : Type} {L S : List α} {j : ℕ} {x₀ y₀ : α} (A : α → E)
variable [LinearOrder α]

/-- `omitAt` is given by `u (Equiv.swap 0 i j.succ)`. -/
def omitAt (u : Fin (n + 1) → α) (i : Fin (n + 1)) (j : Fin n) :=
  u (Equiv.swap 0 i j.succ)

omit [LinearOrder α] in
theorem to_head (u : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (List.ofFn u).Perm (u i :: List.ofFn (omitAt u i)) := by
  have he := ((Equiv.swap 0 i).ofFn_comp_perm u).symm
  rw [List.ofFn_succ (f := u ∘ Equiv.swap 0 i),Function.comp_apply,Equiv.swap_apply_left] at he
  exact he

theorem omit_erase (u : Fin (n + 1) → α) (i : Fin (n + 1)) :
    ((List.ofFn u).erase (u i)).Perm (List.ofFn (omitAt u i)) := by
  have he := (to_head u i).erase (u i)
  rwa [List.erase_cons_head] at he

theorem moment_indices (u : Fin (n + 1) → α) (x : α) (hk : n + 1 ≤ k) :
    moment A k (x :: List.ofFn u) =
      ∑ i, link A x (u i) * moment A k (List.ofFn (omitAt u i)) := by
  rw [wick_rule A x (by simpa using hk),List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (link A x (u i) * ·) (moment_perm A k (omit_erase u i))

omit [LinearOrder α] in
theorem perm_head (u : Fin (n + 1) → α) (F : (Fin (n + 1) → α) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (n+1)), F (u ∘ σ)) =
      ∑ i, ∑ τ : Equiv.Perm (Fin n), F (Fin.cons (u i) (omitAt u i ∘ τ)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun τ _ => congrArg F ?_
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.comp_apply,Equiv.Perm.decomposeFin_symm_apply_zero,Fin.cons_zero]
  | succ j =>
    rw [Function.comp_apply,Equiv.Perm.decomposeFin_symm_apply_succ,Fin.cons_succ]
    rfl


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
