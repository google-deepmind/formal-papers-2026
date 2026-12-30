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

public import Papers.quantum_learning_and_measurement.StopBridgeInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Composing finite Kraus descriptions

A live qubit on a prefix is a completely positive function of that
prefix. These operations append a fresh factor, change coordinates,
or apply a fixed map, always exhibiting the new Kraus operators.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Operation

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- `single` is given by `⟨Unit,inferInstance,fun _ => K⟩`. -/
def single (K : Matrix β α ℂ) : Operation α β :=
  ⟨Unit,inferInstance,fun _ => K⟩

omit [Fintype β] in
theorem single_action (K : Matrix β α ℂ) (X : Mat α) :
    (single K).push X = K * X * Kᴴ := by
  change (∑ _ : Unit, K * X * Kᴴ) = _
  rw [Fintype.sum_unique]

/-- `zero` is given by `single 0`. -/
def zero (α β : Type) : Operation α β := single 0

omit [Fintype β] in
theorem zero_action (X : Mat α) : (zero α β).push X = 0 := by simp [zero,single_action]

/-- `after` in composing finite Kraus descriptions. -/
def after (P : Operation β γ) (Q : Operation α β) : Operation α γ where
  aux := P.aux × Q.aux
  finite := inferInstance
  op z := P.op z.1 * Q.op z.2

omit [Fintype γ] in
theorem after_action (P : Operation β γ) (Q : Operation α β) (X : Mat α) :
    (P.after Q).push X = P.push (Q.push X) := by
  change (∑ z : P.aux × Q.aux, P.op z.1 * Q.op z.2 * X * (P.op z.1 * Q.op z.2)ᴴ) = _
  simp only [push,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]

/-- `beside` in composing finite Kraus descriptions. -/
def beside (Q : Operation α β) (γ : Type) [DecidableEq γ] : Operation (α × γ) (β × γ) where
  aux := Q.aux
  finite := inferInstance
  op j := Q.op j ⊗ₖ (1 : Mat γ)

omit [Fintype β] in
theorem beside_action [DecidableEq γ] (Q : Operation α β) (X : Mat α) (Y : Mat γ) :
    (Q.beside γ).push (X ⊗ₖ Y) = Q.push X ⊗ₖ Y := by
  simp only [beside,push,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  rfl

/-- `reindex` in composing finite Kraus descriptions. -/
def reindex (Q : Operation α β) (e : γ ≃ α) : Operation γ β where
  aux := Q.aux
  finite := inferInstance
  op j := (Q.op j).submatrix id e

omit [Fintype β] in
theorem reindex_action (Q : Operation α β) (e : γ ≃ α) (X : Mat γ) :
    (Q.reindex e).push X = Q.push (X.submatrix e.symm e.symm) := by
  refine sum_congr rfl fun j _ => ?_
  ext i k
  simp only [reindex,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq]
  rw [← e.symm.sum_comp (fun z => (∑ r, Q.op j i (e r) * X r z) * star (Q.op j k (e z)))]
  refine sum_congr rfl fun z _ => ?_
  rw [← e.symm.sum_comp (fun r => Q.op j i (e r) * X r (e.symm z))]
  simp only [Equiv.apply_symm_apply]


end Operation
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
