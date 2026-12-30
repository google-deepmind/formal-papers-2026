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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredDevice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Packet
variable [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [DecidableEq α] {C : ∀ i, Operation β (A i)}
/-- `view` is given by `(1 : Mat (Sigma A)).submatrix (Sigma.mk i) id`. -/
def view (A : ι → Type) [∀ i, DecidableEq (A i)] (i : ι) : Matrix (A i) (Sigma A) ℂ :=
  (1 : Mat (Sigma A)).submatrix (Sigma.mk i) id

theorem block (i j : ι) :
    view A i * (view A j)ᴴ = (1 : Mat (Sigma A)).submatrix (Sigma.mk i) (Sigma.mk j) := by
  rw [view,view,conjTranspose_submatrix,conjTranspose_one,← submatrix_mul _ _ _ _ _
    Function.bijective_id,Matrix.one_mul]

theorem on (i : ι) : view A i * (view A i)ᴴ = 1 := by
  rw [block]
  exact submatrix_one _ fun x y h => eq_of_heq (Sigma.mk.inj h).2

theorem off {i j : ι} (hne : i ≠ j) : view A i * (view A j)ᴴ = 0 := by
  rw [block]
  ext x y
  exact Matrix.one_apply_ne (fun h => hne (Sigma.mk.inj h).1)

theorem complete : ∑ i, (view A i)ᴴ * view A i = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [view,conjTranspose_submatrix,conjTranspose_one,Matrix.mul_apply,submatrix_apply]
  refine (Fintype.sum_sigma (fun z => (1 : Mat (Sigma A)) x z * (1 : Mat (Sigma A)) z
      y)).symm.trans ?_
  exact congrArg (fun M : Mat (Sigma A) => M x y) (Matrix.one_mul 1)

end Packet
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
