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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantTensor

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
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}
open WordFamily
variable {a : ι → Type} {S : Finset ι} {i : ι}
theorem product_insert [DecidableEq ι] (hi : i ∉ S) (f : ↥(insert i S) → ℂ) :
    ∏ j, f j = f ⟨i,mem_insert_self i S⟩ *
      ∏ j : S, f ⟨j.val,mem_insert_of_mem j.prop⟩ := by
  let g (j : ι) := if h : j ∈ insert i S then f ⟨j,h⟩ else 1
  have he (j : ↥(insert i S)) : g j = f j := by simp only [g,dite_eq_left j.prop]
  have hf (j : S) : g j = f ⟨j.val,mem_insert_of_mem j.prop⟩ :=
    he ⟨j.val,mem_insert_of_mem j.prop⟩
  have hg := prod_insert (f:=g) hi
  rw [← prod_coe_sort (insert i S),← prod_coe_sort S] at hg
  simpa only [he,hf,show g i = _ from he ⟨i,mem_insert_self i S⟩] using hg

/-- `fields` is given by `(z ⟨i,mem_insert_self i S⟩,fun j => z ⟨j.val,mem_insert_of_mem
j.prop⟩)`. -/
def fields [DecidableEq ι] (a : ι → Type) (i : ι) (S : Finset ι)
    (z : Row a (insert i S)) : a i × Row a S :=
  (z ⟨i,mem_insert_self i S⟩,fun j => z ⟨j.val,mem_insert_of_mem j.prop⟩)

theorem insert_tensor [DecidableEq ι] (hi : i ∉ S) (F : ∀ j, Mat (a j)) :
    Stream.tensor (onWord (insert i S) F) =
      (F i ⊗ₖ Stream.tensor (onWord S F)).submatrix (fields a i S) (fields a i S) := by
  ext x y
  exact product_insert hi (fun j => F j (x j) (y j))

theorem empty_tensor (F R : ∀ i, Mat (a i)) :
    Stream.tensor (onWord ∅ F) = Stream.tensor (onWord ∅ R) := by
  ext x y
  simp [Stream.tensor]

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
