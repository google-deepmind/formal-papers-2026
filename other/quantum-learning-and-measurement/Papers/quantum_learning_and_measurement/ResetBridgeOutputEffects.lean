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

public import Papers.quantum_learning_and_measurement.ResetBridgeLocalArchive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A completely positive output map for any finite tester
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


namespace Output
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `pin` is given by `diagonal fun j => if j = i then 1 else 0`. -/
def pin (i : β) : Mat β := diagonal fun j => if j = i then 1 else 0

omit [Fintype β] in
lemma pin_psd (i : β) : (pin i).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro j
  split <;> simp

lemma pins : POVM (fun i : β => pin i) := by
  refine ⟨pin_psd,?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply,pin]
  · simp [Matrix.sum_apply,pin,h,diagonal_apply_ne]

/-- `extract` has type `Operation α β` in A completely positive output map for any finite tester.
-/
def extract (R : β → Mat α) : Operation α β where
  aux := β × α
  finite := inferInstance
  op := fun ij => Matrix.of fun i k => if i = ij.1 then R ij.1 ij.2 k else 0

omit [DecidableEq α] in
lemma pin_extract (R : β → Mat α) (y : β) (ij : β × α) (k r : α) :
    (((extract R).op ij)ᴴ * pin y * (extract R).op ij) k r =
      if ij.1 = y then star (R ij.1 ij.2 k) * R ij.1 ij.2 r else 0 := by
  rw [Matrix.mul_apply]
  simp [extract,pin,Matrix.mul_diagonal,ite_mul,mul_ite]

omit [DecidableEq α] in
theorem pull_pin (R : β → Mat α) (i : β) :
    (extract R).pull (pin i) = (R i)ᴴ * R i := by
  ext k r
  rw [Operation.pull,Matrix.sum_apply]
  change (∑ ij : β × α, (((extract R).op ij)ᴴ * pin i * (extract R).op ij) k r) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [pin_extract]
  simp [Matrix.mul_apply]

end Output

omit [Nonempty n] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem readout_map {H : Ω → Mat (Fin M → n)} (hh : ∀ i, (H i).PosSemidef)
    (ht : normalized V (∑ i, H i)) (f : E → Mat n) [DecidableEq Ω] :
    ∃ Y : E → Mat Ω, blocks V f M Ω Y ∧
      ∀ i x, rp (Output.pin i) (Y x) = outcomes H f i x := by
  choose R hr using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hh i).nonneg
  simp only [star_eq_conjTranspose] at hr
  have he (i : Ω) : (Output.extract R).pull (Output.pin i) = H i :=
    (Output.pull_pin R i).trans (hr i).symm
  have hn : normalized V ((Output.extract R).pull 1) := by
    rw [← Output.pins.total,← Operation.pull_sum,funext he]
    exact ht
  refine ⟨_,⟨Output.extract R,hn,rfl⟩,?_⟩
  intro i x
  rw [rp,← Operation.pairing,he]
  rfl

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
