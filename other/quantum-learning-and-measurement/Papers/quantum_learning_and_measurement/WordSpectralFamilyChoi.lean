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

public import Papers.quantum_learning_and_measurement.WordSpectralCoordinates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From positive ordinary Choi inputs to a normalized vector response
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

/-- Abbreviation for `∀ i, Mat (n i × n i)`. -/
abbrev Channels (n : ι → Type) := ∀ i, Mat (n i × n i)

/-- `inputMatrix` is given by `Stream.tensor (fun i : I => C i)`. -/
def inputMatrix (I : Finset ι) (C : Channels n) : Mat (Row n I) :=
  Stream.tensor (fun i : I => C i)

omit [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
lemma choiFamily (I : Finset ι) (U : Gates n) :
    inputMatrix I (fun i => choiOp (U i)) = vecMulVec (input I U) (star (input I U)) := by
  ext x y
  simp [inputMatrix,Stream.tensor_apply,vecMulVec,input,choiOp,Finset.prod_mul_distrib]

omit [Fintype Ω] [∀ w, Fintype (o w)] [∀ i, DecidableEq (n i)] in
theorem reduced_as_matrix (A : Blocks n slots o) (U : Gates n) (w : Ω) :
    reduced (response A U) w =
      A w * inputMatrix (slots w) (fun i => choiOp (U i)) * (A w)ᴴ := by
  rw [choiFamily,mul_vecMulVec,vecMulVec_mul,← star_mulVec]
  rfl

lemma reduced_sum (x : Output o) : ∑ w, (reduced x w).trace = (↑(‖x‖^2):ℂ) := by
  rw [← GatePair.self,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Fintype.sum_sigma,trace,reduced,diag_apply,of_apply,
    Pi.star_apply,Complex.star_def]

/-- `Joint` is given by `∀ C : Channels n, (∀ i, Channel (C i)) → ∑ w, (A w * inputMatrix (slots
w) C * (A w)ᴴ).trace = 1`. -/
def Joint (A : Blocks n slots o) :=
  ∀ C : Channels n, (∀ i, Channel (C i)) →
    ∑ w, (A w * inputMatrix (slots w) C * (A w)ᴴ).trace = 1

lemma Joint.normalizes {A : Blocks n slots o} (h : Joint A) : Normalized A := by
  intro X hx
  have hn := h _ (fun i => unitary_channel _ (hx i))
  simp only [← reduced_as_matrix,reduced_sum,Complex.ofReal_eq_one] at hn
  exact hn

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
