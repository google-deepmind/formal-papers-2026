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

public import Papers.quantum_learning_and_measurement.OrderReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The measurement extension works for singular Gram matrices
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open QuantumLearning.CombFactor

variable {n k Ω : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype Ω] [Nonempty Ω]

/-- `Observable` is given by `(∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1`. -/
def Observable (M : Ω → Mat k) := (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

omit [DecidableEq n] [Fintype n] in
theorem realize_split [Finite n] {E : Ω → Mat n} {B : Matrix k n ℂ}
    (p : ∀ y, (E y).PosSemidef) (b : Bᴴ * B = ∑ y, E y) :
    ∃ M : Ω → Mat k, Observable M ∧ ∀ y, Bᴴ * M y * B = E y := by
  classical
  let _ := Fintype.ofFinite n
  classical
  choose L hL using fun y => square_factor (p y)
  let Y := fun y => Matrix.fromRows (L y) (0 : Matrix k n ℂ)
  have hY (y : Ω) : (Y y)ᴴ * Y y = E y := by
    simp only [Y,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows,conjTranspose_zero,Matrix.zero_mul,add_zero,hL]
  have hg : Bᴴ * B = (listMatrix Y)ᴴ * listMatrix Y := by
    rw [b,list_gram]
    exact Finset.sum_congr rfl fun y _ => (hY y).symm
  obtain ⟨R,hr⟩ := detector_pad (Ω:=Ω) (n:=n) (k:=k)
  obtain ⟨U,hu,he⟩ := gramIsoEmbedding B (listMatrix Y) R hr hg
  refine ⟨fun y => (splitRows U y)ᴴ * splitRows U y,
    ⟨fun y => posSemidef_conjTranspose_mul_self _,?_⟩,?_⟩
  · rw [← list_gram]
    exact hu
  · intro y
    rw [← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,
      split_action U B Y he,hY]

omit [DecidableEq k] [DecidableEq n] in
theorem effect_output (B : Matrix k n ℂ) (M : Mat k) (R : Mat n) :
    (M * (B*R*Bᴴ)).trace = (Bᴴ*M*B*R).trace := by
  rw [trace_mul_comm M, Matrix.mul_assoc (B*R) Bᴴ M,
    trace_mul_comm (B*R) (Bᴴ*M)]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
theorem realizes_all {E : Ω → Mat n} {B : Matrix k n ℂ}
    (p : ∀ y, (E y).PosSemidef) (b : Bᴴ * B = ∑ y, E y) :
    ∃ M : Ω → Mat k, Observable M ∧ ∀ y (R : Mat n),
      (M y * (B*R*Bᴴ)).trace = (E y * R).trace := by
  classical
  obtain ⟨M,hM,h⟩ := realize_split p b
  exact ⟨M,hM,fun y R => by rw [effect_output,h]⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
