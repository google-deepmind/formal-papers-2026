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

public import Papers.quantum_learning_and_measurement.LearnBridgeSliceOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Chronological composition and intertwining of sliced system products
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}

namespace Program
variable (S : Program ι H)

open scoped Classical in
theorem slice_split (d : Bool) (h : a ≤ b) (h' : b ≤ c)
    (hl : L.Pairwise (· ≤ ·)) :
    S.slice d a c L = S.slice d b c L * S.slice d a b L := by
  induction L with
  | nil => simp [slice]
  | cons u l ih =>
    obtain ⟨ho,hp⟩ := List.pairwise_cons.mp hl
    rw [slice,slice,slice,ih hp]
    rcases lt_or_ge u.date b with ht | ht
    · obtain ⟨h₁,h₂⟩ := S.single_first (a := a) d u ht h'
      rw [h₁,h₂]
      cases d
      · simp [mul_assoc]
      rcases u with ⟨_|⟨_|_,j⟩,t⟩
      · simp [single]
      · simp [single]
      rw [S.right_tail j ho ht]
      simp
    obtain ⟨h₁,h₂⟩ := S.single_last (c := c) d u ht h
    rw [h₁,h₂]
    cases d
    · rcases u with ⟨_|⟨_|_,j⟩,t⟩
      · simp [single]
      · rw [S.left_tail j ho ht]
        simp
      simp [single]
    simp [mul_assoc]

omit [CompleteSpace H] in
open scoped Classical in
theorem prod_apply (A B : Operator H) (x : H) : (A*B) x = A (B x) := rfl

omit [Fintype ι] in
open scoped Classical in
theorem transfer (V : Program ι F) (A : H →L[ℂ] F) (d : Bool)
    (he : ∀ i t, t ∈ Set.Ico a b → ∀ x, A (S.field i t x) = V.field i t (A x))
    (L : List (Stamp ι)) (x : H) :
    A (S.slice d a b L x) = V.slice d a b L (A x) := by
  have hh (u : Stamp ι) (v : H) :
      A (S.single d a b u.label u.date v) = V.single d a b u.label u.date (A v) := by
    rcases u with ⟨_|⟨e,i⟩,t⟩
    · rfl
    simp only [single]
    split_ifs with _ ht
    · change A (-Complex.I • S.field i t v) = -Complex.I • V.field i t (A v)
      rw [map_smul,he i t ht]
    all_goals rfl
  induction L generalizing x with
  | nil => rfl
  | cons u l ih =>
    rw [slice,slice]
    split
    · rw [prod_apply,prod_apply,hh,ih]
    rw [prod_apply,prod_apply,ih,hh]


end Program
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
