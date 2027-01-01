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

public import Papers.quantum_learning_and_measurement.ListCalls

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Aggregate list-search cost and the two success examples -/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y : ∀ i, Mat (n i)} {α : ℝ} {k m l : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable (O : Scheduler slots α) (F : ∀ j, Local (menu hv hx hy j))

theorem batch_count (l : ℕ) :
    ∃ logs : Fin 32 → List (ℝ × Ω),
      (∀ j, Schedule (F j) O (depth l) (cached (F j) O 0) (logs j)
        (level (F j) O (depth l), word (F j) O (depth l))) ∧
      (∑ j, (cached (F j) O 0 :: logs j).length) = 32 * (depth l + 1) := by
  choose logs h using fun j => all_queries (F j) O (depth l)
  refine ⟨logs,fun j => (h j).1,?_⟩
  simp only [fun j => (h j).2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem selection_bound (l : ℕ) (hl : l ≤ 715827882) :
    ∃ logs : Fin 32 → List (ℝ × Ω),
      (∀ j, Schedule (F j) O (depth l) (cached (F j) O 0) (logs j)
        (level (F j) O (depth l), word (F j) O (depth l))) ∧
      (∑ j, (cached (F j) O 0 :: logs j).length) ≤ 512 := by
  obtain ⟨logs,h,e⟩ := batch_count hv hx hy O F l
  exact ⟨logs,h,e.trans_le (broad_range l hl)⟩

lemma fractions (p t α : ℝ) (hp : 4 / 5 ≤ p) (ha : 0 ≤ α)
    (h : α * (2 * p - 1) / 5 ≤ t) :
    1/2 + 3*α/50 ≤ (1+t)/2 := by
  linarith only [h,mul_le_mul_of_nonneg_left hp ha]

theorem examples (p t : ℝ) (hp : 4 / 5 ≤ p) :
    ((2*p-1)/5 ≤ t → 56/100 ≤ (1+t)/2) ∧
    (9/10 * (2*p-1)/5 ≤ t → 554/1000 ≤ (1+t)/2) ∧
    ((1000000:ℝ) ≤ 9/10 * 1200000) ∧
    32 * (depth 1200000 + 1) ≤ 512 := by
  exact ⟨fun h => by linarith,fun h => by linarith,by norm_num,broad_range _ (by decide)⟩

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
