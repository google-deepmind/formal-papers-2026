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

public import Papers.quantum_learning_and_measurement.RetryReserve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Count wrong guesses and extra queries on the same runs

A trial may correlate the two indicators arbitrarily. Each entry in the
list can have a different law. List order is attribution to actual devices.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

/-- Abbreviation for `ℕ → ℕ → ℝ`. -/
abbrev Pay := ℕ → ℕ → ℝ

/-- `mixFour` is given by `P.right*a + P.wrong*b + P.lateRight*c + P.lateWrong*d`. -/
def mixFour (P : Trial) (a b c d : ℝ) : ℝ :=
  P.right*a + P.wrong*b + P.lateRight*c + P.lateWrong*d

lemma mixFour_mono (P : Trial) {a b c d a' b' c' d' : ℝ}
    (h₁ : a ≤ a') (h₂ : b ≤ b') (h₃ : c ≤ c') (h₄ : d ≤ d') :
    mixFour P a b c d ≤ mixFour P a' b' c' d' :=
  add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ P.nr)
    (mul_le_mul_of_nonneg_left h₂ P.nw)) (mul_le_mul_of_nonneg_left h₃ P.nlr))
    (mul_le_mul_of_nonneg_left h₄ P.nlw)

lemma mixFour_const (P : Trial) (a : ℝ) : mixFour P a a a a = a := by
  unfold mixFour
  linear_combination a * P.total

/-- `count` in the companion construction. -/
def count : List Trial → Pay → ℝ
  | [], f => f 0 0
  | P::L, f => mixFour P (count L f) (count L (fun i j => f (i+1) j))
      (count L (fun i j => f i (j+1))) (count L (fun i j => f (i+1) (j+1)))

lemma count_mono (L : List Trial) {f g : Pay} (h : ∀ i j, f i j ≤ g i j) :
    count L f ≤ count L g := by
  induction L generalizing f g with
  | nil => exact h 0 0
  | cons P L ih =>
    rw [count,count]
    exact mixFour_mono P (ih h) (ih (fun i j => h (i+1) j))
      (ih (fun i j => h i (j+1))) (ih (fun i j => h (i+1) (j+1)))

lemma count_const (L : List Trial) (a : ℝ) : count L (fun _ _ => a) = a := by
  induction L with
  | nil => rfl
  | cons P L ih => rw [count,ih,mixFour_const]

lemma count_sub (L : List Trial) (f g : Pay) :
    count L (fun i j => f i j - g i j) = count L f - count L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons P L ih =>
    rw [count,count,count]
    rw [ih,ih (fun i j => f (i+1) j) (fun i j => g (i+1) j),
      ih (fun i j => f i (j+1)) (fun i j => g i (j+1)),
      ih (fun i j => f (i+1) (j+1)) (fun i j => g (i+1) (j+1))]
    unfold mixFour
    ring

lemma count_mul (L : List Trial) (a : ℝ) (f : Pay) :
    count L (fun i j => f i j * a) = count L f * a := by
  induction L generalizing f with
  | nil => rfl
  | cons P L ih =>
    rw [count,count,ih,ih (fun i j => f (i+1) j),
      ih (fun i j => f i (j+1)),ih (fun i j => f (i+1) (j+1))]
    unfold mixFour
    ring

/-- `win` is given by `fun i j => if i ≤ m ∧ j ≤ r then 1 else 0`. -/
def win (m r : ℕ) : Pay := fun i j => if i ≤ m ∧ j ≤ r then 1 else 0

/-- `success` is given by `count L (win m r)`. -/
def success (L : List Trial) (m r : ℕ) : ℝ := count L (win m r)

lemma success_unit (L : List Trial) (m r : ℕ) : success L m r ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← count_const L 0]
    apply count_mono
    intros
    unfold win
    split <;> norm_num
  · rw [← count_const L 1]
    apply count_mono
    intros
    unfold win
    split <;> norm_num

/-- The run can stop before call three if the remaining reserve is zero.
Here only trajectories without an abort are credited. -/
theorem enforce (P : Trial) (L : List Trial) (m r : ℕ) :
    success (P::L) m r = mixFour P (success L m r)
      (if m=0 then 0 else success L (m-1) r)
      (if r=0 then 0 else success L m (r-1))
      (if m=0 ∨ r=0 then 0 else success L (m-1) (r-1)) := by
  unfold success
  rw [count]
  congr 1
  · split
    · rename_i h
      rw [← count_const L 0]
      congr 1
      funext i j
      simp [win,h]
    congr 1
    funext i j
    unfold win
    split <;> split <;> first | rfl | omega
  · split
    · rename_i h
      rw [← count_const L 0]
      congr 1
      funext i j
      simp [win,h]
    congr 1
    funext i j
    unfold win
    split <;> split <;> first | rfl | omega
  · split
    · rename_i h
      rw [← count_const L 0]
      congr 1
      funext i j
      rcases h with h|h <;> simp [win,h]
    congr 1
    funext i j
    unfold win
    split <;> split <;> first | rfl | omega

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
