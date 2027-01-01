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

public import Papers.quantum_learning_and_measurement.StopBridgeStock

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `tall` is given by `B.countP (j < ·)`. -/
def tall (B : Multiset ℕ) (j : ℕ) := B.countP (j < ·)

/-- `levels` is given by `tall B j`. -/
def levels (B : Multiset ℕ) (j : ℕ) : ℝ := tall B j

/-- `totalRoot` is given by `spanSum L (levels B)`. -/
def totalRoot (L : ℕ) (B : Multiset ℕ) := spanSum L (levels B)

/-- `mark` is given by `if j < i then 1 else 0`. -/
def mark (i j : ℕ) : ℝ := if j < i then 1 else 0

lemma mark_nonneg (i j : ℕ) : 0 ≤ mark i j := by unfold mark; split <;> norm_num

lemma mark_le (i j : ℕ) : mark i j ≤ 1 := by unfold mark; split <;> norm_num

lemma mark_mul (i : ℕ) (h : j ≤ k) : mark i j * mark i k = mark i k := by
  by_cases hk : k < i
  · simp [mark,h.trans_lt hk,hk]
  simp [mark,hk]

lemma reach_mark (D : Finset ℕ) (q : ℕ → ℝ) (j : ℕ) :
    reach D q j = ∑ i ∈ D, q i * mark i j := by
  simp [reach,mark,mul_ite]

lemma levels_nonneg (B : Multiset ℕ) (j : ℕ) : 0 ≤ levels B j := Nat.cast_nonneg _

lemma totalRoot_nonneg (L : ℕ) (B : Multiset ℕ) : 0 ≤ totalRoot L B := by
  unfold totalRoot spanSum
  exact sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma tall_le (B : Multiset ℕ) (j : ℕ) : tall B j ≤ B.card := Multiset.countP_le_card _ _

lemma levels_le (B : Multiset ℕ) (j : ℕ) : levels B j ≤ B.card := Nat.cast_le.mpr (tall_le B j)

lemma tall_mono (B : Multiset ℕ) (h : j ≤ k) : tall B k ≤ tall B j := by
  induction B using Multiset.induction_on with
  | empty => simp [tall]
  | cons i B ih =>
    unfold tall at ih ⊢
    simp only [Multiset.countP_cons]
    split_ifs <;> omega

lemma levels_mono (B : Multiset ℕ) (h : j ≤ k) : levels B k ≤ levels B j :=
  Nat.cast_le.mpr (tall_mono B h)

lemma levels_zero (hp : Positive B) : levels B 0 = B.card := by
  rw [levels,tall,Multiset.countP_eq_card.mpr hp]

lemma tall_cons (B : Multiset ℕ) (i j : ℕ) :
    tall (i ::ₘ B) j = tall B j + if j < i then 1 else 0 :=
  Multiset.countP_cons _ _ _

lemma levels_cons (B : Multiset ℕ) (i j : ℕ) :
    levels (i ::ₘ B) j = levels B j + mark i j := by
  simp [levels,tall_cons,mark,apply_ite Nat.cast]

lemma levels_erase (hi : i ∈ B) (j : ℕ) :
    levels (B.erase i) j = levels B j - mark i j := by
  apply eq_sub_iff_add_eq.mpr
  rw [← levels_cons,Multiset.cons_erase hi]

lemma levels_erase_le (hi : i ∈ B) (j : ℕ) : levels (B.erase i) j ≤ levels B j := by
  rw [levels_erase hi]
  exact sub_le_self _ (mark_nonneg i j)

lemma mark_le_levels (hi : i ∈ B) (j : ℕ) : mark i j ≤ levels B j := by
  rw [← sub_nonneg,← levels_erase hi]
  exact levels_nonneg _ _

lemma levels_split (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
    0 < levels B a ∧ levels B a < B.card := by
  have hne : tall B a ≠ B.card :=
    fun he => (lt_irrefl a) (Multiset.countP_eq_card.mp he a ha)
  have hlt := (tall_le B a).lt_of_ne hne
  exact ⟨Nat.cast_pos.mpr (Multiset.countP_pos.mpr ⟨b,hb,hab⟩),Nat.cast_lt.mpr hlt⟩

lemma Weights.remaining (h : Weights B.toFinset q) (j : ℕ) :
    ∑ i ∈ B.toFinset, q i * levels (B.erase i) j = levels B j - reach B.toFinset q j := by
  rw [reach_mark,← h.average (levels B j),← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [levels_erase (Multiset.mem_toFinset.mp hi),mul_sub]

lemma Weights.covered (h : Weights B.toFinset q) (j : ℕ) :
    reach B.toFinset q j ≤ levels B j := by
  rw [← sub_nonneg,← h.remaining]
  exact sum_nonneg fun i hi => mul_nonneg (h.nonneg i hi) (levels_nonneg _ _)

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
