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

public import Papers.quantum_learning_and_measurement.StopBridgePartition

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma odd_sum (n : ℕ) : ∑ j ∈ range n, (2*(j:ℝ) + 1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

lemma odd_mark (hi : i ≤ L) : ∑ j ∈ range L, (2*(j:ℝ) + 1) * mark i j = (i:ℝ)^2 := by
  have he : (range L).filter (fun j => j < i) = range i := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun hj => hj.trans_le hi
  simp only [mark,mul_ite,mul_one,mul_zero,← sum_filter,he,odd_sum]

lemma Cap.moments (hc : Cap B L) :
    ∑ j ∈ range L, levels B j = (B.sum:ℝ) ∧
    ∑ j ∈ range L, (2*(j:ℝ) + 1) * levels B j = energy B := by
  induction B using Multiset.induction_on with
  | empty => simp [levels,tall,energy]
  | cons i B ih =>
    have hi := hc i (by simp)
    obtain ⟨h1,h2⟩ := ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))
    have he : ∑ j ∈ range L, mark i j = (i:ℝ) := tail_count hi
    simp only [levels_cons,mul_add,sum_add_distrib,h1,h2,he,odd_mark hi,
      Multiset.sum_cons,Nat.cast_add,energy_cons]
    exact ⟨add_comm _ _,add_comm _ _⟩

lemma histogram_energy (L n : ℕ) (f : ℕ → ℕ) :
    energy (histogram L n f) = ∑ i ∈ range n, (width L f i : ℝ)^2 := by
  rw [energy,histogram,Multiset.map_map,← Finset.range_val]
  rfl

lemma tall_antitone (B : Multiset ℕ) : Antitone (tall B) := fun _ _ h => tall_mono B h

lemma Cap.energy_sorted (hc : Cap B L) :
    energy B = ∑ i ∈ range B.card, (width L (tall B) i : ℝ)^2 := by
  rw [← histogram_energy,← hc.moments.2,← (histogram_cap L B.card (tall B)).moments.2]
  refine sum_congr rfl fun j hj => ?_
  rw [levels,levels,histogram_tall (tall_antitone B) (tall_le B 0) (mem_range.mp hj)]

lemma tall_rec (B : Multiset ℕ) (i : ℕ) :
    tall B i = tall B (i+1) + B.count (i+1) := by
  induction B using Multiset.induction_on with
  | empty => simp [tall]
  | cons a B ih =>
    rw [tall_cons,tall_cons,Multiset.count_cons]
    split_ifs <;> omega

lemma Cap.tall_zero (hc : Cap B L) (hj : L ≤ j) : tall B j = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨i,hi,hh⟩ := Multiset.countP_pos.mp h
  exact hh.not_ge ((hc i hi).trans hj)

lemma Positive.reconstruct (hp : Positive B) (hc : Cap B L) :
    histogram L B.card (tall B) = B := by
  by_cases hl : L = 0
  · have he : B = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
      (fun i hi => (hp i hi).not_ge ((hc i hi).trans_eq hl))
    simp [he,histogram]
  have hn := Nat.pos_of_ne_zero hl
  have hp' := histogram_positive (tall_antitone B) (le_of_eq (Multiset.countP_eq_card.mpr hp).symm)
      hn
  let C := histogram L B.card (tall B)
  have he (i : ℕ) : tall C i = tall B i := by
    by_cases hi : i < L
    · exact histogram_tall (tall_antitone B) (tall_le B 0) hi
    rw [hc.tall_zero (le_of_not_gt hi)]
    exact (histogram_cap _ _ _).tall_zero (le_of_not_gt hi)
  apply Multiset.ext.mpr
  rintro (_|i)
  · rw [Multiset.count_eq_zero_of_notMem (show 0 ∉ C from fun h => (lt_irrefl 0) (hp' _ h)),
      Multiset.count_eq_zero_of_notMem (show 0 ∉ B from fun h => (lt_irrefl 0) (hp _ h))]
  have hh := tall_rec C i
  rw [he,he,tall_rec B i] at hh
  exact (Nat.add_left_cancel hh).symm

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
