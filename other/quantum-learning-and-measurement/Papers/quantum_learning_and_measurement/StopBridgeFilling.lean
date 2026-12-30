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

public import Papers.quantum_learning_and_measurement.StopBridgeRounded

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `sample` is given by `histogram L n (counts n)`. -/
def sample (n L : ℕ) := histogram L n (counts n)

lemma sample_positive (n : ℕ) (hl : 0 < L) : Positive (sample n L) :=
  histogram_positive (counts_antitone n) (counts_zero n).ge hl

lemma sample_cap (n L : ℕ) : Cap (sample n L) L := histogram_cap _ _ _

lemma sample_level (n : ℕ) (hj : j < L) : levels (sample n L) j = counts n j :=
  congrArg Nat.cast (histogram_tall (counts_antitone n) (counts_zero n).le hj)

lemma sample_time (n L : ℕ) : (sample n L).sum ≤ 2*n := by
  have hh : ((sample n L).sum:ℝ) ≤ n * (5/4:ℝ) := by
    rw [← (sample_cap n L).moments.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inverseSquare_sum L) (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [sample_level n (mem_range.mp hj)]
    exact counts_upper n j
  have he : ((sample n L).sum:ℝ) ≤ 2 * (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast he

lemma sample_energy (n L : ℕ) : energy (sample n L) ≤ n * shifted L 0 := by
  rw [← (sample_cap n L).moments.2,← unit_sum_eq,Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [sample_level n (mem_range.mp hj)]
  exact counts_energy n j

lemma sample_root (n L : ℕ) : √(n:ℝ) * shifted L 0 - L ≤ totalRoot L (sample n L) := by
  have hh := sum_le_sum (s:=range L) (fun j _ => counts_root n j)
  rw [sum_sub_distrib,← Finset.mul_sum,unit_sum_eq,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  refine hh.trans_eq ?_
  exact sum_congr rfl fun j hj => by rw [sample_level n (mem_range.mp hj)]

lemma Positive.add {C : Multiset ℕ} (h : Positive B) (k : Positive C) : Positive (B+C) :=
  fun i hi => (Multiset.mem_add.mp hi).elim (h i) (k i)

lemma Cap.add {C : Multiset ℕ} (h : Cap B L) (k : Cap C L) : Cap (B+C) L :=
  fun i hi => (Multiset.mem_add.mp hi).elim (h i) (k i)

lemma energy_add (B C : Multiset ℕ) : energy (B+C) = energy B + energy C := by
  simp [energy]

lemma levels_add (B C : Multiset ℕ) (j : ℕ) :
    levels (B+C) j = levels B j + levels C j := by
  simp [levels,tall]

lemma totalRoot_add (B C : Multiset ℕ) (L : ℕ) :
    totalRoot L B ≤ totalRoot L (B+C) := by
  unfold totalRoot spanSum
  refine sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_
  rw [levels_add]
  exact le_add_of_nonneg_right (levels_nonneg C j)

/-- `filled` is given by `sample (m/2) L + ones (m - (sample (m/2) L).sum)`. -/
def filled (m L : ℕ) := sample (m/2) L + ones (m - (sample (m/2) L).sum)

lemma filled_positive (m : ℕ) (hl : 0 < L) : Positive (filled m L) :=
  (sample_positive _ hl).add (ones_positive _)

lemma filled_cap (m : ℕ) (hl : 0 < L) : Cap (filled m L) L :=
  (sample_cap _ _).add (ones_cap _ hl)

lemma filled_sum (m L : ℕ) : (filled m L).sum = m := by
  rw [filled,Multiset.sum_add,ones_sum]
  have hh := sample_time (m/2) L
  omega

lemma filled_energy (m L : ℕ) :
    energy (filled m L) ≤ ((m/2:ℕ):ℝ) * shifted L 0 + m := by
  rw [filled,energy_add,ones_energy]
  exact add_le_add (sample_energy _ _) (Nat.cast_le.mpr (Nat.sub_le _ _))

lemma filled_root (m L : ℕ) :
    √((m/2:ℕ):ℝ) * shifted L 0 - L ≤ totalRoot L (filled m L) :=
  (sample_root _ _).trans (totalRoot_add _ _ _)

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
