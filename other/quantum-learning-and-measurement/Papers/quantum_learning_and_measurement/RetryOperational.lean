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

public import Papers.quantum_learning_and_measurement.RetryCredit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Operational success for every list and every allowed substitution

Both results here concern one explicit circuit, independent of the true list
and of the failed-call channels. Its success is evaluated before any averaging
over the labels.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)

/-- `passAt` is given by `Circuit.val F noise z (readList hk n r) seed (scoreAt m z)`. -/
def passAt {k : ℝ} (hk : w k < x) (m r : ℕ) : ℝ :=
  Circuit.val F noise z (readList hk n r) seed (scoreAt m z)

lemma program_bound {k : ℝ} (hk : w k < x) (m r : ℕ)
    {p q a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : errorCap k ≤ p) (hr : reserveCap k ≤ q) :
    1 - passAt F z hk m r ≤ tilt p a ^ n / a^(m+1) + tilt q b ^ n / b^(r+1) := by
  have h := two_tails _ m r ha hb hp hq (all_limit F z hk (List.finRange n) he hr)
  rw [all_length,List.length_finRange] at h
  exact (sub_le_sub_left (read_credit F z hk m r) 1).trans h

theorem every_block (m : ℕ) (hn : n = 10000 * m) :
    1 - passAt F z admissible242 m (100*m) ≤
      (9/10:ℝ)^m / (164/100) + (878/1000:ℝ)^m / (105/100) := by
  have h := program_bound F z admissible242 m (100*m)
    (show (1:ℝ) ≤ 164/100 by norm_num) (show (1:ℝ) ≤ 105/100 by norm_num)
    (by norm_num) (by norm_num) robust242.1.le cost242.le
  refine h.trans (add_le_add ?_ ?_)
  · rw [hn]
    simpa only [one_mul] using block_scale (by norm_num [tilt]) (by norm_num) error242 m
  · rw [hn]
    exact block_scale (by norm_num [tilt]) (by norm_num) extra242 m

theorem million_program (hn : n = 1000000) :
    49999/50000 < passAt F z admissible242 100 10000 := by
  have h := (every_block F z 100 hn).trans_lt two_numbers
  norm_num only [Nat.reduceMul] at h
  linarith

/-- `risk` is given by `(9996/10000:ℝ)^(n/10000) + (93/100:ℝ)^(n/10000)`. -/
def risk (n : ℕ) := (9996/10000:ℝ)^(n/10000) + (93/100:ℝ)^(n/10000)

theorem every_length : 1 - passAt F z admissible186 (n/10000) (extra n) ≤ risk n := by
  have h := program_bound F z admissible186 (n/10000) (extra n)
    (show (1:ℝ) ≤ 103/100 by norm_num) (show (1:ℝ) ≤ 105/100 by norm_num)
    (by norm_num) (by norm_num) robust186.1.le cost186.le
  refine h.trans (add_le_add ?_ ?_)
  · simpa only [one_mul] using tail_scale (by norm_num [tilt]) (by norm_num)
      (by norm_num) (by norm_num) error186 n
  · exact tail_scale (by norm_num [tilt]) (by norm_num)
      (by norm_num) (by norm_num) extra186 n

open Filter Topology

theorem risk_vanishes : Tendsto risk atTop (𝓝 0) := by
  have h := (geometric (by norm_num : (0:ℝ) ≤ 9996/10000) (by norm_num)).add
    (geometric (by norm_num : (0:ℝ) ≤ 93/100) (by norm_num))
  rw [zero_add] at h
  exact h

theorem pass_unit {k : ℝ} (hk : w k < x) (m r : ℕ) :
    passAt F z hk m r ∈ Set.Icc (0:ℝ) 1 := by
  have he : ∀ g, scoreAt m z g ∈ Set.Icc (0:ℝ) 1 := by
    intro g
    unfold scoreAt
    split <;> simp
  have h := Circuit.val_range F z noise_range (readList hk n r) seed he
  rw [seed_one] at h
  exact h

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
