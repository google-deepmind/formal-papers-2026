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

public import Papers.quantum_learning_and_measurement.GateTetraNoiseCheck
public import Papers.quantum_learning_and_measurement.GateTetraHalfCheck

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed positive error tolerance separates the testers under noise
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {n : ℕ} {X : Label → Mat Space} {s : ℝ}

private lemma before {a b k l : ℝ} {n : ℕ} (h : k < a ^ n ∧ a ^ n < l)
    (h0 : 0 ≤ a) (hab : a ≤ b) {m : ℕ} (hb : b ≤ 1) (hm : m ≤ n) :
    k < b^m := by
  exact h.1.trans_le ((pow_le_pow_left₀ h0 hab n).trans
    (pow_le_pow_of_le_one (h0.trans hab) hb hm))

private lemma after {a b k l : ℝ} {n : ℕ} (h : k < b ^ n ∧ b ^ n < l)
    (h0 : 0 ≤ a) (hab : a ≤ b) {m : ℕ} (ha : a ≤ 1) (hm : n ≤ m) :
    a^m < l := by
  exact ((pow_le_pow_of_le_one h0 ha hm).trans (pow_le_pow_left₀ h0 hab n)).trans_lt h.2

private lemma control {a b k l : ℝ} {n : ℕ} (h : k < b ^ n ∧ b ^ n < l)
    (h0 : 0 ≤ a) (hab : a ≤ b) : a^n ≤ l := (pow_le_pow_left₀ h0 hab n).trans h.2.le

theorem crossing (n : ℕ) :
    optimum ^ n < 1/2 ↔ 4474 ≤ n := by
  have h0 : 0 ≤ optimum := optimum_pos.le
  have h1 : optimum ≤ 1 := by linarith [error_bounds.1]
  constructor
  · intro h
    by_contra! hn
    have hl := before before_half (by norm_num) optimum_digits.1.le h1 (show n ≤ 4473 by omega)
    exact (show (1/2:ℝ) < 0.500002 by norm_num).not_ge (hl.trans h).le
  intro hn
  exact (after after_half h0 optimum_digits.2.le h1 hn).trans (by norm_num)

lemma ordinary_rate (h : channelFault X s) (hs : 0.99999 ≤ s) :
    (1 - s*(1-optimum)/2)^10000 ≤ 0.465 := by
  have ha : 0 ≤ 1 - s*(1-optimum)/2 := by
    nlinarith only [h.1,h.2.1,mul_nonneg h.1 optimum_pos.le]
  have hb : 1 - s*(1-optimum)/2 ≤ 0.99992254 := by
    linarith only [mul_le_mul hs error_bounds.1.le (by norm_num) h.1]
  exact control noise_cap ha hb

lemma joint_rate (h : channelFault X s) (hs : 0.99999 ≤ s) :
    (1 + (1-s))^10000 ≤ 1.12 := by
  have hl : 0 ≤ 1 + (1-s) := by linarith [h.2.1]
  exact control noise_floor hl (by linarith)

theorem ordinary_accuracy (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ)
    {E : Panel (10000 * m)} (he : admissibleOn memory E) : pass X E m ≤ (0.93:ℝ)^m := by
  have hu := ordinary_tail he h m
  rw [pow_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1/2:ℝ)^m)
  rw [← mul_pow,show 1/2 * (0.93:ℝ) = 0.465 by norm_num]
  apply hu.trans
  apply pow_le_pow_left₀ _ (ordinary_rate h hs)
  exact Even.pow_nonneg (by decide : Even 10000) _

theorem joint_accuracy (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ) :
    1 - (0.56:ℝ)^m ≤ pass X (built effect : Panel (10000*m)) m := by
  rw [sub_le_comm]
  have hu := perfect_tail h (10000*m) m
  rw [pow_mul] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  rw [← mul_pow,show 2 * (0.56:ℝ) = 1.12 by norm_num]
  exact hu.trans (pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even 10000) _) (joint_rate h hs) _)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
