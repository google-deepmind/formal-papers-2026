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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseRepeat

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite budgets, exact multiples and the cost of unused calls
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


theorem Visible.bellman_upper (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    bellman v L m ≤ (m:ℝ) * price L v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [bellman_zero]
    obtain ⟨n,hn,hL,hM,he⟩ := bellman_choice v hl hm
    have h := ih (m-n) (Nat.sub_lt hm hn)
    rw [Nat.cast_sub hM] at h
    rw [he]
    linarith only [hv.deadline_le hL,h]

theorem Visible.divisible (hv : Visible v) (hl : 0 < L) (h : period L v ∣ m) :
    bellman v L m = (m:ℝ) * price L v := by
  apply le_antisymm (hv.bellman_upper hl m)
  obtain ⟨r,hr⟩ := h
  obtain ⟨_,_,_,_,_,_,hp,he⟩ := hv.repeated hl r
  rw [hr,Nat.mul_comm,Nat.cast_mul,← he]
  exact hp.policy.upper hv

theorem Visible.monotone (hv : Visible v) (hl : 0 < L) :
    Monotone (bellman v L) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := bellman_step v Nat.one_pos hl (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at h
  exact (le_add_of_nonneg_left (hv.nonnegative 1)).trans h

theorem Visible.blocks (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    ((m/period L v : ℕ):ℝ) * period L v * price L v ≤ bellman v L m := by
  have h := hv.monotone hl (Nat.div_mul_le_self m (period L v))
  rw [hv.divisible hl (dvd_mul_left _ _),Nat.cast_mul] at h
  exact h

theorem Visible.error (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    0 ≤ (m:ℝ)*price L v - bellman v L m ∧
    (m:ℝ)*price L v - bellman v L m ≤ (period L v : ℝ)*price L v := by
  refine ⟨sub_nonneg.mpr (hv.bellman_upper hl m),?_⟩
  have h : m ≤ period L v + m / period L v * period L v := by
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div m (period L v)).symm.trans_le
      (Nat.add_le_add_right (Nat.mod_lt _ (hv.period_positive hl)).le _)
  have h' : (m:ℝ) ≤ (period L v:ℝ) + (m / period L v : ℕ) * (period L v:ℝ) := by
    exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right h' (price_nonneg L v),hv.blocks hl m]

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
