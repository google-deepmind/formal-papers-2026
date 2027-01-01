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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewBellman

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

theorem scale (γ : Angle) (m : ℕ) (L : Set (List ℕ)) :
    (design γ m L).info = γ.θ^2 * F m L := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases ha : available m L
    · have he (q : Fin m → ℝ) : result γ L q = γ.θ^2 * objective L q := by
        rw [result,objective,mul_pow,mul_add,Finset.mul_sum]
        refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
        have hi : m - duration i < m := Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (Nat.succ_pos _)
        rw [ih _ hi,atEnd]
        ring
      obtain ⟨p,hp,ht⟩ := (best γ ha).1
      obtain ⟨q,hq,hu⟩ := (bellman ha).1
      apply le_antisymm
      · rw [ht,he]
        exact mul_le_mul_of_nonneg_left ((bellman ha).2 p hp) (sq_nonneg _)
      · rw [hu,← he]
        exact (best γ ha).2 q hq
    · have hf (a : Angle) : design a m L = .done := by rw [design,dite_eq_right ha]
      rw [F,hf,hf,Tree.info,mul_zero]

lemma duration_pos (i : Fin m) : 0 < duration i := Nat.succ_pos _
lemma duration_le (i : Fin m) : duration i ≤ m := i.isLt

lemma gain_one {q : Fin m → ℝ} (hq : Choice L q) (hm : 0 < m) : 1 ≤ gain q duration m := by
  have hq' : survival q duration 0 = 1 := by
    simp only [survival,ite_eq_left (duration_pos _),hq.2.1]
  have hi := single_le_sum (f := fun n => √(survival q duration n))
    (fun _ _ => Real.sqrt_nonneg _) (mem_range.mpr hm)
  rw [hq',Real.sqrt_one] at hi
  exact hi

theorem F_one (hl : Schedules m L) (hm : 0 < m) : 1 ≤ F m L := by
  obtain ⟨q,hq,he⟩ := (bellman (active hl hm)).1
  rw [he,objective]
  exact (one_le_pow₀ (gain_one hq hm)).trans (le_add_of_nonneg_right
    (sum_nonneg fun i _ => mul_nonneg (hq.1 i) (F_nonneg _ _)))

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
