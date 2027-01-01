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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

lemma mean_eq (p : Ω → ℝ) (hl : ∀ i, depth i ≤ m) :
    ∑ j ∈ range m, survival p depth j = mean p depth := by
  unfold survival mean
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show (range m).filter (fun j => j < depth i) = range (depth i) from ?_]
  · simp [mul_comm]
  · ext j
    simp only [mem_filter,mem_range]
    have := hl i
    omega

lemma gain_sq {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, depth i ≤ m) :
    gain p depth m ^ 2 ≤ m * mean p depth := by
  have h := StopBridge.Dyadic.sq_sum m (fun j => √(survival p depth j))
  simp only [Real.sq_sqrt (survival_nonneg hp depth _),mean_eq p hl] at h
  exact h

theorem F_bound (m : ℕ) (L : Set (List ℕ)) : F m L ≤ (m:ℝ)^2 := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases ha : available m L
    · obtain ⟨q,hq,he⟩ := (bellman ha).1
      rw [he,objective]
      refine (add_le_add_left (gain_sq hq.1 duration_le) _).trans ?_
      rw [mean,Finset.mul_sum,← sum_add_distrib]
      calc
        _ ≤ ∑ i, q i * (m:ℝ)^2 := by
          refine sum_le_sum fun i _ => ?_
          have hi := duration_le i
          have hpos := duration_pos i
          have hb := ih (m-duration i) (by omega) (after L (duration i))
          rw [Nat.cast_sub hi] at hb
          have hk : (m:ℝ) * duration i + atEnd m L (duration i) ≤ (m:ℝ)^2 := by
            unfold atEnd
            nlinarith only [hb,mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr hi : (duration i:ℝ) ≤ m) (Nat.cast_nonneg (duration i))]
          rw [mul_left_comm (m:ℝ),← mul_add]
          exact mul_le_mul_of_nonneg_left hk (hq.1 i)
        _ = _ := by rw [← Finset.sum_mul,hq.2.1,one_mul]
    · rw [F,design,dite_eq_right ha,Tree.info]
      exact sq_nonneg _

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
