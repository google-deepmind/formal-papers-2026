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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseTransition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact gains below the threshold and comparison across it
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


theorem full_next (hm : 0 < m) (v : ℝ) :
    fullRate (m+1) v = (1+1/(m:ℝ)) * (1-loss v) * fullRate m v := by
  have h : (1-loss v) ^ m = (1-loss v) * (1-loss v)^(m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hm]
  rw [fullRate,fullRate,Nat.succ_sub_one,Nat.cast_succ,h]
  have hn : 0 < (m:ℝ) := by positivity
  field_simp

theorem full_nonnegative (m : ℕ) (v : ℝ) : 0 ≤ fullRate m v := by
  rw [fullRate,loss,sub_sub_cancel]
  positivity

theorem full_rises (hm : 0 < m) (h : ((m : ℝ) + 1) * loss v ≤ 1) :
    fullRate m v ≤ fullRate (m+1) v := by
  rw [full_next hm]
  refine le_mul_of_one_le_left (full_nonnegative _ _) ?_
  have hn : 0 < (m:ℝ) := by positivity
  field_simp
  linarith only [h]

theorem full_profile (hv : Valid v) (m : ℕ) :
    fullRate m v = v^2/loss v * profile m (loss v) := by
  have hp := loss_pos hv
  rw [fullRate,profile]
  field_simp

theorem damped_profile (m : ℕ) (v : ℝ) :
    dampedRate m v = v^2/loss v * attenuation m := rfl

theorem crossover (hv : Valid v) (hm : 0 < m) (h : (m : ℝ) * loss v ≤ 1)
    (h' : 1 ≤ ((m : ℝ) + 1) * loss v) :
    dampedRate (m+1) v ≤ fullRate m v := by
  rw [damped_profile,← profile_right hm,full_profile hv]
  have hh : 1/((m:ℝ)+1) ≤ loss v := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  exact mul_le_mul_of_nonneg_left (profile_rises hm (loss_pos hv).le hh h)
    (div_nonneg (sq_nonneg _) (loss_pos hv).le)

theorem transition_ratio (hv : Valid v) (hm : 0 < m) (h : (m : ℝ) * loss v ≤ 1)
    (h' : 1 ≤ ((m : ℝ) + 1) * loss v) :
    ((m:ℝ)/((m:ℝ)+1))^m / ((m:ℝ)*loss v*(1-loss v)^(m-1)) ≤ 1 := by
  have ht := loss_pos hv
  have hu := sub_pos.mpr (loss_lt hv)
  have he : (m:ℝ)/((m:ℝ)+1) = 1 - 1/((m:ℝ)+1) := by
    field_simp
    ring
  rw [div_le_one (by positivity),he]
  have hh : 1/((m:ℝ)+1) ≤ loss v := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hi := profile_rises hm ht.le hh h
  rw [profile_right hm,attenuation,Nat.succ_sub_one,Nat.cast_succ] at hi
  exact hi

theorem damped_falls (hv : Valid v) (hm : 0 < m) :
    dampedRate (m+1) v ≤ dampedRate m v :=
  mul_le_mul_of_nonneg_left (attenuation_decreases hm)
    (div_nonneg (sq_nonneg _) (loss_pos hv).le)

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
