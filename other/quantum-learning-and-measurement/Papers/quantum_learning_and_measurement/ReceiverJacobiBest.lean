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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiEnd
public import Papers.quantum_learning_and_measurement.ReceiverJacobiDynamic
public import Papers.quantum_learning_and_measurement.ReceiverJacobiOther

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bracketing the two optimized precisions on the Jacobi waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- `unrestricted` is given by `best (Report actual) refitted`. -/
def unrestricted := best (Report actual) refitted
/-- `oneRead` is given by `best lastRead fitEnd`. -/
def oneRead := best lastRead fitEnd

theorem free_bracket :
    fiveBound ≤ unrestricted ∧ unrestricted ≤ (cap:ℝ) := by
  refine ⟨?_,optimum_ceiling.best_le (Nat.cast_nonneg _)⟩
  obtain ⟨f,s,h,hs,hz,_,hl⟩ := five_available
  apply hl.trans
  refine optimum_ceiling.le_best (Nat.cast_nonneg _) ?_
  exact ⟨f,s,fixed_report h,hs,by rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero]⟩

theorem last_bracket :
    oneBound ≤ oneRead ∧ oneRead ≤ (capEnd:ℝ) := by
  refine ⟨?_,end_ceiling.best_le (Nat.cast_nonneg _)⟩
  obtain ⟨f,s,h,hs,hz,_,hl⟩ := one_available
  apply hl.trans
  refine end_ceiling.le_best (Nat.cast_nonneg _) ?_
  exact ⟨f,s,h,hs,by rw [hz,zero_pow (by decide : 2 ≠ 0),sub_zero]⟩

/-- `infoLo` is given by `(1+gainLo)^2 * (low * (lowScale:ℝ))^2`. -/
def infoLo := (1+gainLo)^2 * (low * (lowScale:ℝ))^2
/-- `infoHi` is given by `(1+gainHi)^2 * (top * (highScale:ℝ)^2)`. -/
def infoHi := (1+gainHi)^2 * (top * (highScale:ℝ)^2)

theorem info_bounds {w : Fit} (hw : optimal w) :
    infoLo ≤ info w ∧ info w ≤ infoHi := by
  have hh := reference_pos
  have hp := selected_pos w
  have ha : 0 < 1 + gainLo := by norm_num [gainLo]
  obtain ⟨hb,hc⟩ := slope_band hw
  have hl : (low*(lowScale:ℝ))^2 ≤ planValue w selected := by
    have hz : 0 < low := by norm_num [low]
    exact le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left scale_bounds.1 hz.le) 2) (five_lower w)
  have hu : planValue w selected ≤ top * (highScale:ℝ)^2 :=
    (plan_ceiling hw.2.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le scale_bounds.2 2) (by norm_num [top]))
  exact ⟨mul_le_mul (pow_le_pow_left₀ ha.le hb.le 2) hl (sq_nonneg _) (sq_nonneg _),
    mul_le_mul (pow_le_pow_left₀ (ha.trans hb).le hc.le 2) hu hp.le (sq_nonneg _)⟩

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
