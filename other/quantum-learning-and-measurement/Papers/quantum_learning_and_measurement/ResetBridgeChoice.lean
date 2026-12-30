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

public import Papers.quantum_learning_and_measurement.ResetBridgeOnTime

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the repeated phase across the growing inventory
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


open Filter Topology
variable {n : ℕ} {z : ℝ} {S : ResetInventory.Sequence}


/-- `angle` in choosing the repeated phase across the growing inventory. -/
def angle (z : ℝ) (n : ℕ) (s : Schedule) : Angle where
  θ := min (Real.pi/2) (max 0 (z/(Real.sqrt (attempts n)*s.H)))
  nonneg := le_min Real.pi_div_two_pos.le (le_max_left _ _)
  le := min_le_left _ _

lemma attempts_pos : ∀ᶠ n : ℕ in atTop, 0 < (attempts n : ℝ) := by
  filter_upwards [eventually_ge_atTop 4] with n h
  exact Nat.cast_pos.mpr (Nat.div_pos h (by decide))

lemma raw_limit (S : ResetInventory.Sequence) (z : ℝ) :
    Tendsto (fun n => z/(Real.sqrt (attempts n)*(S.schedule n).H)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono' _ ?_ S.H_limit)
  filter_upwards [attempts_pos] with n h
  have hu := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.cast_pos.mp h))
  exact le_mul_of_one_le_left (S.schedule n).positive.le hu

theorem chosen (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    ∀ᶠ n in atTop, (angle z n (S.schedule n)).θ =
      z/(Real.sqrt (attempts n)*(S.schedule n).H) := by
  filter_upwards [(raw_limit S z).eventually (gt_mem_nhds Real.pi_div_two_pos)] with n h
  have hh := (S.schedule n).positive
  simp only [angle]
  rw [max_eq_right (by positivity),min_eq_right h.le]

theorem angle_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n => (angle z n (S.schedule n)).θ) atTop (𝓝 0) :=
  (raw_limit S z).congr' ((chosen S hz).mono fun _ h => h.symm)

lemma squared (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    ∀ᶠ n in atTop, ((angle z n (S.schedule n)).θ*(S.schedule n).H)^2 =
      z^2/(attempts n:ℝ) := by
  filter_upwards [chosen S hz] with n h
  rw [h,div_mul_eq_div_div,div_mul_cancel₀ _ (S.schedule n).positive.ne',
    div_pow,Real.sq_sqrt (by positivity)]

theorem burst_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n => burst (S.schedule n) (angle z n (S.schedule n))) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := z^2)).div_atTop S.growth).congr' ?_
  filter_upwards [squared S hz] with n h
  rw [burst,h,div_mul_eq_div_div]

theorem weak (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    ∀ᶠ n in atTop, Weak (S.schedule n) (angle z n (S.schedule n)) := by
  filter_upwards [S.growth.eventually_gt_atTop 0,
    (angle_limit S hz).eventually (gt_mem_nhds zero_lt_one),
    (burst_limit S hz).eventually (gt_mem_nhds zero_lt_one)] with n hp ha hb
  exact ⟨pos_of_mul_pos_right hp (by positivity),ha.le,hb.le⟩

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
