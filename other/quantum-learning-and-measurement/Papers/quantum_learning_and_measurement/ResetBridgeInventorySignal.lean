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

public import Papers.quantum_learning_and_measurement.ResetBridgeInventoryBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Squeezing the root-sum signal between two logarithms
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail

namespace Geometric

variable {M : ℝ} {L n : ℕ} {g : Grid n}


lemma upper_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)/(b+a) ≤ (Real.log b - Real.log a)/2 := by
  linarith only [(log_step ha hab).1]

lemma lower_step {a b : ℝ} (hm : 1 ≤ M) (ha : 0 ≤ a) (hab : a < b)
    (h : M * (b - a) ≤ a + M) :
    Real.log (b+M) - Real.log (a+M) ≤ (2+1/M)*((b-a)/(b+a)) := by
  have hm' : 0 < M := by linarith
  have hb := ha.trans_lt hab
  have he : b+a ≤ (2+1/M)*(a+M) := by
    field_simp
    nlinarith
  refine ((log_step (show 0 < a+M by positivity) (add_le_add_left hab.le M)).2).trans ?_
  rw [add_sub_add_right_eq_sub,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab.le)).trans_eq (by ring)

theorem signal_lower (hm : 1 ≤ M) (hL : 0 < L) :
    (Real.log L - Real.log M)/(2+1/M) ≤ (grid M L).factor 0 := by
  let f := fun i => Real.log ((grid M L).b i + M)
  have hm' : 0 < M := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  rw [Grid.factor,mul_comm,Finset.mul_sum]
  refine le_trans (b := ∑ i ∈ range (count M L), (f (i+1) - f i)) ?_ ?_
  · rw [sum_range_sub]
    simp only [f,last,(grid M L).origin,Nat.cast_zero,zero_add]
    exact sub_le_sub (Real.log_le_log (Nat.cast_pos.mpr hL)
      (le_add_of_nonneg_right hm'.le)) le_rfl
  · apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    simp only [Grid.weight,add_zero]
    exact lower_step hm (Nat.cast_nonneg _) (Nat.cast_lt.mpr ((grid M L).step i hi'))
      (ceiling_step hm' hi')

theorem signal_upper (M : ℝ) (hL : 0 < L) :
    (grid M L).factor 0 ≤ 1+Real.log L/2 := by
  let f := fun i => Real.log ((grid M L).b i)/2
  have h (i : ℕ) (hi : i < count M L) :
      (grid M L).weight 0 i ≤ (if i = 0 then 1 else 0) + (f (i+1)-f i) := by
    by_cases hz : i = 0
    · simp [hz,Grid.weight,Grid.width,Grid.height,(grid M L).origin,first M hL,f]
    simp only [ite_eq_right hz,zero_add,f,← sub_div,Grid.weight,add_zero]
    exact upper_step (positive (by omega) hi.le) (Nat.cast_le.mpr ((grid M L).step _ hi).le)
  refine (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans_eq ?_
  rw [sum_add_distrib,sum_range_sub]
  simp [f,(grid M L).origin,last,count_pos M hL]

end Geometric
end QuantumLearning.ResetInventory

end

end Papers.quantum_learning_and_measurement
