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

public import Papers.quantum_learning_and_measurement.StopBridgeCrossCounts
public import Papers.quantum_learning_and_measurement.StopBridgeSamplingCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma remaining_draw (h : B ≠ 0) (j : ℕ) :
    ∑ i ∈ B.toFinset, draw B i * levels (B.erase i) j = shrink B ^ 2 * levels B j := by
  rw [(draw_law h).remaining,draw_tail,shrink_sq,← part_mul]
  ring

lemma root_pair_aux {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x * √y) * (z ^ 3 * (√x * √y)) = y * (√(z^2 * x) * (z^2 * x)) := by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz]
  have he := Real.sq_sqrt hy
  linear_combination (x * z ^ 3 * √x) * he

lemma root_pair_right (h : B ≠ 0) (hj : j ≤ k) :
    shrink B ^ 3 * (√(levels B j) * √(levels B k)) ≤
      ∑ i ∈ B.toFinset, draw B i * (√(levels (B.erase i) j) * √(levels (B.erase i) k)) := by
  have hh := (draw_law h).three_halves (fun _ _ => levels_nonneg _ _) (remaining_draw h j)
  have hn := levels_nonneg B k
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,Real.sqrt_zero,mul_zero,mul_zero]
    exact sum_nonneg fun i hi => mul_nonneg ((draw_law h).nonneg i hi) (by positivity)
  have hx := hp.trans_le (levels_mono B hj)
  apply le_of_mul_le_mul_left _ (mul_pos hx (Real.sqrt_pos_of_pos hp))
  rw [root_pair_aux hn (shrink_nonneg B),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh hn).trans ?_
  rw [← draw_cross B hj]
  apply mul_le_mul_of_nonneg_left _ hx.le
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (√(levels B k)),mul_left_comm (√(levels B k)) (√(levels (B.erase i) j))]
  apply mul_le_mul_of_nonneg_left _ ((draw_law h).nonneg i hi)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have he := Real.sqrt_le_sqrt (levels_erase_le (Multiset.mem_toFinset.mp hi) k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
  rw [← sq,Real.sq_sqrt (levels_nonneg _ _)]

lemma root_pair (h : B ≠ 0) (j k : ℕ) :
    shrink B ^ 3 * (√(levels B j) * √(levels B k)) ≤
      ∑ i ∈ B.toFinset, draw B i * (√(levels (B.erase i) j) * √(levels (B.erase i) k)) := by
  rcases le_total j k with hj|hk
  · exact root_pair_right h hj
  simpa only [mul_comm (√(levels B k)) (√(levels B j)),
    mul_comm (√(levels (B.erase _) k)) (√(levels (B.erase _) j))] using root_pair_right h hk

lemma totalRoot_square (L : ℕ) (B : Multiset ℕ) :
    totalRoot L B ^ 2 = ∑ j ∈ range L, ∑ k ∈ range L, √(levels B j) * √(levels B k) := by
  simp only [totalRoot,spanSum,sq,← Finset.mul_sum,← Finset.sum_mul]

lemma draw_square (h : B ≠ 0) (L : ℕ) :
    shrink B ^ 3 * totalRoot L B ^ 2 ≤
      ∑ i ∈ B.toFinset, draw B i * totalRoot L (B.erase i) ^ 2 := by
  simp_rw [totalRoot_square,Finset.mul_sum]
  rw [sum_comm (s:=B.toFinset)]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm (s:=B.toFinset)]
  exact sum_le_sum fun k _ => root_pair h j k

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
