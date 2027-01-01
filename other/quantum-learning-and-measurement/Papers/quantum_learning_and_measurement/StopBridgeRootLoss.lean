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

public import Papers.quantum_learning_and_measurement.StopBridgeStrict

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `part` is given by `1 / B.card`. -/
def part (B : Multiset ℕ) : ℝ := 1 / B.card

/-- `shrink` is given by `Real.sqrt (1 - part B)`. -/
def shrink (B : Multiset ℕ) := Real.sqrt (1 - part B)

lemma part_nonneg (B : Multiset ℕ) : 0 ≤ part B := by unfold part; positivity

lemma part_le (B : Multiset ℕ) : part B ≤ 1 := by
  by_cases h : B = 0
  · simp [part,h]
  have he : 1 ≤ (B.card:ℝ) := Nat.one_le_cast.mpr (Multiset.card_pos.mpr h)
  exact (div_le_iff₀ (card_positive h)).mpr (by linarith)

lemma part_mul (B : Multiset ℕ) (x : ℝ) : part B * x = x / B.card := by
  rw [part,one_div,inv_mul_eq_div]

lemma shrink_nonneg (B : Multiset ℕ) : 0 ≤ shrink B := Real.sqrt_nonneg _

lemma shrink_sq (B : Multiset ℕ) : shrink B ^ 2 = 1 - part B :=
  Real.sq_sqrt (sub_nonneg.mpr (part_le B))

lemma shrink_linear (B : Multiset ℕ) : shrink B ≤ 1 - part B / 2 := by
  linarith [sq_nonneg (1 - shrink B),shrink_sq B]

lemma shrink_bound (B : Multiset ℕ) : shrink B * (1 + part B / 2) ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_right (shrink_linear B)
    (show 0 ≤ 1 + part B / 2 from by have := part_nonneg B; positivity)
  nlinarith [sq_nonneg (part B)]

lemma sqrt_loss {x : ℝ} (hx : 1 ≤ x) :
    2 * x * (√x - √(x - 1)) ≤ √x + 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ x from by linarith)
  have ht := Real.sq_sqrt (show 0 ≤ x - 1 from by linarith)
  have hn := Real.sqrt_nonneg (x-1)
  have hd := sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_self x zero_le_one))
  have he : (√x - √(x-1)) * (√x + √(x-1)) = 1 := by linarith
  have hle : (√x - √(x-1)) * √x ≤ 1 := by nlinarith [mul_nonneg hd hn]
  have hs1 : 1 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hd1 : √x - √(x-1) ≤ 1 := by nlinarith
  calc
    _ = √x * ((√x - √(x-1)) * (√x + √(x-1))) +
        (√x - √(x-1)) * √x * (√x - √(x-1)) := by
      rw [← hs]
      simp [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    _ ≤ _ := by
      rw [he,mul_one]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hle hd).trans (by rwa [one_mul]))

lemma levels_loss (B : Multiset ℕ) (j : ℕ) :
    2 * levels B j * (√(levels B j) - √(levels B j - 1)) ≤ √(levels B j) + 1 := by
  unfold levels
  rcases Nat.eq_zero_or_pos (tall B j) with he|hp
  · simp [he]
  exact sqrt_loss (Nat.one_le_cast.mpr hp)

lemma draw_sqrt (h : B ≠ 0) (j : ℕ) :
    shrink B * √(levels B j) - part B / 2 ≤
      ∑ i ∈ B.toFinset, draw B i * √(levels (B.erase i) j) := by
  have he := draw_affine h j (fun t => Real.sqrt (levels B j - t))
  simp only [sub_zero,← part_mul] at he
  have hh := mul_le_mul_of_nonneg_left (levels_loss B j) (part_nonneg B)
  have ht := mul_le_mul_of_nonneg_right (shrink_linear B) (Real.sqrt_nonneg (levels B j))
  refine le_trans (b:=∑ i ∈ B.toFinset, draw B i * √(levels B j - mark i j)) ?_ ?_
  · rw [he]
    linarith
  exact (sum_congr rfl fun i hi => by rw [levels_erase (Multiset.mem_toFinset.mp hi)]).le

lemma draw_totalRoot (h : B ≠ 0) (L : ℕ) :
    shrink B * totalRoot L B - L * (part B / 2) ≤
      ∑ i ∈ B.toFinset, draw B i * totalRoot L (B.erase i) := by
  have hh := sum_le_sum (s:=range L) (fun j _ => draw_sqrt h j)
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul,sum_comm] at hh
  simp only [totalRoot,spanSum,Finset.mul_sum] at hh ⊢
  exact hh

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
