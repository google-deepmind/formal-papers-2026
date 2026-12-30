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

public import Papers.quantum_learning_and_measurement.StopBridgeSampling

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma draw_mark_mul (B : Multiset ℕ) (h : j ≤ k) (f : ℝ → ℝ) :
    ∑ i ∈ B.toFinset, draw B i * (f (mark i j) * mark i k) =
      f 1 * (levels B k / B.card) := by
  rw [← draw_mark,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases he : k < i
  · simp [mark,he,h.trans_lt he,mul_comm]
  simp [mark,he]

lemma draw_after (B : Multiset ℕ) (h : j ≤ k) (f : ℝ → ℝ) :
    ∑ i ∈ B.toFinset, draw B i * (f (mark i j) * levels (B.erase i) k) =
      levels B k * ((∑ i ∈ B.toFinset, draw B i * f (mark i j)) - f 1 / B.card) := by
  have he (i) (hi : i ∈ B.toFinset) :
      draw B i * (f (mark i j) * levels (B.erase i) k) =
        draw B i * f (mark i j) * levels B k - draw B i * (f (mark i j) * mark i k) := by
    rw [levels_erase (Multiset.mem_toFinset.mp hi),mul_sub,mul_sub,mul_assoc]
  rw [sum_congr rfl he,sum_sub_distrib,← sum_mul,draw_mark_mul B h]
  ring

lemma draw_cross (B : Multiset ℕ) (h : j ≤ k) :
    levels B j * (∑ i ∈ B.toFinset,
      draw B i * (√(levels (B.erase i) j) * levels (B.erase i) k)) =
    levels B k * (∑ i ∈ B.toFinset,
      draw B i * (√(levels (B.erase i) j) * levels (B.erase i) j)) := by
  let f (t : ℝ) := √(levels B j - t)
  have he (l : ℕ) (i) (hi : i ∈ B.toFinset) :
      draw B i * (√(levels (B.erase i) j) * levels (B.erase i) l) =
        draw B i * (f (mark i j) * levels (B.erase i) l) := by
    unfold f
    rw [levels_erase (Multiset.mem_toFinset.mp hi) j]
  rw [sum_congr rfl (he k),sum_congr rfl (he j),draw_after B h,draw_after B le_rfl,mul_left_comm]

lemma three_halves {x μ : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ μ) :
    (3*x - μ) * √μ ≤ 2 * (√x * x) := by
  have hh := mul_nonneg (sq_nonneg (√x - √μ))
    (show 0 ≤ 2*√x + √μ by positivity)
  have he := Real.sq_sqrt hx
  have hf := Real.sq_sqrt hm
  linarith [congrArg (· * √x) he,congrArg (· * √μ) hf,congrArg (· * √μ) he]

lemma Weights.three_halves {D : Finset ℕ} (h : Weights D q) {x : ℕ → ℝ} {μ : ℝ}
    (hx : ∀ i ∈ D, 0 ≤ x i) (hm : ∑ i ∈ D, q i * x i = μ) :
    √μ * μ ≤ ∑ i ∈ D, q i * (√(x i) * x i) := by
  have hn : 0 ≤ μ := hm ▸ sum_nonneg fun i hi => mul_nonneg (h.nonneg i hi) (hx i hi)
  have hh := sum_le_sum (s:=D) (fun i hi =>
    mul_le_mul_of_nonneg_left (Prices.three_halves (hx i hi) hn) (h.nonneg i hi))
  have he : ∑ i ∈ D, q i * ((3*x i - μ) * √μ) =
      (3 * (∑ i ∈ D, q i * x i) - μ) * √μ := by
    simp only [← mul_assoc _ _ (Real.sqrt μ),← sum_mul,mul_sub,sum_sub_distrib,h.average,
      mul_left_comm (q _) (3:ℝ),← Finset.mul_sum]
  have hf : ∑ i ∈ D, q i * (2 * (√(x i) * x i)) =
      2 * ∑ i ∈ D, q i * (√(x i) * x i) := by
    simp only [mul_left_comm (q _) (2:ℝ),Finset.mul_sum]
  rw [he,hf,hm] at hh
  linarith

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
