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

public import Papers.quantum_learning_and_measurement.StopBridgeLevels

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `draw` is given by `(B.count i : ℝ) / B.card`. -/
def draw (B : Multiset ℕ) (i : ℕ) : ℝ := (B.count i : ℝ) / B.card

lemma card_positive (h : B ≠ 0) : 0 < (B.card:ℝ) :=
  Nat.cast_pos.mpr (Multiset.card_pos.mpr h)

lemma draw_law (h : B ≠ 0) : Weights B.toFinset (draw B) := by
  refine ⟨fun i _ => by unfold draw; positivity,?_⟩
  unfold draw
  rw [← sum_div,← Nat.cast_sum,Multiset.toFinset_sum_count_eq,div_self (card_positive h).ne']

lemma draw_positive (hi : i ∈ B) : 0 < draw B i :=
  div_pos (Nat.cast_pos.mpr (Multiset.count_pos.mpr hi))
    (card_positive (fun he => by simp [he] at hi))

lemma draw_tail (B : Multiset ℕ) (j : ℕ) :
    reach B.toFinset (draw B) j = levels B j / B.card := by
  have hh : ∀ a ∈ B.filter (j < ·), a ∈ B.toFinset :=
    fun _ ha => Multiset.mem_toFinset.mpr (Multiset.filter_subset _ _ ha)
  unfold levels tall
  rw [Multiset.countP_eq_card_filter,← Multiset.sum_count_eq_card hh,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [Multiset.count_filter]
  split <;> simp [*,draw]

lemma draw_reward (L : ℕ) (B : Multiset ℕ) :
    reward L B.toFinset (draw B) = totalRoot L B ^ 2 / B.card := by
  unfold reward totalRoot spanSum
  simp_rw [draw_tail,Real.sqrt_div (levels_nonneg _ _)]
  rw [← sum_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

lemma draw_mark (B : Multiset ℕ) (j : ℕ) :
    ∑ i ∈ B.toFinset, draw B i * mark i j = levels B j / B.card := by
  rw [← reach_mark,draw_tail]

lemma draw_affine (h : B ≠ 0) (j : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ B.toFinset, draw B i * f (mark i j) =
      f 0 + (f 1 - f 0) * (levels B j / B.card) := by
  rw [← draw_mark,Finset.mul_sum]
  conv_rhs => lhs; rw [← (draw_law h).average (f 0)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold mark
  split <;> ring

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
