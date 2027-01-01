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

public import Papers.quantum_learning_and_measurement.LearnBridgeBoxSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing first-separation payments with no duplication of children
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

/-- `residual` is given by `∑ r ∈ repeated n m, p r`. -/
def residual (p : Cells n m → ℝ) := ∑ r ∈ repeated n m, p r

/-- `unresolved` is given by `if r ∈ repeated n m then p r else 0`. -/
def unresolved (p : Cells n m → ℝ) (r : Cells n m) :=
  if r ∈ repeated n m then p r else 0

variable {p : Cells n m → ℝ} {q : Cells n (2 * m) → ℝ} {C : ℝ}

theorem unresolved_nonneg (hp : ∀ r, 0 ≤ p r) (r : Cells n m) :
    0 ≤ unresolved p r := by unfold unresolved; split <;> simp [hp]

theorem sum_unresolved (p : Cells n m → ℝ) :
    ∑ r, unresolved p r = residual p := by
  simp only [unresolved, ← sum_filter]
  have he : univ.filter (fun r => r ∈ repeated n m) = repeated n m := by ext; simp
  rw [he, residual]

theorem unresolved_local (hC : 0 ≤ C)
    (h : ∀ r, Function.Injective r → p r ≤ C) (r : Cells n m) :
    p r ≤ C + unresolved p r := by
  unfold unresolved
  split
  · exact le_add_of_nonneg_left hC
  · rename_i hr
    rw [mem_repeated, not_not] at hr
    simpa using h _ hr

theorem refine_residual (hq : ∀ r, 0 ≤ q r) (hC : 0 ≤ C)
    (h : ∀ s, Function.Injective s → q s ≤ C)
    (hs : ∀ r, p r ≤ ∑ y, q (child r y)) :
    residual p ≤ (#(repeated n m) : ℝ) * 2^n * C + residual q := by
  let S := repeated n m ×ˢ (univ : Finset (Cells n 2))
  let f := fun z : Cells n m × Cells n 2 => child z.1 z.2
  have h₁ : residual p ≤ ∑ z ∈ S, q (f z) := by
    unfold S f
    rw [sum_product]
    exact sum_le_sum (fun r _ => hs r)
  have h₂ : ∑ z ∈ S, unresolved q (f z) ≤ residual q := by
    rw [← sum_image (child_injective n m).injOn, ← sum_unresolved]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => unresolved_nonneg hq i)
  refine h₁.trans ((sum_le_sum (fun z _ => unresolved_local hC h (f z))).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add (le_of_eq ?_) h₂
  simp [S, Cells]

theorem residual_bound (hp : ∀ r, p r ≤ C) (hC : 0 ≤ C) :
    residual p ≤ (n.choose 2 : ℝ) * m^(n-1) * C := by
  refine (sum_le_sum (s := repeated n m) (fun i _ => hp i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast repeated_count n m) hC


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
