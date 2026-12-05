/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierPavingReduction
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Probability assembly for a two-sided random coordinate restriction. The first
selector determines the individual column leverages. Given those bounds, the second
selector is an independent draw from the same product law. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierPavingReductionEvents

open Finset Matrix FourierPavingReduction RandomColorOpenPath
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem total (P : Law I Bool) : (∑ x : I → Bool, mass P x) = 1 :=
  (sum_congr (by ext; simp) (fun _ _ => rfl)).trans (mass_one P)

/-- The weak-tail mean is exactly the sum of the masses on the filtered event. -/
theorem mean_tail (P : Law I Bool) (f : (I → Bool) → ℝ) (u : ℝ) :
    mean P (fun x => tail u (f x)) =
      ∑ x ∈ univ.filter (fun x => u ≤ f x), mass P x := by
  rw [mean,sum_filter]
  exact sum_congr rfl (fun x _ => by by_cases h : u ≤ f x <;> simp [tail,h])

private theorem tail_nonneg (u x : ℝ) : 0 ≤ tail u x := by
  unfold tail
  split <;> norm_num

private theorem tail_le_one (u x : ℝ) : tail u x ≤ 1 := by
  unfold tail
  split <;> norm_num

/-- Split on the first selector, then union-bound the columns that violate their
individual leverage caps. The input slice is allowed to depend on the first selector. -/
theorem independent_tail (P : Law I Bool) (A : Matrix I I ℂ)
    (leverage : (I → Bool) → I → ℝ) {u κ η : ℝ} (hη : 0 ≤ η) (columnBound : I → ℝ)
    (single : ∀ j, mean P (fun x => tail κ (leverage x j)) ≤ columnBound j)
    (conditional : ∀ x, (∀ j, leverage x j < κ) →
      mean P (fun y => tail u ‖restrict A x y‖) ≤ η) :
    mean P (fun x => mean P (fun y => tail u ‖restrict A x y‖)) ≤ η + ∑ j, columnBound j := by
  have one (x : I → Bool) :
      mean P (fun y => tail u ‖restrict A x y‖) ≤ η + ∑ j, tail κ (leverage x j) := by
    by_cases good : ∀ j, leverage x j < κ
    · exact (conditional x good).trans
          (le_add_of_nonneg_right (sum_nonneg fun j _ => tail_nonneg _ _))
    · push_neg at good
      obtain ⟨j,hj⟩ := good
      have large : 1 ≤ ∑ k, tail κ (leverage x k) := by
        calc
          (1:ℝ) = tail κ (leverage x j) := by simp [tail,hj]
          _ ≤ _ := single_le_sum (fun k _ => tail_nonneg _ _) (mem_univ j)
      calc
        _ ≤ ∑ y : I → Bool, mass P y := sum_le_sum fun y _ =>
          mul_le_of_le_one_right (mass_nonneg P y) (tail_le_one _ _)
        _ = 1 := total P
        _ ≤ _ := by linarith
  calc
    _ ≤ mean P (fun x => η + ∑ j, tail κ (leverage x j)) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (one x) (mass_nonneg P x)
    _ = η + ∑ j, mean P (fun x => tail κ (leverage x j)) := by
      simp only [mean,mul_add,mul_sum,sum_add_distrib,←sum_mul,total,one_mul]
      rw [sum_comm]
    _ ≤ _ := add_le_add_left (sum_le_sum fun j _ => single j) _

/-- Feed the independent-selector events into the zero-diagonal principal restriction. -/
theorem principal_tail (P : Law I Bool) (A : Matrix I I ℂ) (hdiag : ∀ i, A i i = 0)
    (leverage : (I → Bool) → I → ℝ) {u κ η : ℝ} (hu : 0 < u) (hη : 0 ≤ η)
    (columnBound : I → ℝ)
    (single : ∀ j, mean P (fun x => tail κ (leverage x j)) ≤ columnBound j)
    (conditional : ∀ x, (∀ j, leverage x j < κ) →
      mean P (fun y => tail (u/8) ‖restrict A x y‖) ≤ η) :
    mean P (fun x => tail u ‖restrict A x x‖) ≤
      (8 * ‖A‖) * (η + ∑ j, columnBound j) / u := by
  apply (le_div_iff₀ hu).mpr
  rw [mul_comm]
  exact (principal_tail_le_independent P A hdiag hu).trans (mul_le_mul_of_nonneg_left
    (independent_tail P A leverage hη columnBound single conditional) (by positivity))

end FourierPavingReductionEvents

end

end Papers.fourier_ten_percent
