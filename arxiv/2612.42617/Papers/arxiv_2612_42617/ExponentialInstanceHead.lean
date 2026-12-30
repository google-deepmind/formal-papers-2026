/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.PolynomialInstanceHead
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Finite sums of exponentially weighted reciprocal ranks -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- A one-based exponential head with the reciprocal-rank instance weight. -/
noncomputable def exponentialInstanceHead (s : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.exp (s * ((j+1 : ℕ) : ℝ)) / ((j+1 : ℕ) : ℝ)

theorem exponentialInstanceHead_mono (s : ℝ) : Monotone (exponentialInstanceHead s) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; positivity)

private theorem geometric_weight_summable {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => ((k:ℝ)+1) * Real.exp ((k:ℝ)*(-s))) := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_pow_mul_geometric_of_norm_lt_one 0 hr)
  simpa only [Real.exp_natCast_mul, add_mul, one_mul, pow_one, pow_zero, Pi.add_apply] using h

/-- Above the harmonic boundary the terminal term controls the entire finite head. -/
theorem exponentialInstanceHead_pos {s : ℝ} (hs : 0 < s) :
    ∃ u : ℝ, 0 < u ∧ ∀ m : ℕ, 0 < m →
      Real.exp (s*m) / m ≤ exponentialInstanceHead s m ∧
      exponentialInstanceHead s m ≤ u*(Real.exp (s*m)/m) := by
  let w := fun k : ℕ => ((k:ℝ)+1) * Real.exp ((k:ℝ)*(-s))
  have hw : Summable w := geometric_weight_summable hs
  have hw₀ : 0 ≤ ∑' k, w k := tsum_nonneg (by intro k; dsimp [w]; positivity)
  refine ⟨1 + ∑' k, w k, by linarith, ?_⟩
  intro m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn (k : ℕ) (hk : k < m) : m - 1 - k + 1 + k = m := by omega
  constructor
  · have ht := Finset.single_le_sum
      (f := fun j : ℕ => Real.exp (s*((j+1:ℕ):ℝ))/((j+1:ℕ):ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (show m-1 < m by omega))
    simpa only [show m-1+1=m by omega, exponentialInstanceHead] using ht
  · let a := Real.exp (s*m) / m
    have ha : 0 ≤ a := by dsimp [a]; positivity
    unfold exponentialInstanceHead
    rw [← Finset.sum_range_reflect (fun j : ℕ => Real.exp (s*((j+1:ℕ):ℝ))/((j+1:ℕ):ℝ)) m]
    calc
      _ ≤ ∑ k ∈ Finset.range m, a*w k := by
        apply Finset.sum_le_sum
        intro k hk
        let j := m-1-k+1
        have hj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by dsimp [j]; omega)
        have hjk : (j:ℝ) + k = m := by exact_mod_cast hn k (Finset.mem_range.mp hk)
        have he : Real.exp (s*j) = Real.exp (s*m) * Real.exp ((k:ℝ)*(-s)) := by
          rw [← Real.exp_add]
          congr 1
          rw [← hjk]
          ring
        change Real.exp (s*j)/j ≤ _
        rw [he]
        have hb : 1/(j:ℝ) ≤ ((k:ℝ)+1)/m := by
          apply (div_le_div_iff₀ (by linarith) hm').2
          nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sub_nonneg.mpr hj)]
        calc
          _ = (Real.exp (s*m) * Real.exp ((k:ℝ)*(-s))) * (1/j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = a*w k := by dsimp [a,w]; ring
      _ = a*(∑ k ∈ Finset.range m, w k) := (Finset.mul_sum ..).symm
      _ ≤ a*(1 + ∑' k, w k) := by
        apply mul_le_mul_of_nonneg_left _ ha
        linarith [hw.sum_le_tsum (Finset.range m) (by intro k _; dsimp [w]; positivity)]
      _ = _ := mul_comm ..

/-- At the harmonic boundary the finite head grows logarithmically. -/
theorem exponentialInstanceHead_zero :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ m : ℕ, 0 < m →
      l*(1+Real.log m) ≤ exponentialInstanceHead 0 m ∧
      exponentialInstanceHead 0 m ≤ u*(1+Real.log m) := by
  simpa [polynomialHeadRate, exponentialInstanceHead, Real.rpow_neg_one] using
    polynomial_head_sum_bounds 0

/-- Below the harmonic boundary the finite heads are bounded between positive constants. -/
theorem exponentialInstanceHead_neg {s : ℝ} (hs : s < 0) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ m : ℕ, 0 < m →
      l ≤ exponentialInstanceHead s m ∧ exponentialInstanceHead s m ≤ u := by
  let w := fun k : ℕ => (Real.exp s)^k
  have hw : Summable w := summable_geometric_of_lt_one (Real.exp_pos s).le
    (Real.exp_lt_one_iff.mpr hs)
  have hw₀ : 0 ≤ ∑' k, w k := tsum_nonneg (by intro k; dsimp [w]; positivity)
  refine ⟨Real.exp s,1+∑' k, w k,Real.exp_pos _,by linarith,?_⟩
  intro m hm
  constructor
  · simpa [exponentialInstanceHead] using exponentialInstanceHead_mono s (show 1 ≤ m by omega)
  · unfold exponentialInstanceHead
    calc
      _ ≤ ∑ k ∈ Finset.range m, w k := by
        apply Finset.sum_le_sum
        intro k _
        dsimp [w]
        rw [← Real.exp_natCast_mul]
        apply (div_le_self (Real.exp_pos _).le
          (show (1:ℝ) ≤ ((k+1:ℕ):ℝ) by simp)).trans
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      _ ≤ _ := by
        linarith [hw.sum_le_tsum (Finset.range m) (by intro k _; dsimp [w]; positivity)]

end Papers.arxiv_2612_42617
