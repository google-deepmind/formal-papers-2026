/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Regrouping double sums by total degree

For a box `range J × range N` and weight `w(j, k) = a j + k`, we split
`Σ_{j,k} c_{jk} t^{w(j,k)}` into the part of total degree `≤ L`, regrouped as
`Σ_{m ≤ L} (Σ_{w(j,k) = m} c_{jk}) t^m`, and a tail bounded by `(Σ |c_{jk}|) t^{L+1}` for
`0 ≤ t ≤ 1`. This is the bookkeeping behind the formal solutions of (1.14).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Finset

/-- The coefficient of `t^m`: `Σ_{a j + k = m} c_{jk}` over the box `range J × range N`. -/
def boxFib (a J N : ℕ) (c : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range J, if a * j ≤ m ∧ m - a * j < N then c j (m - a * j) else 0

theorem boxFib_def (a J N : ℕ) (c : ℕ → ℕ → ℝ) (m : ℕ) : boxFib a J N c m =
    ∑ j ∈ range J, if a * j ≤ m ∧ m - a * j < N then c j (m - a * j) else 0 := (rfl)

theorem boxFib_eq_filter (a J N : ℕ) (c : ℕ → ℕ → ℝ) (m : ℕ) :
    boxFib a J N c m = ∑ x ∈ (range J ×ˢ range N) with a * x.1 + x.2 = m, c x.1 x.2 := by
  rw [boxFib_def, sum_filter, sum_product]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter]
  by_cases h : a * j ≤ m ∧ m - a * j < N
  · rw [ite_eq_left h]
    have : (range N).filter (fun k ↦ a * (j, k).fst + (j, k).snd = m) = {m - a * j} := by
      ext k
      simp only [mem_filter, mem_range, mem_singleton]
      omega
    rw [this, sum_singleton]
  · rw [ite_eq_right h]
    refine (sum_eq_zero fun k hk ↦ ?_).symm
    simp only [mem_filter, mem_range] at hk
    omega

/-- **Regrouping.** -/
theorem box_regroup (a J N L : ℕ) (c : ℕ → ℕ → ℝ) (t : ℝ) :
    ∑ j ∈ range J, ∑ k ∈ range N, c j k * t ^ (a * j + k) =
      ∑ m ∈ range (L + 1), boxFib a J N c m * t ^ m +
        ∑ x ∈ (range J ×ˢ range N) with L < a * x.1 + x.2,
          c x.1 x.2 * t ^ (a * x.1 + x.2) := by
  rw [← sum_product' (range J) (range N) (fun j k ↦ c j k * t ^ (a * j + k)),
    ← sum_filter_add_sum_filter_not (range J ×ˢ range N) (fun x ↦ a * x.fst + x.snd ≤ L)]
  congr 1
  · rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ a * x.fst + x.snd) (t := range (L + 1))
      (fun x hx ↦ by simp only [mem_filter] at hx; simp only [mem_range]; omega)]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_range] at hm
    rw [boxFib_eq_filter, sum_mul, filter_filter]
    refine sum_congr ?_ fun x hx ↦ ?_
    · ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, h3⟩
    · obtain ⟨-, hxm⟩ := mem_filter.mp hx
      rw [hxm]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter, not_le]

/-- The tail is bounded by `(Σ |c|) t^{L+1}`. -/
theorem abs_box_tail_le (a J N L : ℕ) (c : ℕ → ℕ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |∑ x ∈ (range J ×ˢ range N) with L < a * x.1 + x.2, c x.1 x.2 * t ^ (a * x.1 + x.2)| ≤
      (∑ j ∈ range J, ∑ k ∈ range N, |c j k|) * t ^ (L + 1) := by
  rw [← sum_product' (range J) (range N) (fun j k ↦ |c j k|), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun x hx ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦
      mul_nonneg (abs_nonneg _) (pow_nonneg h0 _))
  simp only [mem_filter] at hx
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (by omega)) (abs_nonneg _)

end Papers.arxiv_2609_07802
