/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Four.Progression

/-!
# The two area estimates for the geometric progression

For the unmerged cut, sum the geometric tails on either side of the
diagonal. For the merged cut, just the diagonal gives cubic growth.
We also check that the cuts fit into the prescribed rectangles.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Finset PlanarInteraction PlanarExtrusion PlanarEdges OAI.Paper092

theorem single_nonneg (n : ℕ) : 0 ≤ singleSum n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (dyadic_pos _).le

theorem single_bound (n : ℕ) : singleSum n ≤ 3 * n := by
  rw [singleSum, sum_diagonals n dyadic, show dyadic 0 = 1 by simp [dyadic]]
  have he (i : ℕ) : dyadic (i + 1) + dyadic (-(i + 1)) = (1/2 : ℝ)^i := by
    rw [dyadic_neg, ← Nat.cast_add_one, dyadic_nat, pow_succ]
    ring
  simp only [he]
  have h := sum_le_sum (s := range n) fun i _ =>
    mul_le_mul_of_nonneg_right (sub_le_self (n : ℝ) (show (0 : ℝ) ≤ i + 1 by positivity))
      (show 0 ≤ (1/2 : ℝ)^i by positivity)
  rw [← mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)] at h
  refine le_trans (add_le_add le_rfl h) ?_
  have h' : (1 / 2 - 1 : ℝ) = -(1 / 2) := by norm_num
  rw [h', div_neg, div_div_eq_mul_div, div_one]
  linarith [show 0 ≤ (n : ℝ) * (1/2 : ℝ)^n by positivity]

theorem merged_lower (n : ℕ) :
    (2 * (n : ℝ) ^ 3 + n) / 3 ≤ mergedSum n := by
  classical
  rw [← sum_weight_sq, mergedSum]
  refine sum_le_sum fun i _ => ?_
  have h := single_le_sum (f := fun j : Offsets n =>
    weight i * weight j * dyadic (offset j - offset i))
    (fun j _ => (mul_pos (mul_pos (weight_pos i) (weight_pos j)) (dyadic_pos _)).le)
    (mem_univ i)
  simpa only [sub_self, show dyadic 0 = 1 by simp [dyadic], mul_one, sq] using h

theorem merged_upper (n : ℕ) : mergedSum n ≤ (n : ℝ) ^ 4 := by
  have he (k : ℤ) : dyadic k ≤ 1 := by
    rcases le_total k 0 with h | h
    · exact (min_le_left _ _).trans (by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
    · exact (min_le_right _ _).trans (by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr h))
  have hs : ∑ i : Offsets n, weight i = (n : ℝ) * n := by
    simpa using (sum_offsets n (fun _ => 1)).symm
  calc
    mergedSum n ≤ ∑ i : Offsets n, ∑ j : Offsets n, weight i * weight j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_of_le_one_right (mul_pos (weight_pos i) (weight_pos j)).le (he _)
    _ = _ := by simp only [← mul_sum, ← sum_mul, hs]; ring

variable {n : ℕ} {a c : ℝ}

/-- The two geometric sums of absolute increments in (4.7). -/
theorem progression_strict (ha : 0 < a) (h : 2 * a * 2 ^ n ≤ 1) :
    (∑ i, |(progression n a i).1|) < a ∧ (∑ i, |(progression n a i).2|) < 1 := by
  constructor
  · have he (i : Fin n) : |(progression n a i).1| = (a / 2) * (1 / 2 : ℝ) ^ i.val := by
      change |a * 2 ^ (-(i.val + 1 : ℤ))| = _
      rw [abs_of_pos (by positivity), zpow_neg, ← Nat.cast_add_one, zpow_natCast,
        pow_succ, one_div, inv_pow, mul_inv]
      ring
    simp only [he, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ)^i),
      geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    rw [show (a / 2) * (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1)) =
      a - a * (1 / 2 : ℝ) ^ n by ring]
    linarith [show 0 < a * (1 / 2 : ℝ) ^ n by positivity]
  · have he (i : Fin n) : |(progression n a i).2| = 2 * a * (2 : ℝ) ^ i.val := by
      change |a * 2 ^ (i.val + 1 : ℤ)| = _
      rw [abs_of_pos (by positivity), ← Nat.cast_add_one, zpow_natCast, pow_succ]
      ring
    simp only [he, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ)^i),
      geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    linarith

theorem amplitude_le_one (ha : 0 < a) (h : 2 * a * 2 ^ n ≤ 1) : a ≤ 1 := by
  have hp := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
  nlinarith

theorem progression_fits (ha : 0 < a) (h : 2 * a * 2 ^ n ≤ 1) :
    (∑ i, |(progression n a i).1|) ≤ 1 ∧ (∑ i, |(progression n a i).2|) ≤ 1 := by
  obtain ⟨hx, hy⟩ := progression_strict ha h
  exact ⟨hx.le.trans (amplitude_le_one ha h), hy.le⟩

private theorem jump_total {n : ℕ} (a : ℝ) (ha : 0 < a) :
    (∑ i : Offsets n, weight i * (2 : ℝ)^offset i) * a ^ 2 =
      (∑ i, |(progression n a i).1|) * (∑ i, |(progression n a i).2|) := by
  rw [← sum_offsets n (fun k => (2 : ℝ) ^ k), sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [progression]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
    show (j.val - i.val : ℤ) = -(i.val + 1) + (j.val + 1) by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-(i.val + 1)) (j.val + 1)]
  ring

theorem merged_component_bound (ha : 0 < a) (hc : 0 < c) (hle : c ≤ a ^ 2) (n : ℕ) :
    let p := (∑ i, |(progression n a i).1|) * (∑ i, |(progression n a i).2|)
    (∑ i, |(merged n c i).1|) ≤ p ∧ (∑ i, |(merged n c i).2|) ≤ p := by
  have hs : (∑ i : Offsets n, weight i * (2 : ℝ)^(-offset i)) =
      ∑ i : Offsets n, weight i * (2 : ℝ)^offset i := by
    rw [← sum_offsets n (fun k => (2 : ℝ) ^ (-k)),
      ← sum_offsets n (fun k => (2 : ℝ)^k), sum_comm]
    simp only [neg_sub]
  have hp (i : Offsets n) (k : ℤ) : |c * weight i * 2 ^ k| = weight i * 2 ^ k * c := by
    rw [abs_of_pos (mul_pos (mul_pos hc (weight_pos i)) (by positivity))]
    ring
  simp only [merged, abs_neg, hp, ← sum_mul, hs, ← jump_total a ha, and_self]
  exact mul_le_mul_of_nonneg_left hle
    (sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (by positivity))

theorem component_product_lt (ha : 0 < a) (h : 2 * a * 2 ^ n ≤ 1) :
    (∑ i, |(progression n a i).1|) * (∑ i, |(progression n a i).2|) < a := by
  obtain ⟨hx, hy⟩ := progression_strict ha h
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hy.le) hx

theorem merged_fits (ha : 0 < a) (hc : 0 < c) (hle : c ≤ a ^ 2)
    (h : 2 * a * 2 ^ n ≤ 1) :
    (∑ i, |(merged n c i).1|) ≤ 1 ∧ (∑ i, |(merged n c i).2|) ≤ 1 := by
  obtain ⟨hx, hy⟩ := merged_component_bound ha hc hle n
  have hp := (component_product_lt ha h).le.trans (amplitude_le_one ha h)
  exact ⟨hx.trans hp, hy.trans hp⟩

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
