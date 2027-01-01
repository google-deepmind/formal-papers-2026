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

public import Papers.HeineShephard.Five.MatrixBound

/-!
# The expectation identity preceding (5.7)

The weights are an arbitrary finite probability distribution on pairs
of vertices from common pieces. We recover both means from the expected
matrix and the variance sum from its diagonal.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open Finset

theorem matrix_variance {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    {s : ℕ} (hs : 0 < s) {G : Set (ι → ℝ)} {a : κ → ℝ} {v w : κ → ι → ℝ} {c : ι → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hm : ∑ k, a k = 1) (hc : ∑ i, c i = 1)
    (hp : ∀ k, ∃ S ∈ pieces G s, v k ∈ S ∧ w k ∈ S)
    (he : ∑ k, a k • outer (v k) (w k) = outer c c) :
    (∀ i, ∑ k, a k * v k i = c i) ∧ (∀ i, ∑ k, a k * w k i = c i) ∧
      (∑ k, a k * ∑ i, ((v k i - c i) ^ 2 + (w k i - c i) ^ 2)) =
        ∑ k, a k * ∑ i, (v k i - w k i) ^ 2 ∧
      (∑ k, a k * ∑ i, (v k i - w k i) ^ 2) ≤ 1 / ((Fintype.card ι : ℝ) * s ^ 2) := by
  choose S hS hv hw using hp
  have h (i j) : ∑ k, a k * (v k i * w k j) = c i * c j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer] using
      congrFun (congrFun he i) j
  have hv' (i) : ∑ k, a k * v k i = c i := by
    have hu := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => h i j)
    rw [sum_comm, ← mul_sum, hc, mul_one] at hu
    refine Eq.trans ?_ hu
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← mul_sum, (piece_data (hS k) (hw k)).2.1, mul_one]
  have hw' (i) : ∑ k, a k * w k i = c i := by
    have hu := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => h j i)
    rw [sum_comm, ← sum_mul, hc, one_mul] at hu
    refine Eq.trans ?_ hu
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← sum_mul, (piece_data (hS k) (hv k)).2.1, one_mul]
  refine ⟨hv', hw', ?_, ?_⟩
  · have hzero (i) : ∑ k, a k * ((v k i - c i) * (w k i - c i)) = 0 := by
      simp only [sub_mul, mul_sub, sum_sub_distrib]
      simp_rw [← mul_assoc, ← sum_mul]
      have h₀ := h i i
      simp only [← mul_assoc] at h₀
      rw [h₀, hv', hm]
      simp_rw [mul_right_comm (a _) (c i), ← sum_mul, hw']
      ring
    simp only [mul_sum]
    rw [sum_comm, sum_comm (f := fun k i => a k * (v k i - w k i) ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans ?_ (show 2 * ∑ k, a k * ((v k i - c i) * (w k i - c i)) = 0 from
      by rw [hzero, mul_zero])
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have hb (k) : (∑ i, (v k i - w k i) ^ 2) ≤ 1 / ((Fintype.card ι : ℝ) * s ^ 2) := by
      have hl (i) := pow_le_pow_left₀ (abs_nonneg _) (piece_width (hS k) (hv k) (hw k) i) 2
      simp only [sq_abs] at hl
      refine (sum_le_sum (s := univ) fun i _ => hl i).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
      field_simp
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (ha k)).trans_eq ?_
    rw [← sum_mul, hm, one_mul]

end Papers.HeineShephard.Comparison

end
