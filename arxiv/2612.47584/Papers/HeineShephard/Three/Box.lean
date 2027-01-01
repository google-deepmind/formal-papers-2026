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

public import Papers.HeineShephard.PlanarRealization.Rank

/-!
# Consequences of the Gram bounds alone

A zero diagonal entry forces the corresponding row to attain one of the
two bounds in every column. The triangle inequality below is homogeneous
in the row scales, so no division by a vanishing scale is needed.
-/

@[expose] public section

namespace Papers.HeineShephard.Planar

open Finset

variable {n k : ℕ} {B : Mat n} {m : Vec n} {h : Vec k} {v : Fin k → Vec n}

/-- The Gram equations, normalization and coordinate bounds from (3.1)–(3.2).
Neither an ordering nor a scalar mean equation is required here. -/
def BoundedGram (B : Mat n) (m : Vec n) (h : Vec k) (v : Fin k → Vec n) : Prop :=
  (∀ i, 0 ≤ m i) ∧ (∀ t, 0 ≤ h t) ∧ (∑ t, h t ^ 2) = 1 ∧
  (∀ t i, -h t * m i ≤ v t i ∧ v t i ≤ h t * m i) ∧
  (∀ i j, 4 * B i j = m i * m j - ∑ t, v t i * v t j)

theorem BoundedGram.extreme (hb : BoundedGram B m h v) {i : Fin n} (hi : B i i = 0)
    (t : Fin k) : v t i = h t * m i ∨ v t i = -(h t * m i) := by
  obtain ⟨_, _, hs, hbox, hg⟩ := hb
  have hn (l) : 0 ≤ (h l * m i) ^ 2 - (v l i) ^ 2 := by
    obtain ⟨hl, hu⟩ := hbox l i
    rw [neg_mul] at hl
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (neg_le_iff_add_nonneg'.mp hl)]
  have he : ∑ l, ((h l * m i) ^ 2 - (v l i) ^ 2) = 0 := by
    rw [sum_sub_distrib]
    simp only [mul_pow, ← sum_mul, hs, one_mul, sq (v _ _)]
    have hz := hg i i
    rw [hi, mul_zero] at hz
    linarith
  have hh := (sum_eq_zero_iff_of_nonneg fun l _ => hn l).mp he t (mem_univ _)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hh).symm

/-- At a zero diagonal entry k the normalized quantities
2 Bᵢⱼ / (mᵢ mⱼ) satisfy the triangle inequality through k. -/
theorem BoundedGram.triangle (hb : BoundedGram B m h v) (i j l : Fin n) (hl : B l l = 0) :
    B i j * m l ≤ B i l * m j + B l j * m i := by
  have hext := hb.extreme hl
  obtain ⟨hm, _, hs, hbox, hg⟩ := hb
  have hn (t) :
      0 ≤ h t ^ 2 * (m i * m j * m l) + v t i * v t j * m l -
        v t i * v t l * m j - v t l * v t j * m i := by
    have hu := hbox t i
    have hv := hbox t j
    rcases hext t with h | h
    · rw [h]
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.2)
        (sub_nonneg.mpr hv.2)) (hm l)]
    · rw [h]
      have h₁ := hu.1
      have h₂ := hv.1
      rw [neg_mul] at h₁ h₂
      nlinarith only [mul_nonneg (mul_nonneg (neg_le_iff_add_nonneg'.mp h₁)
        (neg_le_iff_add_nonneg'.mp h₂)) (hm l)]
  have hsum := sum_nonneg (s := univ) fun t _ => hn t
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hs] at hsum
  linarith only [hsum, congrArg (· * m l) (hg i j), congrArg (· * m j) (hg i l),
    congrArg (· * m i) (hg l j)]

end Papers.HeineShephard.Planar
