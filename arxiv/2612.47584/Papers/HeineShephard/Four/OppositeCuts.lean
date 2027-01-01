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

public import Papers.HeineShephard.Four.ProgressionBounds

/-!
# Two opposite cuts

The positive and negative copies contribute equally, and no mixed pair
survives the sign tests. This accounts for a factor of two both in area
and in the mixed coefficient, even though the latter uses three lists.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Finset PlanarInteraction PlanarExtrusion PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

private theorem pair_both (p q : Plane) :
    pairKernel (-p) (-q) = pairKernel p q := by
  simp only [pairKernel_eq_min, Prod.fst_neg, Prod.snd_neg, neg_mul_neg, abs_neg]

private theorem pair_one {p q : Plane} (hp : 0 < p.2) (hq : 0 < q.2) :
    pairKernel p (-q) = 0 := by
  rw [pairKernel_eq_min, ite_eq_right]
  exact fun h => (mul_neg_of_pos_of_neg hp (neg_neg_of_pos hq)).not_gt h.2

private theorem pair_one' {p q : Plane} (hp : 0 < p.2) (hq : 0 < q.2) :
    pairKernel (-p) q = 0 := by
  rw [pairKernel_symmetric, pair_one hq hp]

theorem pair_opposite {p : ι → Plane} {q : κ → Plane}
    (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2) :
    cornerPairing (opposite p) (opposite q) = 2 * cornerPairing p q := by
  simp only [cornerPairing, opposite, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    pair_both, pair_one (hp _) (hq _), pair_one' (hp _) (hq _), sum_const_zero,
    add_zero, zero_add, two_mul]

private theorem product_both (p q : Plane) :
    interactionEdge (-p) (-q) = -interactionEdge p q := by
  unfold interactionEdge
  simp only [Prod.fst_neg, Prod.snd_neg, neg_mul_neg, abs_neg]
  split <;> simp

private theorem product_one {p q : Plane} (hp : 0 < p.1) (hq : 0 < q.1) :
    interactionEdge p (-q) = 0 := by
  rw [interactionEdge, ite_eq_right]
  exact (mul_neg_of_pos_of_neg hp (neg_neg_of_pos hq)).not_gt

private theorem product_one' {p q : Plane} (hp : 0 < p.1) (hq : 0 < q.1) :
    interactionEdge (-p) q = 0 := by
  rw [interactionEdge, ite_eq_right]
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hq).not_gt

theorem loss_opposite {p : ι → Plane} {q : κ → Plane} {r : μ → Plane}
    (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).1)
    (hr : ∀ i, 0 < (r i).1) (hs : ∀ i, 0 < (r i).2) :
    cornerPairing (opposite p) (productEdges (opposite q) (opposite r)) =
      2 * cornerPairing p (productEdges q r) := by
  have he (i j) : 0 < (interactionEdge (q i) (r j)).2 := by
    rw [interactionEdge, ite_eq_left (mul_pos (hq i) (hr j))]
    exact mul_pos (abs_pos_of_pos (hq i)) (hs j)
  have hz (x : Plane) : pairKernel x 0 = 0 := by simp [pairKernel_eq_min]
  simp only [cornerPairing, productEdges, opposite, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    product_both, product_one (hq _) (hr _), product_one' (hq _) (hr _),
    pair_both, pair_one (hp _) (he _ _), pair_one' (hp _) (he _ _), hz, sum_const_zero,
    add_zero, zero_add, two_mul]

/-- Number of cuts taken in each rectangle. -/
def copies (symmetric : Bool) : ℝ := if symmetric then 2 else 1

/-- The area and mixed-volume identities before the final common dilation. -/
structure CutData (n : ℕ) (R a c m : ℝ) (A B : ConvexBody Plane) : Prop where
  widthA : width A = 1
  heightA : height A = R
  widthB : width B = 1
  heightB : height B = 1
  areaA : 2 * deficit A = m * (c^2 * mergedSum n)
  areaB : 2 * deficit B = m * (a^2 * singleSum n)
  loss : cornerLoss A B B = m * (c * a^2 * mergedSum n)

/-- Realization by one cut in each of the three bounding rectangles. -/
theorem one_cut {R a c : ℝ} (hR : 1 < R) (ha : 0 < a) (hc : 0 < c) (hle : c ≤ a ^ 2)
    {n : ℕ} (h : 2 * a * 2 ^ n ≤ 1) :
    ∃ A B, Cut A (merged n c) ∧ Cut B (progression n a) ∧ CutData n R a c 1 A B := by
  obtain ⟨hx, hy⟩ := progression_fits ha h
  obtain ⟨hp, hq⟩ := merged_fits ha hc hle h
  obtain ⟨A, hA, hw, hh⟩ := exists_cut _ hp (hq.trans hR.le)
  obtain ⟨B, hB, hw', hh'⟩ := exists_cut _ hx hy
  exact ⟨A, B, hA, hB, hw, hh, hw', hh', by rw [hA.area, merged_area hc, one_mul],
    by rw [hB.area, single_area ha, one_mul], by rw [hA.loss hB hB, merged_loss hc ha, one_mul]⟩

/-- Realization by two cuts in each rectangle, giving three zonoids. -/
theorem two_cuts {R a c : ℝ} (hR : 1 < R) (ha : 0 < a) (hc : 0 < c) (hle : c ≤ a ^ 2)
    {n : ℕ} (h : 2 * a * 2 ^ n ≤ 1) :
    ∃ A B, Cut A (opposite (merged n c)) ∧ Cut B (opposite (progression n a)) ∧
      CutData n R a c 2 A B ∧ (A.IsZonoid ∧ A.IsZonotope) ∧ (B.IsZonoid ∧ B.IsZonotope) := by
  obtain ⟨hx, hy⟩ := progression_fits ha h
  obtain ⟨hp, hq⟩ := merged_fits ha hc hle h
  obtain ⟨A, hA, hw, hh, hza⟩ := exists_opposite_cut _ hp (hq.trans hR.le)
  obtain ⟨B, hB, hw', hh', hzb⟩ := exists_opposite_cut _ hx hy
  have h₁ (i : Offsets n) : 0 < (merged n c i).2 :=
    mul_pos (mul_pos hc (weight_pos i)) (by positivity)
  have h₂ (i : Fin n) : 0 < (progression n a i).1 := mul_pos ha (by positivity)
  have h₃ (i : Fin n) : 0 < (progression n a i).2 := mul_pos ha (by positivity)
  refine ⟨A, B, hA, hB, ⟨hw, hh, hw', hh', ?_, ?_, ?_⟩, hza, hzb⟩
  · rw [hA.area, pair_opposite h₁ h₁, merged_area hc]
  · rw [hB.area, pair_opposite h₃ h₃, single_area ha]
  · rw [hA.loss hB hB, loss_opposite h₁ h₂ h₂ h₃, merged_loss hc ha]

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
