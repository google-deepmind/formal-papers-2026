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

public import Papers.HeineShephard.Four.SupportLoss
public import PaperLib.Geometry.Convex.Zonoid.AffineZonoid

/-!
# Completing a cut in a rectangle

The four remaining axis edges do not contribute to any of the corner pairings.
Putting the opposite edge at the opposite corner gives a sum of centred segments.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open PlanarInteraction PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

/-- A polygon with the indicated cut edges and four axial remainders. -/
def Cut (A : ConvexBody Plane) (a : ι → Plane) : Prop :=
  ∃ d : Fin 4 → Plane, (∀ i, (d i).1 = 0 ∨ (d i).2 = 0) ∧ Represents A (Sum.elim a d)

private theorem pair_zero {p : Plane} (q : Plane) (hp : p.1 = 0 ∨ p.2 = 0) :
    pairKernel q p = 0 := by
  rcases hp with h | h <;> simp [pairKernel_eq_min, h]

private theorem pair_zero' {p : Plane} (q : Plane) (hp : p.1 = 0 ∨ p.2 = 0) :
    pairKernel p q = 0 := by
  rw [pairKernel_symmetric, pair_zero q hp]

theorem Cut.area (ha : Cut A a) : 2 * deficit A = cornerPairing a a := by
  obtain ⟨d, hd, he⟩ := ha
  rw [deficit_eq he]
  simp only [cornerPairing, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    pair_zero _ (hd _), pair_zero' _ (hd _), Finset.sum_const_zero, add_zero]

theorem Cut.loss (ha : Cut A a) (hb : Cut B b) (hc : Cut C c) :
    cornerLoss A B C = cornerPairing a (productEdges b c) := by
  obtain ⟨u, hu, hA⟩ := ha
  obtain ⟨v, hv, hB⟩ := hb
  obtain ⟨w, hw, hC⟩ := hc
  rw [cornerLoss_eq hA hB hC]
  simp only [cornerPairing, productEdges, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, pair_zero' _ (hu _),
    pair_zero _ (interactionEdge_axis_left (hv _)),
    pair_zero _ (interactionEdge_axis_right (hw _)), Finset.sum_const_zero, add_zero]

theorem exists_cut {w h : ℝ} (a : ι → Plane)
    (hx : (∑ i, |(a i).1|) ≤ w) (hy : (∑ i, |(a i).2|) ≤ h) :
    ∃ A, Cut A a ∧ width A = w ∧ height A = h := by
  let d : Fin 4 → Plane := ![(w - positiveX a, 0), (negativeX a - w, 0),
    (0, h - positiveY a), (0, negativeY a - h)]
  have hd : ∀ i, (d i).1 = 0 ∨ (d i).2 = 0 := by
    intro i
    fin_cases i <;> simp [d]
  have px : 0 ≤ w - positiveX a := sub_nonneg.mpr ((Finset.sum_le_sum
    fun i _ => max_le (le_abs_self (a i).1) (abs_nonneg _)).trans hx)
  have nx : negativeX a - w ≤ 0 := sub_nonpos.mpr ((Finset.sum_le_sum
    fun i _ => max_le (neg_le_abs (a i).1) (abs_nonneg _)).trans hx)
  have py : 0 ≤ h - positiveY a := sub_nonneg.mpr ((Finset.sum_le_sum
    fun i _ => max_le (le_abs_self (a i).2) (abs_nonneg _)).trans hy)
  have ny : negativeY a - h ≤ 0 := sub_nonpos.mpr ((Finset.sum_le_sum
    fun i _ => max_le (neg_le_abs (a i).2) (abs_nonneg _)).trans hy)
  suffices hh : positiveX (Sum.elim a d) = w ∧ negativeX (Sum.elim a d) = w ∧
      positiveY (Sum.elim a d) = h ∧ negativeY (Sum.elim a d) = h by
    obtain ⟨A, hA, hw, hh⟩ := exists_body_of_balanced_edges (Sum.elim a d)
      hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    exact ⟨A, ⟨d, hd, hA⟩, hw, hh⟩
  dsimp only [positiveX, negativeX, positiveY, negativeY, d] at *
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero,
    max_eq_left px, max_eq_right nx, max_eq_left py, max_eq_right ny,
    max_eq_right (neg_nonpos.mpr px), max_eq_left (neg_nonneg.mpr nx),
    max_eq_right (neg_nonpos.mpr py), max_eq_left (neg_nonneg.mpr ny), neg_zero,
    max_self, zero_add]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Add one opposite edge for each edge of a cut. -/
def opposite (a : ι → Plane) : ι ⊕ ι → Plane := Sum.elim a (fun i => -(a i))

theorem opposite_width (a : ι → Plane) : positiveX (opposite a) = ∑ i, |(a i).1| := by
  simp only [positiveX, opposite, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Prod.fst_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rcases le_total 0 (a i).1 with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

theorem opposite_height (a : ι → Plane) : positiveY (opposite a) = ∑ i, |(a i).2| := by
  simp only [positiveY, opposite, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Prod.snd_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rcases le_total 0 (a i).2 with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

private theorem segment_eq (v : Plane) :
    PlanarCorner.segmentBody v = ConvexBody.originSegment ((1/2 : ℝ) • v) := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_originSegment]
  change centeredSegment v = _
  ext x
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨1/2-t, 1/2+t, by linarith, by linarith, by ring, ?_⟩
    module
  · rintro ⟨s, t, hs, ht, he, rfl⟩
    refine ⟨(t-s)/2, ⟨by linarith, by linarith⟩, ?_⟩
    module

/-- The symmetric cut is a specific Minkowski sum, with no translation needed. -/
theorem exists_opposite_cut {w h : ℝ} (a : ι → Plane)
    (hx : (∑ i, |(a i).1|) ≤ w) (hy : (∑ i, |(a i).2|) ≤ h) :
    ∃ A, Cut A (opposite a) ∧ width A = w ∧ height A = h ∧ A.IsZonoid ∧ A.IsZonotope := by
  let x := w - ∑ i, |(a i).1|
  let y := h - ∑ i, |(a i).2|
  let d : Fin 4 → Plane := ![(x,0),(-x,0),(0,y),(0,-y)]
  let A := (∑ i, PlanarCorner.segmentBody (a i)) + PlanarCorner.segmentBody (x, 0) +
    PlanarCorner.segmentBody (0, y)
  have he : Represents A (Sum.elim (opposite a) d) := by
    intro P
    simp only [A, mixedArea_add_right, mixedArea_sum_right, mul_add, Finset.mul_sum,
      twice_mixedArea_segment_support, Finset.sum_add_distrib, opposite, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, d, Fin.sum_univ_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.sum_univ_zero, Prod.neg_mk, neg_zero]
    ring
  have hd : ∀ i, (d i).1 = 0 ∨ (d i).2 = 0 := by
    intro i
    fin_cases i <;> simp [d]
  have px : 0 ≤ x := sub_nonneg.mpr hx
  have py : 0 ≤ y := sub_nonneg.mpr hy
  have hax : (∑ i, max (d i).1 0) = x := by
    simp [d, Fin.sum_univ_succ, max_eq_left px, max_eq_right (neg_nonpos.mpr px)]
  have hay : (∑ i, max (d i).2 0) = y := by
    simp [d, Fin.sum_univ_succ, max_eq_left py, max_eq_right (neg_nonpos.mpr py)]
  refine ⟨A, ⟨d, hd, he⟩, ?_, ?_, ?_, ?_⟩
  · rw [← he.signed_variation.1, Fintype.sum_sum_type]
    change positiveX (opposite a) + (∑ i, max (d i).1 0) = w
    rw [opposite_width, hax]
    exact add_sub_cancel _ _
  · rw [← he.signed_variation.2.1, Fintype.sum_sum_type]
    change positiveY (opposite a) + (∑ i, max (d i).2 0) = h
    rw [opposite_height, hay]
    exact add_sub_cancel _ _
  · have hs (p : Plane) : (PlanarCorner.segmentBody p).IsZonoid := by
      simpa [ConvexBody.symmZonotope_def, segment_eq] using
        ConvexBody.isZonoid_symmZonotope (Finset.univ : Finset (Fin 1))
          (fun _ => (1/2 : ℝ) • p)
    apply ConvexBody.IsZonoid.add _ (hs _)
    apply ConvexBody.IsZonoid.add _ (hs _)
    simp only [segment_eq]
    simpa only [ConvexBody.symmZonotope_def] using
      ConvexBody.isZonoid_symmZonotope Finset.univ (fun i => (1/2 : ℝ) • a i)
  · have hs (p : Plane) : (PlanarCorner.segmentBody p).IsZonotope := by
      rw [segment_eq]
      exact ConvexBody.isZonotope_originSegment _
    exact ((ConvexBody.IsZonotope.finset_sum (fun i _ => hs (a i))).add (hs _)).add (hs _)

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
