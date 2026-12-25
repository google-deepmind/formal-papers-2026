/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.Attachment

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Incidence in the glued boundary

The prism interval controls incidence on the new side. Crossing from
the old side is possible exactly through the bottom layer. In particular
there are no extra comparisons across the gluing facet.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry.PrismAttachment

open ConvexPolytope

variable {n : ℕ} {P Q R : ConvexPolytope n} (A : PrismAttachment P Q R)

theorem in_prism (c : A.Cell) : A.carrier c ⊆ Q.toSet ↔ c.val.1 ≤ A.base.val := by
  constructor
  · intro hu
    by_contra hn
    rw [A.carrier_lower c (A.lower_of_outside c hn)] at hu
    apply hn
    change c.val.1.val ⊆ A.base.val.val
    rw [← A.overlap]
    exact Set.subset_inter c.val.1.property.1.isExtreme.subset hu
  · intro h
    rw [A.carrier_chart _ h]
    exact (A.chart _).property.1.isExtreme.subset

theorem in_old (c : A.Cell) : A.carrier c ⊆ P.toSet ↔ c.val.2 = .lower := by
  constructor
  · intro hu
    by_cases h : c.val.1 ≤ A.base.val
    · have hsub : A.carrier c ⊆ (A.chart (A.whole, .lower)).val := by
        rw [A.lower]
        change A.carrier c ⊆ A.base.val.val
        rw [← A.overlap]
        exact Set.subset_inter hu ((A.in_prism c).mpr h)
      rw [A.carrier_chart _ h] at hsub
      have hl := (A.chart.le_iff_le.mp hsub).2
      simpa only [StackingLayer.le_iff, reduceCtorEq, or_false] using hl
    · exact A.lower_of_outside c h
  · intro hl
    rw [A.carrier_lower _ hl]
    exact c.val.1.property.1.isExtreme.subset

theorem carrier_le (c d : A.Cell) : A.carrier c ⊆ A.carrier d ↔ c ≤ d := by
  by_cases hd : d.val.1 ≤ A.base.val
  · have he (hc : c.val.1 ≤ A.base.val) : A.carrier c ⊆ A.carrier d ↔ c ≤ d := by
      rw [A.carrier_chart _ hc, A.carrier_chart _ hd]
      exact A.chart.le_iff_le
    exact ⟨fun h => (he ((A.in_prism c).mp (h.trans ((A.in_prism d).mpr hd)))).mp h,
      fun h => (he (h.1.trans hd)).mpr h⟩
  have hdl := A.lower_of_outside d hd
  constructor
  · intro h
    have hcl := (A.in_old c).mp (h.trans ((A.in_old d).mpr hdl))
    rw [A.carrier_lower _ hcl, A.carrier_lower _ hdl] at h
    exact ⟨h, le_of_eq (hcl.trans hdl.symm)⟩
  · intro h
    have hcl : c.val.2 = .lower := by
      have ht := h.2
      rw [hdl] at ht
      simpa only [StackingLayer.le_iff, reduceCtorEq, or_false] using ht
    rw [A.carrier_lower _ hcl, A.carrier_lower _ hdl]
    exact h.1

theorem carrier_injective : Function.Injective A.carrier := by
  intro c d he
  exact le_antisymm ((A.carrier_le _ _).mp he.subset) ((A.carrier_le _ _).mp he.ge)

end PolytopeGeometry.PrismAttachment

end
end Papers.arxiv_2612_40165
