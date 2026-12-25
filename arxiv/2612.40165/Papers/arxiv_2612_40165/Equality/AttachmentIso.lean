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

public import Papers.arxiv_2612_40165.Equality.AttachmentFaces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The gluing poset, with its greatest element

Adding the single greatest element for the entire new polytope gives
exactly the face order used by the inductive stacking definition.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry.PrismAttachment

open ConvexPolytope

variable {n : ℕ} {P Q R : ConvexPolytope n} (A : PrismAttachment P Q R)

/-- Realize a face of the abstract stacking in the actual convex union. -/
def realize (x : StackingPoset P A.base) : FaceType R :=
  WithTop.recTopCoe ⟨R.toSet, toSet_isFace R⟩
    (fun c => ⟨A.carrier c, (A.carrier_proper c).1⟩) x

theorem realize_le (x y : StackingPoset P A.base) :
    A.realize x ≤ A.realize y ↔ x ≤ y := by
  induction y using WithTop.recTopCoe with
  | top => exact iff_of_true (A.realize x).property.1.isExtreme.subset le_top
  | coe d =>
    induction x using WithTop.recTopCoe with
    | top => exact iff_of_false (A.carrier_proper d).2.2 (WithTop.not_top_le_coe d)
    | coe c => exact (A.carrier_le c d).trans WithTop.coe_le_coe.symm

theorem realize_bijective : Function.Bijective A.realize := by
  constructor
  · intro x y he
    exact le_antisymm ((A.realize_le _ _).mp he.le) ((A.realize_le _ _).mp he.ge)
  · intro F
    by_cases he : F.val = R.toSet
    · exact ⟨⊤, Subtype.ext he.symm⟩
    obtain ⟨c, hc⟩ := A.carrier_exists F.property
      (F.property.1.isExtreme.subset.ssubset_of_ne he)
    exact ⟨c, Subtype.ext hc⟩

/-- The order isomorphism identifying the stacking with the face poset of the union. -/
def stackingIso : StackingPoset P A.base ≃o FaceType R where
  __ := Equiv.ofBijective A.realize A.realize_bijective
  map_rel_iff' := A.realize_le _ _

/-- A geometric gluing is a facet stacking in the face-poset definition. -/
def stacking : FacetStacking P R := ⟨A.base, A.stackingIso.symm⟩

end PolytopeGeometry.PrismAttachment

end
end Papers.arxiv_2612_40165
