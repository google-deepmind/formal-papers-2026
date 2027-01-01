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

public import Papers.arxiv_2612_40165.Equality.AttachmentOrder

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The cells are exactly the proper faces

The bottom facet disappears. The upper copy remains entire and the
prisms on proper faces of the bottom are precisely the side cells.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry.PrismAttachment

open ConvexPolytope

variable {n : ℕ} {P Q R : ConvexPolytope n} (A : PrismAttachment P Q R)

theorem carrier_proper (c : A.Cell) : R.IsFace (A.carrier c) ∧ A.carrier c ⊂ R.toSet := by
  apply (A.boundary _).mpr
  by_cases hl : c.val.2 = .lower
  · have hc : faceDim c.val.1.val < P.dim ∧ c.val.1 ≠ A.base.val := by
      have ht := c.property
      unfold stackingCellValid at ht
      rw [hl] at ht
      exact ht
    rw [A.carrier_lower c hl]
    refine ⟨Or.inl ⟨c.val.1.property, ?_⟩, fun he => hc.2 (Subtype.ext he)⟩
    refine c.val.1.property.1.isExtreme.subset.ssubset_of_ne fun he => ?_
    exact hc.1.ne (congrArg faceDim he)
  have hc : c.val.1 ≤ A.base.val := by_contra fun hn => hl (A.lower_of_outside c hn)
  have hn : c.val.2 = .side → c.val.1 ≠ A.base.val := by
    intro hs
    have ht := c.property
    unfold stackingCellValid at ht
    rw [hs] at ht
    exact (show c.val.1 < A.base.val from ht).ne
  let G : A.Floor := ⟨c.val.1, hc⟩
  rw [A.carrier_chart c hc]
  refine ⟨Or.inr ⟨(A.chart _).property, ?_⟩, ?_⟩
  · apply (A.chart _).property.1.isExtreme.subset.ssubset_of_ne
    intro he
    have ht : (G, c.val.2) = (A.whole, StackingLayer.side) :=
      A.chart.injective (Subtype.ext (he.trans A.chart_top.symm))
    exact hn (congrArg Prod.snd ht) (congrArg (fun x => x.1.val) ht)
  · intro he
    have ht : (G, c.val.2) = (A.whole, StackingLayer.lower) :=
      A.chart.injective (Subtype.ext (he.trans (A.lower A.whole).symm))
    exact hl (congrArg Prod.snd ht)

theorem lower_exists (G : FaceType P) (hd : faceDim G.val < P.dim) (hn : G ≠ A.base.val) :
    ∃ c : A.Cell, A.carrier c = G.val := by
  let c : A.Cell := ⟨(G, .lower), show faceDim G.val < P.dim ∧ G ≠ A.base.val from ⟨hd, hn⟩⟩
  exact ⟨c, A.carrier_lower c rfl⟩

theorem chart_exists (G : A.Floor) (l : StackingLayer)
    (hp : (A.chart (G, l)).val ⊂ Q.toSet) (hn : (A.chart (G, l)).val ≠ A.base.val.val) :
    ∃ c : A.Cell, A.carrier c = (A.chart (G, l)).val := by
  cases l with
  | lower =>
    rw [A.lower] at hn ⊢
    have hd : faceDim G.val.val ≤ faceDim A.base.val.val :=
      Submodule.finrank_mono (vectorSpan_mono ℝ G.property)
    have hdim := A.base.property
    exact A.lower_exists G.val (by omega) fun he => hn (congrArg Subtype.val he)
  | upper =>
    let c : A.Cell := ⟨(G.val, .upper), G.property⟩
    exact ⟨c, A.carrier_chart c G.property⟩
  | side =>
    have hlt : G.val < A.base.val := by
      refine lt_of_le_of_ne G.property fun he => ?_
      have heq : G = A.whole := Subtype.ext he
      rw [heq, A.chart_top] at hp
      exact hp.2 Set.Subset.rfl
    let c : A.Cell := ⟨(G.val, .side), hlt⟩
    exact ⟨c, A.carrier_chart c G.property⟩

theorem carrier_exists {F : Set (E n)} (hf : R.IsFace F) (hp : F ⊂ R.toSet) :
    ∃ c : A.Cell, A.carrier c = F := by
  obtain ⟨ho | hq, hn⟩ := (A.boundary F).mp ⟨hf, hp⟩
  · exact A.lower_exists ⟨F, ho.1⟩ (faceDim_lt_of_ssubset P ho.1 (toSet_isFace P) ho.2)
      fun he => hn (congrArg Subtype.val he)
  · obtain ⟨⟨G, l⟩, he⟩ := A.chart.surjective ⟨F, hq.1⟩
    have heq : (A.chart (G, l)).val = F := congrArg Subtype.val he
    rw [← heq] at hq hn ⊢
    exact A.chart_exists G l hq.2 hn

end PolytopeGeometry.PrismAttachment

end
end Papers.arxiv_2612_40165
