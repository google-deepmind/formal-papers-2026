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

public import Papers.arxiv_2612_40165.Equality.GenericPins
public import Papers.arxiv_2612_40165.Equality.FacetSupport

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Sharp bipartite systems and first neighbourhoods

The restriction to one facet is an isomorphism at equality. Hence
every solution on the facet, in particular on its small corner
subsystem, extends to the original graph.
-/

open Finset Module
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Bipartite

variable {V F : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : G.Coloring Bool} {d : ℕ} {p : White c → Fin d → ℝ}
  (C : FacetCover (black c) (white c) F)

/-- Rank properties after saturating the one-sided estimate. -/
structure SharpSystem (d : ℕ) (p : White c → Fin d → ℝ) : Prop where
  /-- Parameter vectors in general position. -/
  independent : IndependentParameters p
  /-- Any choice of the requisite number of neighbours suffices for pinning. -/
  pins : AnyPins c p
  /-- Vanishing on the pinned neighbours propagates through the entire star. -/
  localPropagation : C.LocalPropagation d p
  /-- The edge equations are linearly independent. -/
  surjective : Function.Surjective (bipartiteSystem d (black c) (white c) p)
  /-- Every facet solution extends to a global solution. -/
  extendsFacet : ∀ f, Function.Surjective (C.restriction d p f)
  /-- The solution space has exactly the facet dimension. -/
  rank : finrank ℝ (Solutions c p) = 2 ^ (d - 1)

theorem sharpSystem_of_eq (hF : Nonempty F)
    (heq : d * Fintype.card (Black c) + Fintype.card (White c) =
      Fintype.card (Edge c) + 2 ^ (d - 1))
    (hind : IndependentParameters p) (hpins : AnyPins c p)
    (hloc : C.LocalPropagation d p)
    (hdim : ∀ f, finrank ℝ (solutionSpace d (C.facetBlack f) (C.facetWhite f)
      (fun z : {w : White c // C.whiteMem f w} => p z.val)) = 2 ^ (d - 1)) :
    SharpSystem C d p := by
  have h (f : F) := sharp_restriction (C.restriction d p f)
    (C.restriction_injective d p hloc f) (heq.trans (congrArg _ (hdim f).symm))
  obtain ⟨f⟩ := hF
  exact ⟨hind, hpins, hloc, (h f).1, fun g => (h g).2.1, (h f).2.2.trans (hdim f)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem solution_zero_of_black (hloc : C.LocalPropagation d p)
    (m : Solutions c p) (f : F) (h : ∀ a, C.blackMem f a → m.val.1 a = 0) : m = 0 := by
  apply Subtype.ext
  apply C.solution_eq_zero d p hloc m.val m.property f
  refine ⟨h, ?_⟩
  intro z hz
  obtain ⟨e, he, hez⟩ := C.whiteIncident f z hz
  have hrow := (mem_solutionSpace_iff _ _ _ _ _).mp m.property e
  rw [h _ (C.edgeBlack f e he), hez] at hrow
  simpa using hrow

/-- Vector coordinates in the chosen facet next to the central white vertex. -/
def sector (f : F) (z : White c) : Finset {a : Black c // C.blackMem f a} :=
  univ.filter fun a => G.Adj z.val a.val.val

@[simp] theorem mem_sector (f : F) (z : White c) (a : {a : Black c // C.blackMem f a}) :
    a ∈ sector C f z ↔ G.Adj z.val a.val.val := by simp [sector]

/-- Every edge between two vertices of a facet belongs to it. -/
def Induced : Prop :=
  ∀ f e, C.blackMem f (black c e) → C.whiteMem f (white c e) → C.edgeMem f e

theorem sector_multiplicity (hfull : Induced C) (f : F) (z : White c)
    (y : {w : White c // C.whiteMem f w}) :
    Projection.multiplicity (C.facetBlack f) (C.facetWhite f) (sector C f z) y =
      ((sector C f z).filter fun a => G.Adj y.val.val a.val.val).card := by
  let e : {e : Projection.Rows (C.facetBlack f) (sector C f z) //
        C.facetWhite f e.val = y} ≃
      ↥((sector C f z).filter fun a => G.Adj y.val.val a.val.val) :=
    { toFun := fun e => ⟨C.facetBlack f e.val.val, mem_filter.mpr
        ⟨e.val.property, by
          exact (congrArg (fun w : {w : White c // C.whiteMem f w} =>
            G.Adj w.val.val (C.facetBlack f e.val.val).val.val)
            e.property).mp e.val.val.val.property.symm⟩⟩
      invFun := fun a =>
        let h := mem_filter.mp a.property
        let e : Edge c := ⟨(a.val.val, y.val), h.2.symm⟩
        ⟨⟨⟨e, hfull f e a.val.property y.property⟩, h.1⟩, rfl⟩
      left_inv := by
        intro a
        exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
          (Prod.ext rfl (congrArg Subtype.val a.property.symm)))))
      right_inv := fun _ => rfl }
  rw [Projection.multiplicity_eq_natCard, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem sector_lower (hsharp : SharpSystem C d p) (hd : 2 ≤ d) (hfull : Induced C)
    (f : F) (z : White c) (hz : C.whiteMem f z)
    (hc : (sector C f z).card = d - 1)
    (hdeg : ∀ a, Fintype.card (C.EdgeAtBlack f a) = d - 1)
    (hpair : ∀ y : {w : White c // C.whiteMem f w}, y.val ≠ z →
      ((sector C f z).filter fun a => G.Adj y.val.val a.val.val).card ≤ 2) :
    1 + d.choose 2 ≤ dimOn c p (G.neighborFinset z.val) := by
  let t := sector C f z
  let u := vectorSet c (G.neighborFinset z.val)
  let i (a : t) : u := ⟨a.val.val, (mem_vectorSet _ _ _).mpr
    ((G.mem_neighborFinset _ _).mpr ((mem_sector _ _ _ _).mp a.property))⟩
  let pf := fun y : {w : White c // C.whiteMem f w} => p y.val
  have hext : Projection.dim (C.facetBlack f) (C.facetWhite f) pf t ≤
      Projection.dim (black c) (white c) p u := by
    apply Projection.dim_mono_of_extension
      (b := C.facetBlack f) (w := C.facetWhite f) (p := pf)
      (b' := black c) (w' := white c) (p' := p) t u i
    intro m
    obtain ⟨v, rfl⟩ := hsharp.extendsFacet f m
    exact ⟨v, fun _ => rfl⟩
  apply le_trans _ hext
  refine Projection.facet_lower (b := C.facetBlack f) (w := C.facetWhite f) (p := pf)
    hd t hc ⟨z, hz⟩ (fun a _ => Nat.card_eq_fintype_card.trans (hdeg a)) ?_ ?_ ?_
  · intro a
    apply hsharp.independent.on_tuple (fun e : C.EdgeAtBlack f a => white c e.val.val)
    · intro e g h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val (e.property.trans g.property.symm)) h
    · rw [hdeg]
      omega
  · unfold t
    rw [sector_multiplicity C hfull, card_filter_eq_iff.mpr]
    · exact hc
    · exact fun a ha => (mem_sector _ _ _ _).mp ha
  · intro y hy
    unfold t
    rw [sector_multiplicity C hfull]
    exact hpair y (fun h => hy (Subtype.ext h))

end Cubical.Bipartite

end
end Papers.arxiv_2612_40165
