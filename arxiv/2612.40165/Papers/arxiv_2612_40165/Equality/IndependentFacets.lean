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

public import Papers.arxiv_2612_40165.Equality.IndependentPins

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Lemma 3.1 and Proposition 3.2 at prescribed parameters

The common nonvanishing locus suffices for the counting arguments. The
results here also apply to each algebraically independent tuple over ℚ.
First pin the neighbours in a facet. For its dimension count, independence
of the vectors at each black vertex makes all its edge equations independent.
-/

attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

variable {n : ℕ} {P : ConvexPolytope n} {c : (polytopeGraph P).Coloring Bool}

theorem IsCubical.propagation_of_any_pins (hc : IsCubical P) (hd : 3 ≤ P.dim)
    {p : White c → Fin P.dim → ℝ} (hp : AnyPins c p) :
    (cubicalFacetCover P hc hd c).LocalPropagation P.dim p := by
  intro m hm f w hw hpin e he
  let G := polytopeGraph P
  let t := Finset.univ.filter fun a : VertexType P => a.val ∈ f.val.val ∧ G.Adj w.val a
  have ht : t.card = P.dim - 1 := by
    have hf := f.property
    have h := hc.face_neighbor_card P (by omega) f.val.property (by omega) w.val hw
    unfold t G
    rw [← Fintype.card_subtype]
    exact ((Fintype.card_congr (Equiv.refl _)).trans h).trans (by omega)
  have hu : t ⊆ G.neighborFinset w.val := by
    intro a ha
    exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp ha).2.2
  have hz : ZeroOn c p ⟨m, hm⟩ t := by
    intro a ha
    obtain ⟨haF, haw⟩ := (Finset.mem_filter.mp ha).2
    exact hpin ⟨(a, w), haw.symm⟩ rfl haF
  apply hp w t ht hu ⟨m, hm⟩ hz (black c e)
  apply (G.mem_neighborFinset _ _).mpr
  rw [← he]
  exact e.property.symm

theorem IsCubical.facet_dimension_of_independent (hc : IsCubical P) (hd : 3 ≤ P.dim)
    {p : White c → Fin P.dim → ℝ} (hp : Cubical.IndependentParameters p) :
    let C := cubicalFacetCover P hc hd c
    ∀ f, Module.finrank ℝ (Cubical.solutionSpace P.dim (C.facetBlack f) (C.facetWhite f)
      (fun z : {w : White c // C.whiteMem f w} => p z.val)) = 2 ^ (P.dim - 1) := by
  intro C f
  have hind (b : {b : Black c // C.blackMem f b}) :
      LinearIndependent ℝ (fun e : C.EdgeAtBlack f b => p (white c e.val.val)) := by
    apply hp.on_tuple _ (facet_global_whiteEndpoint_injective P hc hd c f b)
    have hdegree : Fintype.card (C.EdgeAtBlack f b) = P.dim - 1 :=
      (Fintype.card_congr (Equiv.refl _)).trans (hc.facet_black_degree P hd c f b)
    exact hdegree.trans_le (Nat.sub_le _ _)
  have hr := Cubical.solutionSpace_finrank_add_edges P.dim (C.facetBlack f) (C.facetWhite f)
    (fun z : {w : White c // C.whiteMem f w} => p z.val) hind
  obtain ⟨hb, hw⟩ := hc.facet_color_cards P hd c f
  have hb' : Fintype.card {b : Black c // C.blackMem f b} = 2 ^ (P.dim - 2) :=
    (Fintype.card_congr (Equiv.refl _)).trans hb
  have hw' : Fintype.card {w : White c // C.whiteMem f w} = 2 ^ (P.dim - 2) :=
    (Fintype.card_congr (Equiv.refl _)).trans hw
  have he : Fintype.card {e : Edge c // C.edgeMem f e} =
      (P.dim - 1) * 2 ^ (P.dim - 2) :=
    (Fintype.card_congr (Equiv.refl _)).trans (hc.facet_edges_card P hd c f)
  rw [hb', hw', he] at hr
  have hpow : 2 ^ (P.dim - 1) = 2 ^ (P.dim - 2) * 2 := by
    rw [← pow_succ, show P.dim - 2 + 1 = P.dim - 1 by omega]
  rw [hpow]
  nlinarith [congrArg (fun x => x * 2 ^ (P.dim - 2))
    (show P.dim - 1 + 1 = P.dim by omega)]

/-- Lemma 3.1 and Proposition 3.2 hold on every facet simultaneously.
The hypothesis is the algebraic independence convention in §2. -/
theorem IsCubical.facet_determination_at_independent (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) {x : White c × Fin P.dim → ℝ}
    (hx : AlgebraicIndependent ℚ x) :
    let C := cubicalFacetCover P hc (by omega) c
    let p := fun w i => x (w, i)
    C.LocalPropagation P.dim p ∧
      (∀ f, Function.Injective (C.restriction P.dim p f)) ∧
      (∀ f, Module.finrank ℝ (Cubical.solutionSpace P.dim (C.facetBlack f) (C.facetWhite f)
        (fun z : {w : White c // C.whiteMem f w} => p z.val)) = 2 ^ (P.dim - 1)) := by
  intro C p
  have hp := hc.any_pins_at_independent hd c hx
  have hl := hc.propagation_of_any_pins (by omega) hp
  exact ⟨hl, C.restriction_injective P.dim p hl, hc.facet_dimension_of_independent
    (by omega) (Cubical.independentParameters_of_algebraicIndependent hx)⟩

/-- At one-sided equality the extension and independence statements of §4
hold at every prescribed algebraically independent tuple. -/
theorem SharpColour.system_at_independent (h : SharpColour P c) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) {x : White c × Fin P.dim → ℝ} (hx : AlgebraicIndependent ℚ x) :
    SharpSystem (cubicalFacetCover P hc (by omega) c) P.dim (fun z i => x (z, i)) := by
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  obtain ⟨f, _⟩ := vertex_in_facet P (by omega) ⟨v, hv⟩
  obtain ⟨hl, _, hdim⟩ := hc.facet_determination_at_independent hd c hx
  refine sharpSystem_of_eq _ ⟨f⟩ ?_ (Cubical.independentParameters_of_algebraicIndependent hx)
    (hc.any_pins_at_independent hd c hx) hl hdim
  rw [card_edges, edgeSet_card_eq_faceNumber P (by omega)]
  exact h

end PolytopeGeometry

end Papers.arxiv_2612_40165
