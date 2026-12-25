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

public import Papers.arxiv_2612_40165.Equality.TripleLabels

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Lemma 4.2, distinct missing facets through a specified vertex

We count convex hulls as sets of points. A good opposite vertex is
uniquely determined by the hull. The filled hulls inject into the
actual incident three-faces.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Four CubeTriple CubeFrame

variable {n : ℕ} {P : ConvexPolytope n}

theorem SharpEdge.good_boundary_through (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (v : VertexType P) (c : (polytopeGraph P).Coloring Bool)
    (hv : c v = true) {q : VertexType P} (hg : q ∈ good (polytopeGraph P) v) :
    ∃ B : CubeFrame n 3, B.IsBoundary P ∧ v.val ∈ B.body ∧ q.val ∈ B.body ∧ c q = false ∧
      ∀ a : VertexType P, a.val ∈ B.body → c a = false → ¬(polytopeGraph P).Adj v a → a = q := by
  obtain ⟨T⟩ := h.good_triple hc hd hg
  let B := ofLabels (T.point ∘ indexEquiv.symm) ((T.point_injective c hv).comp
    indexEquiv.symm.injective)
  have hb : B.IsBoundary P := h.triple_boundary hc hd T c hv
  have hm (z : Index) : (T.point z).val ∈ B.body := by
    have hz := B.mem_body (indexEquiv z)
    change (T.point (indexEquiv.symm (indexEquiv z))).val ∈ B.body at hz
    rwa [Equiv.symm_apply_apply] at hz
  refine ⟨B, hb, hm (false, none), hm (true, none),
    T.point_color c hv true none, ?_⟩
  intro a ha hca hn
  obtain ⟨s, hs⟩ := (hb.vertex_mem_body a.property).mp ha
  have he : T.point (indexEquiv.symm s) = a := Subtype.ext hs
  subst a
  exact T.opposite_unique c hv _ hca hn

/-- At least `degree v - 4` distinct missing facets contain `v`. -/
theorem SharpEdge.missing_count_four (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (v : VertexType P) :
    ∃ S : Finset (Set (E n)), (polytopeGraph P).degree v - 4 ≤ S.card ∧
      ∀ F ∈ S, v.val ∈ F ∧ ∃ B : CubeFrame n 3, B.Missing P ∧ B.body = F := by
  obtain ⟨c, hv⟩ := hc.white_at (by omega) v
  let g := good (polytopeGraph P) v
  choose B hb hvB hqB hcol hu using fun q : g => h.good_boundary_through hc hd v c hv q.property
  let filled (q : g) := P.IsFace (B q).body ∧ faceDim (B q).body = 3
  let U := Finset.univ.filter filled
  let V := Finset.univ.filter fun q => ¬filled q
  let f (q : g) := (B q).body
  have hi : Function.Injective f := by
    intro q r he
    have hr := hqB r
    change (B q).body = (B r).body at he
    rw [← he] at hr
    exact Subtype.ext (hu q r.val hr (hcol r) ((mem_good _ _ _).mp r.property).1).symm
  have hcard : U.card ≤ incidentFaceNumber P v 3 := by
    let e (q : U) : IncidentFaceType P v 3 :=
      ⟨⟨f q.val, (Finset.mem_filter.mp q.property).2.1⟩,
        (Finset.mem_filter.mp q.property).2.2, hvB q.val⟩
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective e
    intro q r he
    exact Subtype.ext (hi (congrArg (fun x => x.val.val) he))
  refine ⟨V.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi]
    have hsum : U.card + V.card = g.card := by
      unfold U V
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
    have hc' := h.good_count hc hd v
    have hf := h.facet_count_four hc hd v
    unfold g at hsum
    omega
  · intro F hF
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hF
    exact ⟨hvB q, B q, ⟨hb q, (Finset.mem_filter.mp hq).2⟩, rfl⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
