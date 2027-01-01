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

public import Papers.arxiv_2612_40165.ConeSeven.Polar
public import Papers.arxiv_2612_40165.Geometry.SimplicialBoundary

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Simplicial polytopes and the facet nerve of the polar

A family of vertices lies on one proper face precisely when its supporting
planes meet in the polar. Simpliciality then makes every nonempty such
family the vertex set of a unique face, giving the required reversed
face-number indexing, including the empty family.
-/

open Set

noncomputable section

namespace PolytopeGeometry.Polar.Chart

open ConvexPolytope

variable {n d : ℕ} {P : ConvexPolytope n} (D : Chart P d)

open Classical in
/-- The finite nerve of the polar facets. -/
def nerve : Finset (Finset (VertexType P)) :=
  Finset.univ.filter fun s => (D.sectionSet s).Nonempty

@[simp] theorem mem_nerve {s : Finset (VertexType P)} :
    s ∈ D.nerve ↔ (D.sectionSet s).Nonempty := by
  simp [nerve]

theorem empty_mem_nerve : ∅ ∈ D.nerve :=
  D.mem_nerve.mpr ⟨0, D.zero_mem, by simp⟩

theorem facet_containing (hd : 1 ≤ P.dim) {s : Finset (VertexType P)}
    (hs : s ∈ D.nerve) :
    ∃ F : FacetType P, s ⊆ faceVertices P F.val.val := by
  rcases s.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · obtain ⟨u, hu⟩ := P.vertices_nonempty
    obtain ⟨F, _⟩ := vertex_in_facet P hd ⟨u, hu⟩
    exact ⟨F, by simp [h]⟩
  obtain ⟨x, hx, ht⟩ := D.mem_nerve.mp hs
  obtain ⟨A, hA, ha, he⟩ := D.active_face hx (ht v hv)
  have hlt : faceDim A < P.dim := faceDim_lt_of_ssubset P hA (toSet_isFace P)
    ((face_subset_toSet P hA).ssubset_of_ne ha)
  obtain ⟨F, hF, hdF, hAF⟩ := face_contained_in_facet P hA hlt
  exact ⟨⟨⟨F, hF⟩, hdF⟩, fun w hw => (mem_faceVertices _ _ _).mpr
    (hAF ((he w).mp (ht w hw)))⟩

/-- This establishes simplicity for the polar without presuming a
correspondence between primal and dual face posets. -/
theorem geomSimple (hd : 1 ≤ P.dim) (hp : IsSimplicial P)
    (s : Finset (VertexType P)) (hs : (D.sectionSet s).Nonempty) :
    LinearIndependent ℝ (fun v : s => D.normal v.val) := by
  classical
  obtain ⟨F, hF⟩ := D.facet_containing hd (D.mem_nerve.mpr hs)
  let e (v : s) : VertexType (facePolytope P F.val.property) :=
    ⟨v.val.val, Finset.mem_filter.mpr
      ⟨v.val.property, (mem_faceVertices P _ _).mp (hF v.property)⟩⟩
  have he : Function.Injective e := by
    intro v w h
    have hval : (e v).val = (e w).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hval)
  exact D.linearIndependent_of_affineIndependent hs
    ((hp _ F.val.property F.property).comp_embedding ⟨e, he⟩)

theorem face_mem {A : Set (E n)} (hA : P.IsFace A) (ha : faceDim A < P.dim) :
    faceVertices P A ∈ D.nerve := by
  obtain ⟨x, hx, h⟩ := D.expose hA (fun he => ha.ne (congrArg faceDim he))
  exact D.mem_nerve.mpr ⟨x, hx, fun v hv => (h v).mpr ((mem_faceVertices P _ _).mp hv)⟩

/-- The polar's codimension-zero count is one. -/
theorem nerve_zero : (D.nerve.filter (fun s => s.card = 0)).card = 1 := by
  have h : D.nerve.filter (fun s => s.card = 0) = {∅} := by
    ext s
    simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨And.right, fun hs => ⟨hs.symm ▸ D.empty_mem_nerve, hs⟩⟩
  rw [h, Finset.card_singleton]

/-- Every nonempty family in the nerve is the vertex set of a primal
simplex, whose dimension is one less than the cardinality of the family. -/
theorem nerve_succ (hp : IsSimplicial P) {i : ℕ} (hi : i < P.dim) :
    (D.nerve.filter (fun s => s.card = i + 1)).card = faceNumber P i := by
  symm
  unfold faceNumber
  apply Finset.card_bij (fun F _ => faceVertices P F)
  · intro F hF
    obtain ⟨hf, hd⟩ := Finset.mem_filter.mp hF
    have h := (mem_faceSet _ _).mp hf
    have hn := D.face_mem h (hd.trans_lt hi)
    obtain ⟨G, hG⟩ := D.facet_containing (by omega) hn
    have hFG := (faceVertices_subset_iff _ h G.val.property).mp hG
    refine Finset.mem_filter.mpr ⟨hn, ?_⟩
    rw [simplicial_ridge_vertices_card P hp h G hFG, hd]
  · intro A hA B hB he
    exact (faceVertices_eq_iff P ((mem_faceSet _ _).mp (Finset.mem_filter.mp hA).1)
      ((mem_faceSet _ _).mp (Finset.mem_filter.mp hB).1)).mp he
  · intro s hs
    obtain ⟨hn, hcard⟩ := Finset.mem_filter.mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨G, hG⟩ := D.facet_containing (by omega) hn
    have hface := face_subset_simplex_isFace P G.val.property
      (hp _ G.val.property G.property) s hG hne
    have hdim := face_subset_simplex_dimension P G.val.property
      (hp _ G.val.property G.property) s hG hne
    exact ⟨_, Finset.mem_filter.mpr ⟨(mem_faceSet _ _).mpr hface, by omega⟩,
      faceVertices_vertexHull P s⟩

end PolytopeGeometry.Polar.Chart

end
end Papers.arxiv_2612_40165
