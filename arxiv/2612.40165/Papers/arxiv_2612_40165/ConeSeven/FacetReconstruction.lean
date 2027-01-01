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

public import Papers.arxiv_2612_40165.Geometry.FacetGeometry

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Recovering the face order from vertex-facet incidences

A facet of a facet is a ridge. Its second containing facet supplies the
induction step for separating a point from a proper face. Thus a bijection of
vertices carrying the two facet families to each other determines an order
isomorphism without any assumption about lower-dimensional incidences.
-/

open Set

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n m : ℕ} {P : ConvexPolytope n} {Q : ConvexPolytope m}

/-- A common ridge is the entire intersection of two distinct facets. -/
theorem inter_eq_of_common_ridge (P : ConvexPolytope n)
    (F G : FacetType P) (hne : F ≠ G) {R : Set (E n)} (hR : P.IsFace R)
    (hd : faceDim R + 2 = P.dim) (hF : R ⊆ F.val.val) (hG : R ⊆ G.val.val) :
    F.val.val ∩ G.val.val = R := by
  have hsub := Set.subset_inter hF hG
  by_contra heq
  have hI := isFace_inter P F.val.property G.val.property (hR.2.mono hsub)
  have hlo := faceDim_lt_of_ssubset P hR hI (hsub.ssubset_of_ne (Ne.symm heq))
  have hdF := F.property
  have hdG := G.property
  have hFG : ¬ F.val.val ⊆ G.val.val := by
    intro hs
    have hlt := faceDim_lt_of_ssubset P F.val.property G.val.property
      (hs.ssubset_of_ne (fun h => hne (Subtype.ext (Subtype.ext h))))
    omega
  have hhi := faceDim_lt_of_ssubset P hI F.val.property
    ⟨Set.inter_subset_left, fun h => hFG (h.trans Set.inter_subset_right)⟩
  omega

/-- Each point of the polytope outside a face is excluded by a facet containing
that face. The ambient dimension of the polytope is unrestricted. -/
theorem facet_separating_face (P : ConvexPolytope n) {A : Set (E n)} (hA : P.IsFace A)
    {x : E n} (hx : x ∈ P.toSet) (hxA : x ∉ A) :
    ∃ F : FacetType P, A ⊆ F.val.val ∧ x ∉ F.val.val := by
  have hlt : faceDim A < P.dim := faceDim_lt_of_ssubset P hA (toSet_isFace P)
    ⟨face_subset_toSet P hA, fun h => hxA (h hx)⟩
  obtain ⟨B, hB, hdB, hAB⟩ := face_contained_in_facet P hA hlt
  let F : FacetType P := ⟨⟨B, hB⟩, hdB⟩
  by_cases hxB : x ∈ B
  · have hdQ : (facePolytope P hB).dim = faceDim B := by
      unfold ConvexPolytope.dim
      rw [facePolytope_toSet]
      rfl
    obtain ⟨T, hAT, hxT⟩ := facet_separating_face (facePolytope P hB)
      (facePolytope_isFace_of P hB hA hAB) (by rwa [facePolytope_toSet]) hxA
    have hT := isFace_of_facePolytope P hB T.val.property
    have hdT : faceDim T.val.val + 2 = P.dim := by
      have := T.property
      omega
    have hTF : T.val.val ⊆ F.val.val := by
      have hs := face_subset_toSet _ T.val.property
      rwa [facePolytope_toSet] at hs
    obtain ⟨G, hne, hTG, _⟩ := facet_ridge_diamond P hT hdT F hTF
    refine ⟨G, hAT.trans hTG, fun hxG => hxT ?_⟩
    rw [← inter_eq_of_common_ridge P F G hne.symm hT hdT hTF hTG]
    exact ⟨hxB, hxG⟩
  · exact ⟨F, hAB, hxB⟩
termination_by P.dim
decreasing_by omega

/-- The nonempty face is exactly the intersection of its containing facets,
relative to the polytope. This includes the improper face. -/
theorem mem_face_iff_forall_containing_facets (P : ConvexPolytope n)
    {A : Set (E n)} (hA : P.IsFace A) {x : E n} (hx : x ∈ P.toSet) :
    x ∈ A ↔ ∀ F : FacetType P, A ⊆ F.val.val → x ∈ F.val.val := by
  refine ⟨fun h _ hF => hF h, fun hall => ?_⟩
  by_contra h
  obtain ⟨F, hF, hnot⟩ := facet_separating_face P hA hx h
  exact hnot (hall F hF)

/-- A vertex bijection taking every facet to a face takes every nonempty
face to a face. No inverse condition is needed for this implication. -/
theorem exists_face_of_facet_incidence (e : VertexType P ≃ VertexType Q)
    (hPQ : ∀ F : FacetType P, ∃ G : FaceType Q,
      ∀ v, (e v).val ∈ G.val ↔ v.val ∈ F.val.val)
    (A : FaceType P) :
    ∃ B : FaceType Q, ∀ v, (e v).val ∈ B.val ↔ v.val ∈ A.val := by
  classical
  obtain ⟨w, hw⟩ := (facePolytope P A.property).vertices_nonempty
  let a : VertexType P := ⟨w, (Finset.mem_filter.mp hw).1⟩
  have ha : a.val ∈ A.val := (Finset.mem_filter.mp hw).2
  have aux (s : Finset (VertexType P)) :
      ∃ B : FaceType Q, (∀ v : VertexType P, v.val ∈ A.val → (e v).val ∈ B.val) ∧
        ∀ v ∈ s, (e v).val ∈ B.val → v.val ∈ A.val := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨Q.toSet, toSet_isFace Q⟩, fun v _ =>
        subset_convexHull ℝ _ (e v).property, by simp⟩
    | @insert v s _ ih =>
      obtain ⟨B, hB, hs⟩ := ih
      by_cases hv : v.val ∈ A.val
      · refine ⟨B, hB, fun u hu he => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv
        · exact hs u hu he
      · obtain ⟨F, hF, hvF⟩ := facet_separating_face P A.property
          (subset_convexHull ℝ _ v.property) hv
        obtain ⟨G, hG⟩ := hPQ F
        have hI := isFace_inter Q B.property G.property
          ⟨(e a).val, hB a ha, (hG a).mpr (hF ha)⟩
        refine ⟨⟨_, hI⟩, fun u hu => ⟨hB u hu, (hG u).mpr (hF hu)⟩, fun u hu he => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact (hvF ((hG _).mp he.2)).elim
        · exact hs u hu he.1
  obtain ⟨B, hAB, hBA⟩ := aux Finset.univ
  exact ⟨B, fun v => ⟨hBA v (Finset.mem_univ _), hAB v⟩⟩

/-- Reconstruct the complete order of nonempty faces from the two sets of
vertex-facet incidences. -/
def faceOrderIsoOfFacetIncidence (e : VertexType P ≃ VertexType Q)
    (hPQ : ∀ F : FacetType P, ∃ G : FacetType Q,
      ∀ v, (e v).val ∈ G.val.val ↔ v.val ∈ F.val.val)
    (hQP : ∀ G : FacetType Q, ∃ F : FacetType P,
      ∀ v, (e v).val ∈ G.val.val ↔ v.val ∈ F.val.val) :
    FaceType P ≃o FaceType Q := by
  have hf (F : FacetType P) : ∃ G : FaceType Q, ∀ v, (e v).val ∈ G.val ↔ v.val ∈ F.val.val := by
    obtain ⟨G, h⟩ := hPQ F
    exact ⟨G.val, h⟩
  have hg (G : FacetType Q) :
      ∃ F : FaceType P, ∀ w, (e.symm w).val ∈ F.val ↔ w.val ∈ G.val.val := by
    obtain ⟨F, h⟩ := hQP G
    exact ⟨F.val, fun w => by simpa using (h (e.symm w)).symm⟩
  choose f h using exists_face_of_facet_incidence e hf
  choose g k using exists_face_of_facet_incidence e.symm hg
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · intro A
    apply Subtype.ext
    apply (face_eq_iff_vertices_eq P (g (f A)).property A.property).mpr
    intro v hv
    simpa using (k (f A) (e ⟨v, hv⟩)).trans (h A ⟨v, hv⟩)
  · intro B
    apply Subtype.ext
    apply (face_eq_iff_vertices_eq Q (f (g B)).property B.property).mpr
    intro w hw
    simpa using (h (g B) (e.symm ⟨w, hw⟩)).trans (k B ⟨w, hw⟩)
  · intro A B
    change (f A).val ⊆ (f B).val ↔ A.val ⊆ B.val
    constructor
    · intro hsub
      apply (faceVertices_subset_iff P A.property B.property).mp
      intro v hv
      rw [mem_faceVertices] at hv ⊢
      exact (h B v).mp (hsub ((h A v).mpr hv))
    · intro hsub
      apply (faceVertices_subset_iff Q (f A).property (f B).property).mp
      intro w hw
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [mem_faceVertices] at hw ⊢
      exact (h B v).mpr (hsub ((h A v).mp hw))

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
