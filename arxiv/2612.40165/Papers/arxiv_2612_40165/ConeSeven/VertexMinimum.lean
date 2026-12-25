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

public import Papers.arxiv_2612_40165.ConeSeven.FacetReconstruction
public import Papers.arxiv_2612_40165.ConeSeven.SmallBoundary
public import Papers.arxiv_2612_40165.Cube.Faces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Vertex minimum and rigidity at the minimum

The local charts are induced by actual isomorphisms from the geometric facets
to cubes. In particular no regularity or uniform vertex figure is assumed.
The conclusion at the minimum is an isomorphism of nonempty face posets.
-/

open Set

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical Cubical.Cube

variable {n d : ℕ} {P : ConvexPolytope n}

/-- The coordinate facet given by one fixed sign. -/
def cubeSide (m : ℕ) (hm : 1 ≤ m) (i : Fin m) (b : Bool) : FacetType (standardCube m) := by
  let code := faceCode (fun _ => b) (Finset.univ.erase i)
  refine ⟨coordinateCubeFace code, ?_⟩
  have hd : (standardCube m).dim = m := ipercubo_isFullDim m hm
  unfold code
  rw [hd, coordinateCubeFace_dim m hm, freeCoords_faceCode,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

@[simp] theorem mem_cubeSide (m : ℕ) (hm : 1 ≤ m) (i : Fin m) (b : Bool)
    (s : Vertex m) : vertIper s ∈ (cubeSide m hm i b).val.val ↔ s i = b := by
  change vertIper s ∈ (coordinateCubeFace (faceCode (fun _ => b) (Finset.univ.erase i))).val ↔ _
  rw [mem_coordinateCubeFace, matches_faceCode_iff]
  simp [FaceAt]

/-- Every facet of the actual cube is specified by one sign. -/
theorem exists_cubeSide (m : ℕ) (hm : 1 ≤ m) (H : FacetType (standardCube m)) :
    ∃ i b, H = cubeSide m hm i b := by
  classical
  obtain ⟨x, hx⟩ := (facePolytope (standardCube m) H.val.property).vertices_nonempty
  obtain ⟨s, rfl⟩ := mem_verticiIper.mp (Finset.mem_filter.mp hx).1
  have hs := (Finset.mem_filter.mp hx).2
  have hd : (standardCube m).dim = m := ipercubo_isFullDim m hm
  have hdH := H.property
  have hcard : (iperFaceFree H.val.val s)ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, ipercubo_face_free_card m hm H.val.property hs]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, s i, Subtype.ext (Subtype.ext ?_)⟩
  apply (face_eq_iff_vertices_eq _ H.val.property (cubeSide m hm i (s i)).val.property).mpr
  intro x hx
  obtain ⟨t, rfl⟩ := mem_verticiIper.mp hx
  rw [vertIper_mem_face_iff m hm H.val.property hs t, mem_cubeSide]
  have hnot (j) : j ∉ iperFaceFree H.val.val s ↔ j = i := by
    rw [← Finset.mem_compl, hi, Finset.mem_singleton]
  simp only [hnot, forall_eq]

/-- Read the labels of a facet in the original polytope's vertex type. -/
def geometricFacetChart (F : FacetType P)
    (e : FaceType (facePolytope P F.val.property) ≃o FaceType (standardCube d)) :
    Vertex d ≃ ↥(faceVertices P F.val.val) :=
  ((cubeVertexEquiv d).trans (vertexOrderEquiv e.symm)).trans
    (faceVerticesEquiv P F.val.property)

theorem mem_geometricFacetChart (F : FacetType P)
    (e : FaceType (facePolytope P F.val.property) ≃o FaceType (standardCube d))
    (R : FaceType (facePolytope P F.val.property)) (s : Vertex d) :
    (geometricFacetChart F e s).val.val ∈ R.val ↔ vertIper s ∈ (e R).val := by
  have h := vertexOrderEquiv_mem_iff e.symm (cubeVertexEquiv d s) (e R)
  rw [OrderIso.symm_apply_apply] at h
  exact h

theorem geometric_trace (F G : FacetType P)
    (e : FaceType (facePolytope P F.val.property) ≃o FaceType (standardCube (d + 1)))
    (hne : ∃ v, v ∈ faceVertices P F.val.val ∧ v ∈ faceVertices P G.val.val) :
    ∃ (s : Vertex (d + 1)) (A : Finset (Fin (d + 1))),
      ∀ t, (geometricFacetChart F e t).val ∈ faceVertices P G.val.val ↔ t ∈ FaceAt s A := by
  classical
  obtain ⟨v, hv, hw⟩ := hne
  have hI := isFace_inter P F.val.property G.val.property
    ⟨v.val, (mem_faceVertices _ _ _).mp hv, (mem_faceVertices _ _ _).mp hw⟩
  let R : FaceType (facePolytope P F.val.property) :=
    ⟨_, facePolytope_isFace_of P F.val.property hI Set.inter_subset_left⟩
  obtain ⟨x, hx⟩ := (facePolytope _ (e R).property).vertices_nonempty
  obtain ⟨s, rfl⟩ := mem_verticiIper.mp (Finset.mem_filter.mp hx).1
  have hs := (Finset.mem_filter.mp hx).2
  refine ⟨s, iperFaceFree (e R).val s, fun t => ?_⟩
  have ht := (mem_geometricFacetChart F e R t).trans
    (vertIper_mem_face_iff _ (by omega) (e R).property hs t)
  have htF := (mem_faceVertices P _ _).mp (geometricFacetChart F e t).property
  rw [mem_faceVertices]
  exact ⟨fun h => ht.mp ⟨htF, h⟩, fun h => (ht.mpr h).2⟩

theorem geometric_adjacent (hd : P.dim = d + 2) (F : FacetType P)
    (e : FaceType (facePolytope P F.val.property) ≃o FaceType (standardCube (d + 1)))
    (i : Fin (d + 1)) (b : Bool) :
    ∃! G : FacetType P, ∀ t, (geometricFacetChart F e t).val ∈ faceVertices P G.val.val ↔
      t i = b := by
  let T := cubeSide (d + 1) (by omega) i b
  let R := e.symm T.val
  have hR := isFace_of_facePolytope P F.val.property R.property
  have hdR : faceDim R.val + 2 = P.dim := by
    have h := T.property
    have he : (standardCube (d + 1)).dim = d + 1 := ipercubo_isFullDim _ (by omega)
    rw [show faceDim R.val = faceDim T.val.val from faceOrderIso_dimension e.symm T.val]
    omega
  have hRF : R.val ⊆ F.val.val := by
    have hsub := face_subset_toSet _ R.property
    rwa [facePolytope_toSet] at hsub
  have hm (t : Vertex (d + 1)) : (geometricFacetChart F e t).val.val ∈ R.val ↔ t i = b := by
    rw [mem_geometricFacetChart, show e R = T.val from e.apply_symm_apply T.val]
    exact mem_cubeSide _ _ _ _ _
  obtain ⟨G, hne, hRG, huniq⟩ := facet_ridge_diamond P hR hdR F hRF
  refine ⟨G, ?_, ?_⟩
  · intro t
    rw [mem_faceVertices, ← hm, ← inter_eq_of_common_ridge P F G hne.symm hR hdR hRF hRG]
    have ht := (mem_faceVertices P _ _).mp (geometricFacetChart F e t).property
    exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  intro H hH
  have hRH : R.val ⊆ H.val.val := by
    apply (faceVertices_subset_iff _ hR H.val.property).mp
    intro x hx
    obtain ⟨t, ht⟩ := (geometricFacetChart F e).surjective
      ⟨x, faceVertices_mono _ hRF hx⟩
    have he : (geometricFacetChart F e t).val = x := congrArg Subtype.val ht
    rw [← he, hH, ← hm, he]
    exact (mem_faceVertices P _ _).mp hx
  rcases huniq H hRH with rfl | h
  · have hb := (hH (fun _ => !b)).mp (geometricFacetChart _ e _).property
    exact ((Bool.not_eq_self b).mp hb).elim
  · exact h

/-- All the local hypotheses used in the small-vertex argument follow from
cubicality and the geometric ridge diamond. -/
def cubicalFacetCharts (hc : IsCubical P) (hd : P.dim = d + 2) :
    FacetCharts d (FacetType P) (VertexType P) := by
  have hex (F : FacetType P) :
      Nonempty (FaceType (facePolytope P F.val.property) ≃o FaceType (standardCube (d + 1))) := by
    have h := hc _ F.val.property F.property
    rwa [CombinatoriallyEquivalent, show P.dim - 1 = d + 1 by omega] at h
  let e (F) := Classical.choice (hex F)
  exact {
    verts := fun F => faceVertices P F.val.val
    distinct := fun F G h => Subtype.ext (Subtype.ext
      ((faceVertices_eq_iff P F.val.property G.val.property).mp h))
    chart := fun F => geometricFacetChart F (e F)
    trace := fun F G => geometric_trace F G (e F)
    adjacent := fun F => geometric_adjacent hd F (e F) }

/-- The vertex bound of Blind and Blind in the range needed for equality
and for the seven-dimensional cone theorem. -/
theorem IsCubical.vertex_minimum (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    2 ^ P.dim ≤ P.vertices.card := by
  obtain ⟨s, hs⟩ := boundaryFacets_nonempty P (by omega)
  obtain ⟨F, _⟩ := (mem_boundaryFacets P s).mp hs
  have he : P.dim = P.dim - 2 + 2 := by omega
  have h := (cubicalFacetCharts hc he).vertex_minimum (by omega) F
  simpa only [VertexType, Fintype.card_coe, ← he] using h

/-- Equality in the vertex bound determines the entire face lattice. -/
theorem IsCubical.cube_of_vertex_minimum (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (heq : P.vertices.card = 2 ^ P.dim) :
    CombinatoriallyEquivalent P (standardCube P.dim) := by
  obtain ⟨s, hs⟩ := boundaryFacets_nonempty P (by omega)
  obtain ⟨F, _⟩ := (mem_boundaryFacets P s).mp hs
  let k := P.dim - 2
  have he : P.dim = k + 2 := by unfold k; omega
  have hcard : Fintype.card (VertexType P) ≤ 2 ^ (k + 2) := by
    simp only [VertexType, Fintype.card_coe, heq, ← he, le_refl]
  obtain ⟨e, hPQ, hQP⟩ :=
    (cubicalFacetCharts hc he).cube_incidence (by omega) hcard F
  rw [he]
  refine ⟨faceOrderIsoOfFacetIncidence (e.trans (cubeVertexEquiv (k + 2))) ?_ ?_⟩
  · intro G
    obtain ⟨i, b, hi⟩ := hPQ G
    refine ⟨cubeSide _ (by omega) i b, fun x => ?_⟩
    change vertIper (e x) ∈ (cubeSide _ _ i b).val.val ↔ x.val ∈ G.val.val
    rw [mem_cubeSide, ← hi]
    exact mem_faceVertices _ _ _
  · intro H
    obtain ⟨i, b, hSide⟩ := exists_cubeSide _ (Nat.succ_pos _) H
    rw [hSide]
    obtain ⟨G, hG⟩ := hQP i b
    refine ⟨G, fun x => ?_⟩
    change vertIper (e x) ∈ (cubeSide _ _ i b).val.val ↔ x.val ∈ G.val.val
    rw [mem_cubeSide, ← hG]
    exact mem_faceVertices _ _ _

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
