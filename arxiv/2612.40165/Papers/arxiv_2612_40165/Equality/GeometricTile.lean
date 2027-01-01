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

public import Papers.arxiv_2612_40165.Cube.Subfaces
public import Papers.arxiv_2612_40165.Equality.Corners
public import Papers.arxiv_2612_40165.Equality.Coordinates
public import Papers.arxiv_2612_40165.Equality.Assembly

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Realising the sides of a candidate cube

Each lower side is a face at the original corner. Each upper side will
be a face at a neighbour of that corner. The tile records the complete
vertex set of the face.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical

variable {n k : ℕ} {P : ConvexPolytope n} {v : VertexType P} {i : Fin k}

/-- Realisation of the tile as a `(k-1)`-dimensional exposed face. -/
def GeometricTile (P : ConvexPolytope n) {i : Fin k} (T : Tile (polytopeGraph P) i) : Prop :=
  ∃ F, P.IsFace F ∧ faceDim F = k - 1 ∧
    ∀ x : VertexType P, x.val ∈ F ↔ x ∈ Set.range T.map

theorem AllCorners.tile (h : AllCorners P k) (hc : IsCubical P)
    (hk : 3 ≤ k) (hkd : k ≤ P.dim) (a : Free i → VertexType P)
    (ha : Function.Injective a) (hcl : CornerClique v (Finset.univ.image a)) :
    ∃ T : Tile (polytopeGraph P) i, T.map ∅ = v ∧
      (∀ j : Free i, T.map {j.val} = a j) ∧ GeometricTile P T := by
  have he : (Finset.univ.image a).card = k - 1 := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, card_free, Fintype.card_fin]
  obtain ⟨F, hF⟩ := h v _ hcl (by omega)
  have hd := hF.dim.trans he
  obtain ⟨φ⟩ := hc.properFace_isCube P (by omega) hF.face (by omega)
  let Q := facePolytope P hF.face
  let e := cubeCodeGraphIso Q (by omega : 1 ≤ faceDim F) φ
  let f (z : Cube.Vertex (faceDim F)) := faceVertexInclusion P hF.face (e.symm z)
  have hf : Function.Injective f := by
    intro x y heq
    exact e.symm.injective (Subtype.ext (congrArg (fun u : VertexType P => u.val) heq))
  have hg (x y) : (polytopeGraph P).Adj (f x) (f y) ↔ (Cube.graph (faceDim F)).Adj x y :=
    (facePolytope_graph_adj_iff P hF.face (e.symm x) (e.symm y)).symm.trans e.symm.map_rel_iff
  have hr (x : VertexType P) : x.val ∈ F ↔ x ∈ Set.range f := by
    constructor
    · intro hx
      let z : VertexType Q := ⟨x.val, Finset.mem_filter.mpr ⟨x.property, hx⟩⟩
      refine ⟨e z, ?_⟩
      unfold f
      rw [e.symm_apply_apply]
      rfl
    · rintro ⟨z, rfl⟩
      exact (Finset.mem_filter.mp (e.symm z).property).2
  obtain ⟨o, ho⟩ := (hr v).mp hF.mem
  have hdir (j : Free i) := (hF.directions (a j)).mp
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  obtain ⟨T, hT, haxis, hmap⟩ := Tile.exists_tile o
    (show Fintype.card (Fin k) - 1 = faceDim F by rw [Fintype.card_fin, hd])
    f hf hg a ha (fun j => ho.symm ▸ (hdir j).1) (fun j => (hr _).mp (hdir j).2)
  exact ⟨T, hT.trans ho, haxis, F, hF.face, hd, fun x => hmap.symm ▸ hr x⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
