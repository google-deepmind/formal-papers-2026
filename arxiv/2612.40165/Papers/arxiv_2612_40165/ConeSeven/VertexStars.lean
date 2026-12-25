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

public import Papers.arxiv_2612_40165.ConeSeven.SimplexStacking
public import Papers.arxiv_2612_40165.Geometry.VertexSliceCounts
public import Papers.arxiv_2612_40165.Geometry.CombinatorialTransport

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Vertex stars and actual geometric slices

A vertex of a cube has Boolean upper interval, as does a vertex inside
a cubical facet. For an arbitrary convex polytope, adjoining the empty
face to the ordinary face order of a geometric vertex figure identifies
that order with the full upper interval at the vertex.
-/

open Set Cubical.Cube

noncomputable section

namespace Cubical.ConeSeven.SimplexStacking

variable {d : ℕ}

theorem min_fixed (p : FaceCode d) (hp : IsMin p) (i : Fin d) : p i ≠ .free := by
  let q := faceCode (baseCode p) ∅
  have h : q ≤ p := by
    intro j
    rcases baseCode_matches p j with hj | hj
    · rw [hj]
      exact FaceCoordinate.le_free _
    simp [q, faceCode, hj]
  have hi : p i = .fixed (baseCode p i) := by simpa [q, faceCode] using hp h i
  rw [hi]
  simp

/-- Let exactly the indicated coordinates vary from a given vertex. -/
def unlock (p : FaceCode d) (u : Fin d → Bool) : Above p :=
  ⟨fun i => if u i then .free else p i, fun i => by dsimp; split <;> simp⟩

/-- Faces above a cube vertex correspond to subsets of its free directions. -/
def booleanStar (p : FaceCode d) (hp : IsMin p) : Above p ≃o (Fin d → Bool) := by
  apply OrderIso.symm
  apply iso (unlock p)
  · intro u v
    constructor
    · intro h i
      rw [Bool.le_iff_imp]
      intro hu
      by_contra hv
      have hi := h i
      change (if u i then FaceCoordinate.free else p i) ≤ (if v i then .free else p i) at hi
      rw [ite_eq_left hu, ite_eq_right hv] at hi
      exact min_fixed p hp i (le_antisymm (FaceCoordinate.le_free _) hi)
    intro h i
    change (if u i then FaceCoordinate.free else p i) ≤ (if v i then .free else p i)
    by_cases hi : u i = true
    · rw [ite_eq_left hi, ite_eq_left (Bool.le_iff_imp.mp (h i) hi)]
    rw [ite_eq_right hi]
    split <;> simp
  intro x
  refine ⟨fun i => decide (x.val i = .free), Subtype.ext ?_⟩
  ext i
  change (if decide (x.val i = .free) then FaceCoordinate.free else p i) = x.val i
  by_cases hi : x.val i = .free
  · simp [hi]
  have he : x.val i = .free ∨ p i = x.val i := x.property i
  simp [hi, he.resolve_left hi]

/-- Transport the Boolean description of a vertex star across a cube chart. -/
def aboveBoolean {A : Type} [PartialOrder A] (e : A ≃o FaceCode d)
    (a : A) (ha : IsMin a) : Above a ≃o (Fin d → Bool) :=
  (aboveCongr e a).trans (booleanStar (e a) (e.isMin_apply.mpr ha))

end Cubical.ConeSeven.SimplexStacking

namespace PolytopeGeometry

open ConvexPolytope Cubical.ConeSeven.SimplexStacking

variable {n : ℕ} {P : ConvexPolytope n}

namespace VertexStars

/-- The singleton face determined by a vertex of the polytope. -/
abbrev singletonFace (v : VertexType P) : FaceType P := (vertexFaceEquiv P v).val

theorem singleton_dim (v : VertexType P) : faceDim (singletonFace v).val = 0 :=
  (vertexFaceEquiv P v).property

theorem min_of_zero (V : FaceType P) (hV : faceDim V.val = 0) : IsMin V := by
  intro G hG
  by_contra hn
  have h := faceDim_lt_of_ssubset P G.property V.property (lt_of_le_not_ge hG hn)
  omega

/-- Boolean upper interval inside the facet that receives the new cube. -/
def facetStar (hc : IsCubical P) (hd : 3 ≤ P.dim) (F : FacetType P)
    (V : FaceType P) (hV : faceDim V.val = 0) (h : V ≤ F.val) :
    Above (⟨V, h⟩ : {G : FaceType P // G ≤ F.val}) ≃o (Fin (P.dim - 1) → Bool) := by
  let e := Classical.choice (hc F.val.val F.val.property F.property)
  apply aboveBoolean (((facePolytopeIntervalOrderIso P F.val).symm.trans e).trans
    (cubeFacesOrderIso _ (by omega)))
  exact fun _ hh => min_of_zero V hV hh

/-- The extra least face in the vertex figure corresponds to the vertex itself. -/
def fullSlice {v : VertexType P} (D : DatiFetta P v.val) :
    WithBot (FaceType D.politopo) ≃o Above (singletonFace v) := by
  let V := singletonFace v
  let f : PositiveFaceStar P v → Above V :=
    fun G => ⟨G.val, Set.singleton_subset_iff.mpr G.property.1⟩
  refine D.sliceFaceOrderIso.symm.withBotCongr.trans ?_
  apply botExtend ⟨V, le_rfl⟩ (fun y => y.property) f (fun _ _ => Iff.rfl)
  · intro G
    apply lt_of_le_of_ne (show V ≤ G.val from (f G).property)
    intro he
    have := G.property.2
    rw [← he] at this
    exact Nat.not_succ_le_zero _ ((singleton_dim v) ▸ this)
  rintro ⟨G, hG⟩ hlt
  have hv : v.val ∈ G.val := hG (Set.mem_singleton _)
  have hr := faceDim_lt_of_ssubset P V.property G.property hlt
  rw [singleton_dim] at hr
  exact ⟨⟨G, hv, hr⟩, rfl⟩

end VertexStars

/-- Stacked simplicial means that the entire face lattice is obtained from
a simplex by successive pyramid attachments over facets. -/
def IsStackedSimplicial (Q : ConvexPolytope n) : Prop :=
  IsSimplicial Q ∧ Stacked (WithBot (FaceType Q))

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
