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

public import Papers.arxiv_2612_40165.Equality.LowerSides

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Cube boundaries in the original affine space

A frame is an injective labelling of points by subsets of the coordinate
set. The boundary condition says that these are vertices of the given
polytope and each of the `2k` prescribed sides is an exposed face of
dimension `k-1`. All labels are actual points: the same boundary may be
compared across a section and its two pieces.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical

variable {n k : ℕ} {P : ConvexPolytope n}

/-- An injectively labelled collection of `2^k` points. -/
structure CubeFrame (n k : ℕ) where
  /-- The point assigned to each cube vertex. -/
  x : Finset (Fin k) → E n
  /-- Different labels give different points. -/
  injective : Function.Injective x

namespace CubeFrame

/-- A cube vertex encoded by the set of its positive coordinates. -/
abbrev Label (k : ℕ) := Finset (Fin k)

/-- Binary membership indicator. -/
def bit (s : Label k) (i : Fin k) : Bool := decide (i ∈ s)

@[simp] theorem bit_true (s : Label k) (i : Fin k) : bit s i = true ↔ i ∈ s := by simp [bit]
@[simp] theorem bit_false (s : Label k) (i : Fin k) : bit s i = false ↔ i ∉ s := by simp [bit]

variable (B : CubeFrame n k)

/-- All labelled vertices as a finite set. -/
def points : Finset (E n) := Finset.univ.image B.x

/-- The convex hull of all labelled vertices. -/
def body : Set (E n) := convexHull ℝ (B.points : Set (E n))

/-- The vertices with a prescribed value in one coordinate. -/
def sidePoints (i : Fin k) (b : Bool) : Finset (E n) :=
  (Finset.univ.filter fun s => bit s i = b).image B.x

/-- The hull of a coordinate side. -/
def side (i : Fin k) (b : Bool) : Set (E n) := convexHull ℝ (B.sidePoints i b : Set (E n))

/-- Each layer of the cube boundary belongs to the actual face lattice. -/
structure IsBoundary (P : ConvexPolytope n) : Prop where
  /-- All labels are actual vertices of the ambient polytope. -/
  vertices : ∀ s, B.x s ∈ P.vertices
  /-- Every labelled side is an exposed face. -/
  face : ∀ i b, P.IsFace (B.side i b)
  /-- Each side has the expected affine dimension. -/
  dim : ∀ i b, faceDim (B.side i b) = k - 1

/-- A missing facet has all its sides present but is itself absent. -/
def Missing (P : ConvexPolytope n) : Prop :=
  B.IsBoundary P ∧ ¬(P.IsFace B.body ∧ faceDim B.body = k)

theorem card_points : B.points.card = 2 ^ k := by
  rw [points, Finset.card_image_of_injective _ B.injective, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

@[simp] theorem mem_points (x : E n) : x ∈ B.points ↔ ∃ s, B.x s = x := by simp [points]

@[simp] theorem mem_sidePoints (i : Fin k) (b : Bool) (x : E n) :
    x ∈ B.sidePoints i b ↔ ∃ s, bit s i = b ∧ B.x s = x := by simp [sidePoints]

theorem sidePoints_subset (i : Fin k) (b : Bool) : B.sidePoints i b ⊆ B.points := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := (B.mem_sidePoints _ _ _).mp hx
  exact (B.mem_points _).mpr ⟨s, rfl⟩

theorem side_subset (i : Fin k) (b : Bool) : B.side i b ⊆ B.body :=
  convexHull_mono (Finset.coe_subset.mpr (B.sidePoints_subset i b))

theorem mem_body (s : Label k) : B.x s ∈ B.body :=
  subset_convexHull ℝ _ ((B.mem_points _).mpr ⟨s, rfl⟩)

variable {B}

theorem IsBoundary.points_subset (h : B.IsBoundary P) : B.points ⊆ P.vertices := by
  intro x hx
  obtain ⟨s, rfl⟩ := (B.mem_points x).mp hx
  exact h.vertices s

theorem IsBoundary.vertex_mem_body (h : B.IsBoundary P) {x : E n} (hx : x ∈ P.vertices) :
    x ∈ B.body ↔ ∃ s, B.x s = x := by
  rw [← B.mem_points]
  have he := vertices_filter_convexHull_subset P _ h.points_subset
  exact ⟨fun hm => he ▸ Finset.mem_filter.mpr ⟨hx, hm⟩,
    fun hm => subset_convexHull ℝ _ hm⟩

theorem IsBoundary.vertex_mem_side (h : B.IsBoundary P) (i : Fin k) (b : Bool)
    {x : E n} (hx : x ∈ P.vertices) :
    x ∈ B.side i b ↔ ∃ s, bit s i = b ∧ B.x s = x := by
  rw [← B.mem_sidePoints]
  have he := vertices_filter_convexHull_subset P _ ((B.sidePoints_subset i b).trans h.points_subset)
  exact ⟨fun hm => he ▸ Finset.mem_filter.mpr ⟨hx, hm⟩,
    fun hm => subset_convexHull ℝ _ hm⟩

theorem IsBoundary.label_mem_side (h : B.IsBoundary P) (i : Fin k) (b : Bool) (s : Label k) :
    B.x s ∈ B.side i b ↔ bit s i = b := by
  rw [h.vertex_mem_side i b (h.vertices s)]
  exact ⟨fun ⟨t, ht, he⟩ => B.injective he ▸ ht, fun hs => ⟨s, hs, rfl⟩⟩

/-- Build a frame from distinct vertices of the polytope. -/
def ofLabels (x : Label k → VertexType P) (hi : Function.Injective x) : CubeFrame n k :=
  ⟨fun s => (x s).val, fun _ _ h => hi (Subtype.ext h)⟩

theorem boundary_of_vertex_sets (x : Label k → VertexType P) (hi : Function.Injective x)
    (h : ∀ i b, ∃ F, P.IsFace F ∧ faceDim F = k - 1 ∧
      ∀ a : VertexType P, a.val ∈ F ↔ ∃ s, bit s i = b ∧ x s = a) :
    (ofLabels x hi).IsBoundary P := by
  let B := ofLabels x hi
  have he (i : Fin k) (b : Bool) : P.IsFace (B.side i b) ∧ faceDim (B.side i b) = k - 1 := by
    obtain ⟨F, hF, hdF, hm⟩ := h i b
    have hv : B.sidePoints i b = (facePolytope P hF).vertices := by
      ext z
      rw [B.mem_sidePoints]
      change _ ↔ z ∈ P.vertices.filter (fun a => a ∈ F)
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(x s).property, (hm (x s)).mpr ⟨s, hs, rfl⟩⟩
      · rintro ⟨hz, hzF⟩
        obtain ⟨s, hs, hsz⟩ := (hm ⟨z, hz⟩).mp hzF
        exact ⟨s, hs, congrArg Subtype.val hsz⟩
    have hside : B.side i b = F := by
      unfold side
      rw [hv]
      exact facePolytope_toSet P hF
    rw [hside]
    exact ⟨hF, hdF⟩
  exact ⟨fun s => (x s).property, fun i b => (he i b).1, fun i b => (he i b).2⟩

theorem boundary_of_assembly {L U : (i : Fin k) → Tile (polytopeGraph P) i}
    {x : Label k → VertexType P} (ha : Assembly L U x)
    (hi : Function.Injective x) (hL : ∀ i, GeometricTile P (L i))
    (hU : ∀ i, GeometricTile P (U i)) : (ofLabels x hi).IsBoundary P := by
  apply boundary_of_vertex_sets
  intro i b
  cases b with
  | false =>
    obtain ⟨F, hf, hd, hm⟩ := hL i
    refine ⟨F, hf, hd, ?_⟩
    intro a
    rw [hm]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.erase i, by simp, (ha.lower _ i (Finset.notMem_erase _ _)).trans ((L i).erase s)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (ha.lower _ i ((bit_false _ _).mp hs)).symm⟩
  | true =>
    obtain ⟨F, hf, hd, hm⟩ := hU i
    refine ⟨F, hf, hd, ?_⟩
    intro a
    rw [hm]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨insert i s, by simp,
        (ha.upper _ i (Finset.mem_insert_self _ _)).trans ((U i).insert_self s)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (ha.upper _ i ((bit_true _ _).mp hs)).symm⟩

end CubeFrame
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
