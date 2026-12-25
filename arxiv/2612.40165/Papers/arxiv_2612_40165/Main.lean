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

public import Papers.arxiv_2612_40165.Rigidity.DehnWhiteley
public import Papers.arxiv_2612_40165.Rigidity.IndependentParameters
public import Papers.arxiv_2612_40165.EdgeBound.AllDimensions
public import Papers.arxiv_2612_40165.Stacking.SharpnessReal
public import Papers.arxiv_2612_40165.Equality.RefinedEquality
public import Papers.arxiv_2612_40165.Equality.IndependentFacets
public import Papers.arxiv_2612_40165.Equality.SharpFigures
public import Papers.arxiv_2612_40165.Equality.MissingSubcomplex
public import Papers.arxiv_2612_40165.Equality.BlindExamples
public import Papers.arxiv_2612_40165.Manifolds.Parity
public import Papers.arxiv_2612_40165.Manifolds.ManifoldBounds
public import Papers.arxiv_2612_40165.Manifolds.FacetAugmentation
public import Papers.arxiv_2612_40165.ConeSeven.Corollary
public import Papers.arxiv_2612_40165.ConeSeven.ZeroCoordinates

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The lower bound theorem for cubical polytopes

The intrinsic dimension is `P.dim`. Stacking means taking convex unions in the
original realization. For the equivalent face-poset definition in dimensions
at least four, see `PolytopeGeometry.stacked_iff_geometrically_stacked`.
-/

open PolytopeGeometry PolytopeGeometry.ConvexPolytope Cubical.Bipartite

variable {n : ℕ} (P : ConvexPolytope n)

/-- Theorem 1.1, equation (1.1). -/
theorem edge_lower_bound (hc : IsCubical P) (hd : 3 ≤ P.dim) :
    ((P.dim : ℝ) + 1) / 2 * faceNumber P 0 - 2 ^ (P.dim - 1) ≤ faceNumber P 1 :=
  cubical_lower_bound P hc hd

/-- Theorem 1.1, equality. In dimension three equality holds automatically. -/
theorem edge_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    ((P.dim : ℝ) + 1) / 2 * faceNumber P 0 - 2 ^ (P.dim - 1) = faceNumber P 1 ↔
      GeometricallyStacked P := by
  rw [faceNumber_zero]
  exact (hc.edge_real_equality_iff_stacked hd).trans (stacked_iff_geometrically_stacked hd)

/-- Corollaries 3.3 and 4.5, with twice the two sides of (3.4). -/
theorem refined_edge_bound (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) :
    let a := (P.dim + 1) * P.vertices.card + (P.dim - 1) *
      Nat.dist (Fintype.card (Black c)) (Fintype.card (White c))
    let b := 2 * faceNumber P 1 + 2 ^ P.dim
    a ≤ b ∧ (a = b ↔ GeometricallyStacked P) :=
  ⟨hc.strengthened_edge_bound_nat P hd c,
    (hc.refined_edge_equality_iff_stacked hd c).trans (stacked_iff_geometrically_stacked hd)⟩

/-- Theorem 5.1, equation (5.1). A single rank suffices for the equality case. -/
theorem face_lower_bound (hc : IsCubical P) (hd : 3 ≤ P.dim)
    (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ P.dim - 2) :
    let a := (P.dim.choose i + (P.dim - 1).choose (i - 1)) * P.vertices.card
    let b := 2 ^ i * faceNumber P i + 2 ^ P.dim * (P.dim - 1).choose (i - 1)
    a ≤ b ∧ (4 ≤ P.dim → (a = b ↔ GeometricallyStacked P)) :=
  ⟨hc.face_lower_bound_nat P hd i hi hid, fun h =>
    (hc.face_equality_iff_stacked h i hi hid).trans (stacked_iff_geometrically_stacked h)⟩

/-- Theorem 5.1, equation (5.2). No lower-rank equality is required. -/
theorem facet_lower_bound (hc : IsCubical P) (hd : 3 ≤ P.dim) :
    let a := 2 * (P.dim - 1) * P.vertices.card
    let b := 2 ^ (P.dim - 1) * faceNumber P (P.dim - 1) + (P.dim - 2) * 2 ^ P.dim
    a ≤ b ∧ (4 ≤ P.dim → (a = b ↔ GeometricallyStacked P)) :=
  ⟨hc.facet_bound_displayed hd, fun h =>
    (hc.facet_displayed_equality_iff_stacked h).trans (stacked_iff_geometrically_stacked h)⟩

open Cubical.PL Cubical.PL.OrderCohomology

/-- Theorem 5.2. In `FaceBounds d base gain` the effective constant is
`base - gain` in the integers, with the gain moved to the opposite side. -/
theorem manifold_face_bounds {V k : Type*} [Fintype V] [DecidableEq V] [Field k]
    (K : CubeComplex V) {d : ℕ} (hd : 4 ≤ d)
    (h : K.IsClosedHomologyManifold k (d - 1)) (hc : (comparableGraph K.Cell).Connected) :
    K.FaceBounds d (2 ^ d) 0 ∧
    (∀ c : K.graph.Coloring Bool, K.FaceBounds d (2 ^ d) ((d - 1) * K.imbalance c)) ∧
    (¬ Nonempty (K.graph.Coloring Bool) → K.FaceBounds d (2 ^ (d - 1)) 0) :=
  ⟨h.face_bounds hc hd, h.bipartite_face_bounds hc hd, h.nonbipartite_face_bounds hc hd⟩

/-- Corollary 5.3. All added pairs are new edges of one prescribed facet.
Cubicality supplies the colouring. The proof also works for any given colouring. -/
theorem facet_augmentation (hc : IsCubical P) (hd : 4 ≤ P.dim) (f : FacetType P) :
    ∃ (c : (polytopeGraph P).Coloring Bool) (A : Finset (Black c × White c)),
      A.card = 2 ^ (P.dim - 1) - P.dim ∧
      (∀ e ∈ A, e.1.val.val ∈ f.val.val ∧ e.2.val.val ∈ f.val.val ∧
        ¬ (polytopeGraph P).Adj e.1.val e.2.val) ∧ RigidAfter c P.dim A :=
  hc.exists_facet_augmentation P hd f

open Cubical.ConeSeven

/-- Corollary 5.4. The generators are indexed by actual cubical seven-polytopes. -/
theorem closed_cone_seven : cubicalConeSeven = orthant :=
  cubicalConeSeven_eq_orthant

/-- Closing paragraph. Which generators themselves lie on the second coordinate facet? -/
theorem attained_on_second_facet :
    {x ∈ cubicalGeneratorsSeven | x 1 = 0} =
      Set.range (fun t : ℕ => ((64 : ℝ) * t) • axis 0) :=
  attained_second_zero

end Papers.arxiv_2612_40165
