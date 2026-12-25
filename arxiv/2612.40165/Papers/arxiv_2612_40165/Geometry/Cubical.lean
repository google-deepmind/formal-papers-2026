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
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Geometry.FaceOrder
public import Papers.arxiv_2612_40165.Geometry.Hypercube

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Geometric meaning of “cubical”

The standard cube is the convex hull of all sign vectors. A polytope is
cubical when each facet has the ordinary nonempty face poset of a cube.
No lower bound, bipartition, connectivity, or rigidity claim enters this
definition. Rank preservation follows from `faceOrderIso_dimension`.
-/

namespace PolytopeGeometry

open ConvexPolytope

/-- The standard geometric cube in every dimension, including dimension zero. -/
noncomputable def standardCube (d : ℕ) : ConvexPolytope d :=
  ⟨verticiIper d, verticiIper_nonempty d, verticiIper_eq_extremePoints d⟩

@[simp] theorem standardCube_vertices_card (d : ℕ) :
    (standardCube d).vertices.card = 2 ^ d := card_verticiIper d

theorem standardCube_eq_ipercubo (d : ℕ) (hd : 1 ≤ d) :
    standardCube d = ipercubo d hd := rfl

/-- Combinatorial equivalence of finite convex polytopes. -/
def CombinatoriallyEquivalent {n m : ℕ}
    (P : ConvexPolytope n) (Q : ConvexPolytope m) : Prop :=
  Nonempty (FaceType P ≃o FaceType Q)

/-- Every geometric facet is combinatorially a cube of the required dimension. -/
def IsCubical {n : ℕ} (P : ConvexPolytope n) : Prop :=
  ∀ (F : Set (E n)) (hF : P.IsFace F),
    faceDim F + 1 = P.dim →
    CombinatoriallyEquivalent (facePolytope P hF) (standardCube (P.dim - 1))

/-- Each two-dimensional face has exactly four extreme vertices. -/
def HasQuadrilateralTwoFaces {n : ℕ} (P : ConvexPolytope n) : Prop :=
  ∀ (F : Set (E n)) (hF : P.IsFace F), faceDim F = 2 →
    (facePolytope P hF).vertices.card = 4

end PolytopeGeometry

end Papers.arxiv_2612_40165
