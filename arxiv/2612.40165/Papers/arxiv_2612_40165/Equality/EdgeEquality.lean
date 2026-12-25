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

public import Papers.arxiv_2612_40165.Equality.StackingEquivalence

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Equality in the cubical edge bound

For dimension at least four, equality forces a cube or a single cube
attached to a strictly smaller sharp cubical polytope. Strong induction
on the vertex count gives stackedness. Dimension three is deliberately
absent from the characterization.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- The reverse implication of Theorem 1.1. -/
theorem SharpEdge.stacked (hs : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) : IsStackedCubical P :=
  (hs.geometrically_stacked hc hd).isStackedCubical

/-- Theorem 1.1, the equality case in the integral normalization. -/
theorem IsCubical.edge_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    (P.dim + 1) * P.vertices.card = 2 * faceNumber P 1 + 2 ^ P.dim ↔ IsStackedCubical P :=
  ⟨fun hs => SharpEdge.stacked hs hc hd, fun hr => hr.edge_equality (by omega)⟩

/-- Theorem 1.1 with the geometric definition of stacking. -/
theorem IsCubical.edge_equality_iff_geometrically_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    (P.dim + 1) * P.vertices.card = 2 * faceNumber P 1 + 2 ^ P.dim ↔
      GeometricallyStacked P :=
  (hc.edge_equality_iff_stacked hd).trans (stacked_iff_geometrically_stacked hd)

end PolytopeGeometry

end Papers.arxiv_2612_40165
