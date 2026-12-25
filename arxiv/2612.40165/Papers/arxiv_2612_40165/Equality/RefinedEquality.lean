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

public import Papers.arxiv_2612_40165.Equality.DisplayedBounds
public import Papers.arxiv_2612_40165.Equality.RefinedEdge

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Corollary 4.5 and the refinement in Theorem 5.1

Each statement quantifies over an individual proper colouring. Equality
in one chosen bound suffices. The colour imbalance is the natural-number
distance of the two cardinalities, so the subtracted correction in the
paper is moved to the other side without truncated subtraction.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

variable {n : ℕ} {P : ConvexPolytope n}

/-- Equality in (3.4). -/
theorem IsCubical.refined_edge_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) :
    (P.dim + 1) * P.vertices.card + (P.dim - 1) *
      Nat.dist (Fintype.card (Black c)) (Fintype.card (White c)) =
        2 * faceNumber P 1 + 2 ^ P.dim ↔ IsStackedCubical P :=
  ⟨fun h => (SharpRefined.edge h hc hd).stacked hc hd,
    fun h => SharpEdge.refined (h.edge_equality (by omega)) hc hd c⟩

theorem IsStackedCubical.balanced (hs : IsStackedCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) :
    Fintype.card (Black c) = Fintype.card (White c) :=
  SharpEdge.balanced (hs.edge_equality (by omega)) (hs.isCubical (by omega)) hd c

/-- Equality in the strengthened (5.1), at the single index `i`. -/
theorem IsCubical.refined_face_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ P.dim - 2) :
    (P.dim.choose i + (P.dim - 1).choose (i - 1)) * P.vertices.card +
      (P.dim - 1) * (P.dim - 1).choose (i - 1) *
        Nat.dist (Fintype.card (Black c)) (Fintype.card (White c)) =
      2 ^ i * faceNumber P i + 2 ^ P.dim * (P.dim - 1).choose (i - 1) ↔
      IsStackedCubical P := by
  constructor
  · intro he
    apply (hc.refined_edge_equality_iff_stacked hd c).mp
    apply Cubical.MPW.edge_eq_of_face_eq hi (by omega)
      (hc.strengthened_edge_bound_nat P hd c) (hc.face_mpw_incidence P hd i hi hid)
    rwa [mul_left_comm ((P.dim - 1).choose (i - 1)), ← mul_assoc (P.dim - 1)]
  · intro hs
    rw [hs.balanced hd c, Nat.dist_self, Nat.mul_zero, Nat.add_zero]
    exact hs.face_equality (by omega) i hi hid

/-- Equality in the strengthened (5.2), independently of every lower rank. -/
theorem IsCubical.refined_facet_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) :
    2 * (P.dim - 1) * P.vertices.card + (P.dim - 1) * (P.dim - 2) *
        Nat.dist (Fintype.card (Black c)) (Fintype.card (White c)) =
      2 ^ (P.dim - 1) * faceNumber P (P.dim - 1) + (P.dim - 2) * 2 ^ P.dim ↔
      IsStackedCubical P := by
  constructor
  · intro he
    apply (hc.refined_edge_equality_iff_stacked hd c).mp
    apply Cubical.MPW.edge_eq_of_facet_eq (by omega)
      (hc.strengthened_edge_bound_nat P hd c) (hc.facet_mpw_incidence P hd)
    rwa [mul_left_comm (P.dim - 2) (P.dim - 1), ← mul_assoc (P.dim - 1)]
  · intro hs
    rw [hs.balanced hd c, Nat.dist_self, Nat.mul_zero, Nat.add_zero]
    exact (hc.facet_displayed_equality_iff_stacked hd).mpr hs

end PolytopeGeometry

end Papers.arxiv_2612_40165
