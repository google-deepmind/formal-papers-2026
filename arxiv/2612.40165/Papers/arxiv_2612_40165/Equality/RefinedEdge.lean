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

public import Papers.arxiv_2612_40165.Equality.Balance
public import Papers.arxiv_2612_40165.EdgeBound.HigherDimensions

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The stronger bound has the same equality cases

The one-sided argument uses just the larger colour class as the vector
side. Balance is obtained before the colours are interchanged.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

variable {n : ℕ} {P : ConvexPolytope n} {c : (polytopeGraph P).Coloring Bool}

/-- Equality in the colour-sensitive edge inequality (3.4), with denominators cleared. -/
def SharpRefined (P : ConvexPolytope n) (c : (polytopeGraph P).Coloring Bool) : Prop :=
  (P.dim + 1) * P.vertices.card + (P.dim - 1) *
    Nat.dist (Fintype.card (Black c)) (Fintype.card (White c)) =
    2 * faceNumber P 1 + 2 ^ P.dim

theorem SharpRefined.larger_colour (h : SharpRefined P c) (hd : 1 ≤ P.dim)
    (hw : Fintype.card (White c) ≤ Fintype.card (Black c)) : SharpColour P c := by
  apply Cubical.Counting.larger_asymmetric_eq hd hw
  rw [card_vertices, Fintype.card_coe]
  unfold SharpRefined at h
  rwa [Nat.dist_eq_sub_of_le_right hw] at h

theorem SharpRefined.swapped (h : SharpRefined P c) : SharpRefined P (swapColoring c) := by
  unfold SharpRefined
  rw [Fintype.card_congr (swappedBlackEquiv c), Fintype.card_congr (swappedWhiteEquiv c),
    Nat.dist_comm]
  exact h

theorem SharpRefined.balance (h : SharpRefined P c) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) : Fintype.card (Black c) = Fintype.card (White c) := by
  rcases le_total (Fintype.card (White c)) (Fintype.card (Black c)) with hw | hb
  · exact (h.larger_colour (by omega) hw).balanced hc hd
  · have hw : Fintype.card (White (swapColoring c)) ≤ Fintype.card (Black (swapColoring c)) := by
      rwa [Fintype.card_congr (swappedBlackEquiv c), Fintype.card_congr (swappedWhiteEquiv c)]
    have he := (h.swapped.larger_colour (by omega) hw).balanced hc hd
    rw [Fintype.card_congr (swappedBlackEquiv c), Fintype.card_congr (swappedWhiteEquiv c)] at he
    exact he.symm

theorem SharpRefined.edge (h : SharpRefined P c) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) : SharpEdge P := by
  have he := h.balance hc hd
  unfold SharpRefined at h
  rwa [he, Nat.dist_self, Nat.mul_zero, Nat.add_zero] at h

theorem SharpEdge.balanced (hs : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (c : (polytopeGraph P).Coloring Bool) :
    Fintype.card (Black c) = Fintype.card (White c) :=
  (hs.colour hc hd c).balanced hc hd

theorem SharpEdge.refined (hs : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (c : (polytopeGraph P).Coloring Bool) : SharpRefined P c := by
  unfold SharpRefined
  rw [hs.balanced hc hd c, Nat.dist_self, Nat.mul_zero, Nat.add_zero]
  exact hs

end PolytopeGeometry

end Papers.arxiv_2612_40165
