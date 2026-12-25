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

public import Papers.arxiv_2612_40165.Equality.RefinedEdge

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Lemma 4.1 for a single saturated colouring

Equality of the asymmetric count suffices. The two vertex-figure
equalities are obtained at white vertices before the balance argument.
For the global graph statements we can then use the equality of the
class sizes to treat the two colours uniformly.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite Cubical.Four

variable {n : ℕ} {P : ConvexPolytope n} {c : (polytopeGraph P).Coloring Bool}

theorem IsCubical.sharp_white_figure (hc : IsCubical P) (hd : 4 ≤ P.dim)
    {p : White c → Fin P.dim → ℝ}
    (hs : SharpSystem (cubicalFacetCover P hc (by omega) c) P.dim p)
    (w : White c) (D : DatiFetta P w.val.val) :
    D.politopo.dim * D.politopo.vertices.card =
      faceNumber D.politopo 1 + (D.politopo.dim + 1).choose 2 ∧
    dimOn c p ((polytopeGraph P).neighborFinset w.val) = 1 + P.dim.choose 2 := by
  have he := hc.first_neighborhood hd hs w
  refine ⟨?_, he.2.1⟩
  have hdim := D.politopo_dim_add_one (by omega)
  rw [D.vertices_card_eq_degree, D.faceNumber_eq_incidentFaceNumber, hdim,
    show D.politopo.dim = P.dim - 1 by omega]
  exact he.1

theorem SharpColour.edge (h : SharpColour P c) (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    SharpEdge P := by
  have hv : Fintype.card (Black c) + Fintype.card (White c) = P.vertices.card := by
    simpa only [VertexType, Fintype.card_coe] using card_vertices c
  have he := h.balanced hc hd
  have hp : (2 : ℕ) ^ P.dim = 2 * 2 ^ (P.dim - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  unfold SharpEdge
  unfold SharpColour at h
  rw [← hv, hp, he, Nat.mul_add, Nat.add_mul]
  rw [he] at h
  omega

theorem SharpColour.graph (h : SharpColour P c) (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    PairBound (polytopeGraph P) ∧
    ∀ w z a b : VertexType P, w ≠ z → a ≠ b →
      (polytopeGraph P).Adj w a → (polytopeGraph P).Adj z a →
      (polytopeGraph P).Adj w b → (polytopeGraph P).Adj z b →
      ∃ F : IncidentFaceType P w 2, faceVertices P F.val.val = {w, a, b, z} := by
  have hs := h.edge hc hd
  exact ⟨hs.pair_bound hc hd, fun _ _ _ _ => hs.four_cycle hc hd⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
