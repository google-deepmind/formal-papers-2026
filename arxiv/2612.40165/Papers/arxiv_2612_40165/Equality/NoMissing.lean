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

public import Papers.arxiv_2612_40165.Equality.Completion
public import Papers.arxiv_2612_40165.Equality.MissingCount

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# No missing facet implies a full cube boundary

In dimension four Lemma 4.2 forces every vertex to be simple. In
higher dimensions the sparse simplicial links provide the corners.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

theorem NoMissing.simple_four (hno : NoMissing P) (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (v : VertexType P) : (polytopeGraph P).degree v = P.dim := by
  obtain ⟨S, hcard, hS⟩ := h.missing_count_four hc hd v
  have he : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro F hF
    obtain ⟨_, B, hm, _⟩ := hS F hF
    exact hm.2 (hno (by omega) B hm.1)
  rw [he, Finset.card_empty] at hcard
  have hl := dim_le_degree P (by omega) v
  omega

theorem NoMissing.full_boundary (hno : NoMissing P) (h : SharpEdge P)
    (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    ∃ B : CubeFrame n P.dim, B.IsBoundary P := by
  by_cases hd4 : P.dim = 4
  · exact (all_corners_of_simple (by omega) (hno.simple_four h hc hd4)).full_boundary h hc hd
  · exact (hno.all_corners_high h hc (by omega)).full_boundary h hc hd

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
