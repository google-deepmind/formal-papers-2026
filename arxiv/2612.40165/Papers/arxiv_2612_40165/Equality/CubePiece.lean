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

public import Papers.arxiv_2612_40165.Equality.NestedCuts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A cube piece

Minimize the number of vertices on one side of a missing facet over all
choices of the boundary, cutting functional and orientation. If that
piece were not a cube, it would itself possess a missing facet, which
lifts to a strictly smaller choice in the original polytope.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- A sharp non-cube can be cut so that one whole piece is a cube. -/
theorem SharpEdge.cube_or_cube_piece (hs : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) :
    CombinatoriallyEquivalent P (standardCube P.dim) ∨
      ∃ (k : ℕ) (B : CubeFrame n k), B.Missing P ∧ ∃ (H : CutPlane n)
        (h : CubeFrame.Section P B H), CombinatoriallyEquivalent h.piece (standardCube P.dim) := by
  rcases hs.cube_or_missing hc hd with he | ⟨k, hk, B, hm⟩
  · exact Or.inl he
  right
  let size (m : ℕ) := ∃ (j : ℕ) (R : CubeFrame n j), R.Missing P ∧
    ∃ (K : CutPlane n) (g : CubeFrame.Section P R K), g.piece.vertices.card = m
  have hex : ∃ m, size m := by
    obtain ⟨H, h⟩ := hm.1.flat_section (by omega) hk
    exact ⟨_, k, B, hm, H, h, rfl⟩
  obtain ⟨j, R, hr, K, g, hg⟩ := Nat.find_spec hex
  refine ⟨j, R, hr, K, g, ?_⟩
  have hj := g.codim
  have he := g.full_dim hr
  have hgs := g.sharp hc hr hd hs
  have hgc := g.cubical hc hr (by omega)
  rcases hgs.cube_or_missing hgc (by omega) with hcube | ⟨l, hl, S, hmS⟩
  · rwa [he] at hcube
  obtain ⟨hS, L, u, hu⟩ := g.shrink hr hd hl hmS
  exact (Nat.find_min hex (hu.trans_eq hg) ⟨l, S, hS, L, u, rfl⟩).elim

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
