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

public import Papers.arxiv_2612_40165.Geometry.SimplicialBoundary
public import Papers.arxiv_2612_40165.Geometry.SimplicialVertexFigure

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Every relevant link of a simplicial convex boundary is a minimal cycle

The proof iterates actual hyperplane vertex figures. Their dimensions drop
by one, their facet vertices remain affinely independent, and the precise
boundary-link equality transports the verified circuit property.
-/

attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open Cubical.Simplicial

variable {n : ℕ}

/-- All links of dimension relevant to rigidity in a genuine simplicial
convex polytope are minimal simplicial `𝔽₂` cycles. -/
theorem IsSimplicial.boundary_hasCircuitLinks (P : ConvexPolytope n)
    (hs : IsSimplicial P) : HasCircuitLinks P.dim (boundaryFacets P) := by
  have aux : ∀ d : ℕ, ∀ Q : ConvexPolytope n, Q.dim = d → IsSimplicial Q →
      HasCircuitLinks Q.dim (boundaryFacets Q) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hQdim hQ
      by_cases hd : 3 ≤ d
      · apply HasCircuitLinks.of_vertex_links
          (simplicial_boundary_circuit Q hQ (by omega))
        intro v _hv
        let D : DatiFetta Q v.val :=
          Classical.choice (esiste_datiFetta Q v.property (by
            change 1 ≤ Q.dim
            omega))
        have hdim := D.politopo_dim_add_one (by omega)
        have hSimp := D.isSimplicial_of_simplicial hQ (by omega)
        have hlinks := ih D.politopo.dim (by omega) D.politopo rfl hSimp
        have hmapped := hlinks.mapFamily D.neighborEmbedding
        rw [D.boundary_mapFamily_eq_link hQ (by omega)] at hmapped
        rw [show D.politopo.dim = Q.dim - 1 by omega] at hmapped
        exact hmapped
      · intro a _ha hcard
        omega
  exact aux P.dim P rfl hs

end PolytopeGeometry

end Papers.arxiv_2612_40165
