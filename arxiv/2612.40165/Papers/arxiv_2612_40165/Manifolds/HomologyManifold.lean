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

public import Papers.arxiv_2612_40165.Manifolds.ManifoldLinks

@[expose] public section

namespace Papers.arxiv_2612_40165

/-! # The homology-manifold extension of the cubical lower bound

For a face of dimension r in a pure m-dimensional cubical complex, the
order complex of its strict cofaces triangulates its normal link. The
closed homology-manifold condition asks that these links have the
homology of spheres of dimension m-r-1 over the chosen field.
-/

noncomputable section
namespace Cubical.PL.CubeComplex
open Cubical.PL.OrderCohomology Cubical.Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V] (K : CubeComplex V)

/-- Finite pure cubical homology manifold without boundary. A facet has
empty normal link by purity, so only positive codimensions occur below. -/
structure IsClosedHomologyManifold (k : Type*) [Field k] (m : ℕ) : Prop where
  /-- Every cell lies in an m-dimensional cell. -/
  pure : ∀ R : K.Cell, ∃ F : K.Facet m, R ≤ F.val
  /-- Every positive-codimension cell has a normal link with the cohomology of a sphere. -/
  link : ∀ R : K.Cell, K.dimension R.val < m →
    OrderCohomology.IsSphere k (K.Cofaces R) (m - K.dimension R.val - 1)

variable {K} {k : Type*} [Field k] {m : ℕ}

theorem IsClosedHomologyManifold.normalIncidence (h : K.IsClosedHomologyManifold k m)
    (hc : (comparableGraph K.Cell).Connected) : K.NormalIncidence m := by
  refine ⟨h.pure, hc, fun R hd => ?_, fun R hd => ?_⟩
  · exact (h.link R (by omega)).preconnected (by omega)
  · have hzero : m - K.dimension R.val - 1 = 0 := by omega
    have hs := h.link R (by omega)
    rw [hzero] at hs
    apply hs.card_of_discrete
    intro a b hab
    obtain ⟨F, hF⟩ := h.pure b.val
    have hmax := (K.dimension_mono _ _ hF).trans_eq F.property
    have ha := K.dimension_lt_of_lt _ _ a.property
    have hb := K.dimension_lt_of_lt _ _ (show a.val < b.val from hab)
    omega

/-- The strengthened edge inequality on every finite connected closed cubical homology
manifold over a field, for each bipartition of its original graph. -/
theorem IsClosedHomologyManifold.strengthened_edge_bound {d : ℕ} (hd : 4 ≤ d)
    (h : K.IsClosedHomologyManifold k (d - 1)) (hc : (comparableGraph K.Cell).Connected)
    (c : K.graph.Coloring Bool) :
    ((d : ℝ) + 1) / 2 * K.faceNumber 0 - 2 ^ (d - 1) + ((d : ℝ) - 1) / 2 *
      |(Fintype.card (Black c) : ℝ) - Fintype.card (White c)| ≤ K.faceNumber 1 :=
  (h.normalIncidence hc).strengthened_edge_bound d hd c

end Cubical.PL.CubeComplex

end
end Papers.arxiv_2612_40165
