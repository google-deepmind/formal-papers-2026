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

/-
Adapted from SolarYs431/lean-eval-platonic-classification, original module Submission.Perno.
Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.
Source provenance and adaptation details: THIRD_PARTY.md.
-/

public import Papers.arxiv_2612_40165.Geometry.Imports
public import Papers.arxiv_2612_40165.Geometry.Definitions
public import Papers.arxiv_2612_40165.Geometry.FinitePerturbation
public import Papers.arxiv_2612_40165.Geometry.ExposedVertices
public import Papers.arxiv_2612_40165.Geometry.FacePolytope

@[expose] public section

namespace Papers.arxiv_2612_40165

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ}

/-- A face omitting a vertex is strictly below the top face. The stronger
step that produces intermediate faces is proved in the interpolation lemma. -/
theorem perno (P : ConvexPolytope n) {f : Set (E n)} (hf : P.IsFace f)
    (hproper : ∃ v ∈ P.vertices, v ∉ f) :
    ∃ f' : Set (E n), P.IsFace f' ∧ f ⊂ f' := by
  obtain ⟨u, hu, huf⟩ := hproper
  have ht : P.IsFace P.toSet := by
    refine ⟨?_, u, subset_convexHull ℝ _ hu⟩
    intro _
    refine ⟨0, ?_⟩
    ext x
    simp
  exact ⟨P.toSet, ht, hf.1.isExtreme.subset, fun h => huf (h (subset_convexHull ℝ _ hu))⟩

end PolytopeGeometry

end Papers.arxiv_2612_40165
