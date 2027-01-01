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
Adapted from SolarYs431/lean-eval-platonic-classification,
original module Submission.SecondaFaccetta.
Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.
Source provenance and adaptation details: THIRD_PARTY.md.
-/

public import Papers.arxiv_2612_40165.Geometry.SecondIntermediateFace
public import Papers.arxiv_2612_40165.Geometry.SecondEdge

@[expose] public section

namespace Papers.arxiv_2612_40165

namespace PolytopeGeometry

open ConvexPolytope

/-- An edge on a facet of a three-dimensional polytope belongs to a second
facet. Apply the relative diamond theorem to the edge and the top face. -/
theorem seconda_faccetta (P : ConvexPolytope 3) (hfull : P.IsFullDim)
    {δ : Set (E 3)} (hδ : P.IsFace δ) (hdδ : faceDim δ = 1)
    {A : Set (E 3)} (hA : P.IsFace A) (hdA : faceDim A = 2) (hδA : δ ⊆ A) :
    ∃ A' : Set (E 3), P.IsFace A' ∧ faceDim A' = 2 ∧ δ ⊆ A' ∧ A' ≠ A := by
  have ht : faceDim P.toSet = 3 := hfull
  have h₁ : δ ⊂ A := hδA.ssubset_of_ne fun h =>
    (by omega : faceDim δ ≠ faceDim A) (congrArg faceDim h)
  have h₂ : A ⊂ P.toSet := hA.1.isExtreme.subset.ssubset_of_ne fun h =>
    (by omega : faceDim A ≠ faceDim P.toSet) (congrArg faceDim h)
  obtain ⟨B, hB, hδB, hBt, hne⟩ :=
    secondo_intermedio P hδ (toSet_isFace P) (by omega) hA h₁ h₂
  have hlo := faceDim_lt_of_ssubset P hδ hB hδB
  have hhi := faceDim_lt_of_ssubset P hB (toSet_isFace P) hBt
  exact ⟨B, hB, by omega, hδB.le, hne⟩

end PolytopeGeometry

end Papers.arxiv_2612_40165
