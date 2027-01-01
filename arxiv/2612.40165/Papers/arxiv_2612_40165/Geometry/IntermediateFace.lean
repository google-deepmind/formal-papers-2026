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
original module Submission.FacciaIntermedia.
Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.
Source provenance and adaptation details: THIRD_PARTY.md.
-/

public import Papers.arxiv_2612_40165.Geometry.Imports
public import Papers.arxiv_2612_40165.Geometry.Definitions
public import Papers.arxiv_2612_40165.Geometry.FaceChains
public import Papers.arxiv_2612_40165.Geometry.FacePolytope
public import Papers.arxiv_2612_40165.Geometry.Interpolation
public import Papers.arxiv_2612_40165.Geometry.StrictDimension

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Intermediate faces

If two comparable nonempty faces have dimensions differing by two, work in
the larger face as a polytope in its own right. Interpolation gives an
intermediate face. The second choice is established separately.
-/

open Set

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ}

/-- **LA FACCIA INTERMEDIA**: fra due facce a salto di rango 2 ne esiste
una di rango intermedio. -/
theorem faccia_intermedia (P : ConvexPolytope n) {A B : Set (E n)}
    (hA : P.IsFace A) (hB : P.IsFace B) (hAB : A ⊂ B)
    (hrank : faceDim B = faceDim A + 2) :
    ∃ C : Set (E n), P.IsFace C ∧ A ⊂ C ∧ C ⊂ B ∧
      faceDim C = faceDim A + 1 := by
  classical
  -- si scende nel sotto-politopo della faccia superiore
  set Q : ConvexPolytope n := facePolytope P hB with hQ
  have hQtoSet : Q.toSet = B := facePolytope_toSet P hB
  have hAQ : Q.IsFace A := facePolytope_isFace_of P hB hA hAB.subset
  -- il salto di rango, letto sulla dimensione intrinseca di Q
  have hgap : faceDim A + 2 ≤ Module.finrank ℝ (vectorSpan ℝ Q.toSet) := by
    rw [hQtoSet]
    have hBdim : Module.finrank ℝ (vectorSpan ℝ B) = faceDim A + 2 := hrank
    omega
  -- l'interpolazione dentro Q
  obtain ⟨C, hCQ, hACss, hCne⟩ := interpolazione Q hAQ hgap
  -- risalita a P
  have hCP : P.IsFace C := isFace_of_facePolytope P hB hCQ
  have hCB : C ⊆ B := by
    have h1 := face_subset_toSet Q hCQ
    rwa [hQtoSet] at h1
  have hCssB : C ⊂ B := by
    refine hCB.ssubset_of_ne ?_
    intro hEq
    apply hCne
    rw [hEq, hQtoSet]
  -- la dimensione è esattamente quella intermedia
  have hlo0 := faceDim_lt_of_ssubset P hA hCP hACss
  have hhi0 := faceDim_lt_of_ssubset P hCP hB hCssB
  have hlo : Module.finrank ℝ (vectorSpan ℝ A) <
      Module.finrank ℝ (vectorSpan ℝ C) := hlo0
  have hhi : Module.finrank ℝ (vectorSpan ℝ C) <
      Module.finrank ℝ (vectorSpan ℝ B) := hhi0
  have hBd : Module.finrank ℝ (vectorSpan ℝ B) =
      Module.finrank ℝ (vectorSpan ℝ A) + 2 := hrank
  refine ⟨C, hCP, hACss, hCssB, ?_⟩
  change Module.finrank ℝ (vectorSpan ℝ C) =
    Module.finrank ℝ (vectorSpan ℝ A) + 1
  omega

/-- Forma d'uso sulle bandiere: fra `F.face (i-1)` e `F.face (i+1)` esiste
una faccia intermedia di rango `i` (in particolare la stessa `F.face i`,
ma il teorema dà l'esistenza in forma riutilizzabile per l'adiacenza). -/
theorem faccia_intermedia_di_bandiera (P : ConvexPolytope n) (F : P.Flag)
    {i j : Fin n} (hij : (i : ℕ) + 2 = (j : ℕ)) :
    ∃ C : Set (E n), P.IsFace C ∧ F.face i ⊂ C ∧ C ⊂ F.face j ∧
      faceDim C = faceDim (F.face i) + 1 := by
  have hlt : i < j := by
    rw [Fin.lt_def]
    omega
  refine faccia_intermedia P (F.isFace i) (F.isFace j)
    (F.strict_mono i j hlt) ?_
  rw [F.dim_eq i, F.dim_eq j]
  omega

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
