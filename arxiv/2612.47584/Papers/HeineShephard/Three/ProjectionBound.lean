/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Lorentzian.Signature
public import Papers.HeineShephard.Three.ProjectionDeterminant
public import Papers.HeineShephard.Three.ProjectionSegment

/-!
# Necessity of the coordinate projection inequalities

Place two unit segments and two copies of the given body in the mixed
volume. The two successive coordinate projections recover the area
for the complementary pair. Alexandrov–Fenchel controls the index of
this hollow matrix and hence the sign of its determinant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials

namespace Papers.HeineShephard.Planar.Coordinate

private def entry (K : Body 4) (i j : Fin 4) : ℝ :=
  12 * mixedVolume volume
    (Fin.cons (coordinateSegment i) (Fin.cons (coordinateSegment j) (fun _ : Fin 2 => K)))

private theorem entry_projected (K : Body 4) (i j : Fin 4) :
    entry K i j = 3 * mixedVolume volume
      (Fin.cons (mapBody (omitAxis i) (coordinateSegment j))
        (fun _ : Fin 2 => mapBody (omitAxis i) K)) := by
  rw [entry, show (12 : ℝ) = 3 * 4 by norm_num, mul_assoc]
  have he := mixed_projection i (Fin.cons (coordinateSegment j) (fun _ : Fin 2 => K))
  norm_num at he
  rw [he]
  congr 2
  funext k
  cases k using Fin.cases <;> simp

private theorem entry_zero (K : Body 4) (i : Fin 4) : entry K i i = 0 := by
  rw [entry_projected, omit_same]
  simpa only [Fin.update_cons_zero, mul_zero] using congrArg (fun x : ℝ => 3 * x)
    (mixedVolume_zero_arg volume (Fin.cons (mapBody (omitAxis i) K)
      (fun _ : Fin 2 => mapBody (omitAxis i) K)) 0)

private theorem entry_other (K : Body 4) (i : Fin 4) (j : Fin 3) :
    entry K i (i.succAbove j) =
      projectionArea K (i.succAbove (j.succAbove 0)) (i.succAbove (j.succAbove 1)) := by
  let L : Body 2 := mapBody (omitAxis j) (mapBody (omitAxis i) K)
  rw [entry_projected, omit_other]
  have he := mixed_projection j (fun _ : Fin 2 => mapBody (omitAxis i) K)
  norm_num at he
  rw [he]
  change mixedVolume volume (fun _ : Fin 2 => L) = _
  rw [mixedVolume_diagonal volume (by simp [Space])]
  change bodyVolume L = _
  rw [← volume_toPlane, toPlane]
  simp only [L, coe_mapBody, image_image]
  rfl

/-- All six coordinate areas of one compact convex set in dimension four
satisfy the triangle inequalities on square roots of opposite products. -/
theorem necessary {K : Body 4} {a b c d e f : ℝ} (h : HasAreas K a b c d e f) :
    RootTriangle a b c d e f := by
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply hollow_triangle <;> try exact mul_nonneg measureReal_nonneg measureReal_nonneg
  apply Lorentzian.mixed_index coordinateSegment (fun _ : Fin 2 => K) _ 12 (by norm_num)
  intro i j
  change _ = entry K i j
  symm
  fin_cases i <;> fin_cases j
  · exact entry_zero K 0
  · exact entry_other K 0 0
  · exact entry_other K 0 1
  · exact entry_other K 0 2
  · exact entry_other K 1 0
  · exact entry_zero K 1
  · exact entry_other K 1 1
  · exact entry_other K 1 2
  · exact entry_other K 2 0
  · exact entry_other K 2 1
  · exact entry_zero K 2
  · exact entry_other K 2 2
  · exact entry_other K 3 0
  · exact entry_other K 3 1
  · exact entry_other K 3 2
  · exact entry_zero K 3

end Papers.HeineShephard.Planar.Coordinate

end
end
