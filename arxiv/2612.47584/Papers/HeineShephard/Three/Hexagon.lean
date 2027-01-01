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

public import Papers.HeineShephard.PlanarRealization.StripRectangle
public import Papers.HeineShephard.Three.Box

/-!
# The hexagon and the ordering condition in §3.2

Taking centered segments translates the bodies in Figure 1. The determinant
of each pair of generators has absolute value one. Their half sum gives the
last row of the Gram certificate, including both plateaux on each chain.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Planar.Hexagon

open Finset Matrix MeasureTheory
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarMixedForm

/-- Segment generators in the order of the three slopes in Figure 1. -/
def edge : Fin 3 → Point := ![(1, 0), (2, 1), (1, 1)]

/-- The centrally translated hexagon of Figure 1. -/
def body : PlanarBody := (1/2 : ℝ) • ∑ i, segmentBody (edge i)

/-- Three fixed segments followed by the hexagon. -/
def bodies : Tuple 4 :=
  ![segmentBody (edge 0), segmentBody (edge 1), segmentBody (edge 2), body]

/-- The three segment areas vanish. All mixed areas between distinct
bodies are 1/2, and the area of the hexagon is 3/4. -/
def matrix : Mat 4 := Matrix.of fun i j =>
  if i = j then (if i = 3 then 3/4 else 0) else 1/2

private theorem segment_value (i j : Fin 3) :
    mixedArea volume (segmentBody (edge i)) (segmentBody (edge j)) =
      if i = j then 0 else 1/2 := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [mixedArea_segments]
  fin_cases i <;> fin_cases j <;> norm_num [edge, determinant]

private theorem body_value (i : Fin 3) :
    mixedArea volume (segmentBody (edge i)) body = 1/2 := by
  rw [body, mixedArea_smul_right _ _ _ (by norm_num), mixedArea_sum_right]
  fin_cases i <;> norm_num [Fin.sum_univ_three, segment_value]

private theorem body_self : mixedArea volume body body = 3/4 := by
  have h (A : PlanarBody) :
      mixedArea volume body A = (1/2) * ∑ i, mixedArea volume (segmentBody (edge i)) A := by
    rw [body, mixedArea_smul_left _ _ _ (by norm_num), mixedArea_sum_left]
  rw [h]
  norm_num [Fin.sum_univ_three, body_value]

/-- The numerical mixed-area matrix on p. 10, including its diagonal. -/
theorem mixed_matrix : mixedMatrix bodies = matrix := by
  have h (i) : mixedArea volume body (segmentBody (edge i)) = 1/2 :=
    (mixedArea_symm _ _ _).trans (body_value i)
  ext i j
  rw [mixedMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [bodies, matrix, segment_value, body_value, body_self, h]

/-- Prescribing only the three mixed areas against the segments forces the
area of any fourth body to be at most that of the hexagon. -/
theorem area_maximum (L : PlanarBody)
    (hL : ∀ i, mixedArea volume (segmentBody (edge i)) L = 1 / 2) :
    volume.real (L : Set Point) ≤ volume.real (body : Set Point) ∧
    volume.real (body : Set Point) = 3/4 := by
  have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  rw [← mixedArea_diagonal volume hdim, ← mixedArea_diagonal volume hdim, body_self]
  have h : mixedArea volume body L = 3/4 := by
    rw [body, mixedArea_smul_left _ _ _ (by norm_num), mixedArea_sum_left]
    norm_num [Fin.sum_univ_three, hL]
  have hg := mixedMatrix_gram ![body, L] (by decide)
  have he := hg.indexOne.minor hg.symm hg.nonnegative 0 1
  norm_num [mixedMatrix_apply, body_self, h] at he
  exact ⟨by linarith, rfl⟩

/-- The columns of (3.6), including the factor 1/2. -/
def column : Fin 4 → Vec 4 := ![
  ![1/2, -1, -1/2, -1/2],
  ![1/2, 1, -1/2, 1/2],
  ![-1/2, -1, 1/2, -1/2],
  ![-1/2, 1, 1/2, 1/2]]

/-- Equation (3.6) yields two ordered blocks, both of size two. -/
theorem ordered : PositiveGram (mixedMatrix bodies) 4 := by
  rw [mixed_matrix]
  refine ⟨2, ![1, 2, 1, 2], fun _ => 1/2, column, 0, ?_, ?_, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · exact fun _ => by norm_num
  · norm_num [Fin.sum_univ_four]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [column]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
    all_goals intro k; fin_cases k <;> norm_num [column]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [matrix, column, Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [column, Fin.sum_univ_four]

/-- The values at the two gaps on each chain recovered from the last row
of (3.6) by the inverse Gram transformation. -/
theorem plateaux :
    (fun k => ((2 : ℝ) + column k 3 / (1/2)) / 2) = ![1/2, 3/2, 1/2, 3/2] := by
  funext k
  fin_cases k <;> norm_num [column]

/-- The second matrix in §3.2 changes only the area of the fourth body. -/
theorem zero_last_area (i j : Fin 4) :
    heineMatrix (1/2) i j = if i = 3 ∧ j = 3 then 0 else matrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [heineMatrix, matrix]

/-- The four columns for the unordered example on p. 10. -/
def unorderedColumn (k i : Fin 4) : ℝ :=
  if i = k then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2

/-- All four weights in the example are 1/2 and the mean multiplier is 1/2.
No pair of normalized columns is comparable, and no other ordered
factorization, with any number of positive columns, could realize the matrix. -/
theorem ordering_necessary :
    let B := heineMatrix (1/2)
    let m : Vec 4 := fun _ => Real.sqrt 2
    let h : Vec 4 := fun _ => 1/2
    let v := unorderedColumn
    BoundedGram B m h v ∧
    (∀ i, (∑ k, h k * v k i) = (1/2) * m i) ∧
    (∀ k l, k ≠ l → ¬∀ i, v k i / h k ≤ v l i / h l) ∧
    ¬IsMixedArea B ∧ ¬∃ k, PositiveGram B k := by
  dsimp only
  have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  refine ⟨⟨fun _ => hp.le, fun _ => by norm_num, by norm_num [Fin.sum_univ_four],
    ?_, ?_⟩, ?_, ?_, heine_unrealizable, ?_⟩
  · intro k i
    unfold unorderedColumn
    split <;> constructor <;> linarith
  · intro i j
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fin_cases i <;> fin_cases j <;>
      norm_num [heineMatrix, unorderedColumn, Fin.sum_univ_four] <;> nlinarith only [hs]
  · intro i
    fin_cases i <;> norm_num [unorderedColumn, Fin.sum_univ_four] <;> ring
  · intro k l hkl hle
    have h := hle l
    simp only [unorderedColumn, ite_eq_right hkl.symm, ↓reduceIte] at h
    linarith
  · rintro ⟨k, hk⟩
    obtain ⟨K, hK, _, _⟩ := hk.polygon
    exact heine_unrealizable ⟨K, hK⟩

end Papers.HeineShephard.Planar.Hexagon

end

end
