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

public import Papers.HeineShephard.Three.ProjectionAreas

/-!
# Permuting and scaling four coordinates

Swapping adjacent indices permutes the opposite pairs. A diagonal
change of scale then allows us to prescribe the individual areas in
each pair from their product.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

open PlanarEdges

variable {a b c d e f : ℝ}

/-- Feasibility by the six two-coordinate projections of one body. -/
def Feasible (a b c d e f : ℝ) : Prop := ∃ K : Body 4, HasAreas K a b c d e f

theorem projectionArea_comm (K : Body 4) (i j : Fin 4) :
    projectionArea K i j = projectionArea K j i := by
  have h := PlanarInteraction.realVolume_image_equiv (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    Measure.measurePreserving_swap ((fun x : Space 4 => (x j, x i)) '' (K : Set (Space 4)))
  rw [Set.image_image] at h
  exact h

private def reorder (σ : Fin 4 → Fin 4) : Space 4 →L[ℝ] Space 4 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

private theorem projected_reorder (K : Body 4) (σ : Fin 4 → Fin 4) (i j : Fin 4) :
    projectionArea (mapBody (reorder σ) K) i j = projectionArea K (σ i) (σ j) := by
  rw [projectionArea, coe_mapBody, Set.image_image]
  rfl

theorem swapXY (h : Feasible b a c d f e) : Feasible a b c d e f := by
  obtain ⟨K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨mapBody (reorder ![0, 2, 1, 3]) K, ?_⟩
  simp only [HasAreas, projected_reorder]
  exact ⟨h₂, h₁, h₃, (projectionArea_comm K 2 1).trans h₄, h₆, h₅⟩

theorem swapYZ (h : Feasible a c b e d f) : Feasible a b c d e f := by
  obtain ⟨K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨mapBody (reorder ![0, 1, 3, 2]) K, ?_⟩
  simp only [HasAreas, projected_reorder]
  exact ⟨h₁, h₃, h₂, h₅, h₄, (projectionArea_comm K 3 2).trans h₆⟩

private def scale (r : Fin 4 → ℝ) : Space 4 →L[ℝ] Space 4 :=
  ContinuousLinearMap.pi fun i => r i • ContinuousLinearMap.proj i

private theorem projected_scale (K : Body 4) (r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (i j : Fin 4) :
    projectionArea (mapBody (scale r) K) i j = r i * r j * projectionArea K i j := by
  let L : Space 4 →L[ℝ] Point :=
    (ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j)
  have he : (fun x : Space 4 => (x i, x j)) '' (mapBody (scale r) K : Set (Space 4)) =
      (mapBody (diagonalLinear (r i) (r j)) (mapBody L K) : Set Point) := by
    simp only [coe_mapBody, Set.image_image, diagonalLinear_apply]
    rfl
  rw [projectionArea, he, area_mapBody, diagonalLinear_det,
    abs_of_pos (mul_pos (hr i) (hr j))]
  rfl

private theorem factor (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a * f = b * e) (hf : a * f = c * d) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧ r 0 * r 1 = a ∧ r 0 * r 2 = b ∧
      r 0 * r 3 = c ∧ r 1 * r 2 = d ∧ r 1 * r 3 = e ∧ r 2 * r 3 = f := by
  let t := Real.sqrt (a * b / d)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ^ 2 = a * b / d := Real.sq_sqrt (by positivity)
  refine ⟨![t, a / t, b / t, c / t], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ht
    · exact div_pos ha ht
    · exact div_pos hb ht
    · exact div_pos hc ht
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_div_cancel₀ _ ht.ne', true_and, div_mul_div_comm, ← sq, ht']
  refine ⟨by field_simp, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

/-- The diagonal group acts transitively on positive data with fixed
opposite products, even allowing a common change of scale. -/
theorem rescale {A B C : ℝ} (h : Feasible A B C C B A) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a * f / A ^ 2 = b * e / B ^ 2) (hf : a * f / A ^ 2 = c * d / C ^ 2) :
    Feasible a b c d e f := by
  have h₁ : a / A * (f / A) = b / B * (e / B) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, he]
  have h₂ : a / A * (f / A) = c / C * (d / C) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, hf]
  obtain ⟨r, hr, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩ :=
    factor (by positivity) (by positivity) (by positivity) (by positivity) h₁ h₂
  obtain ⟨K, hₐ, hᵦ, hᵧ, hδ, hε, hζ⟩ := h
  refine ⟨mapBody (scale r) K, ?_⟩
  simp only [HasAreas, projected_scale K r hr, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄,
    hₐ, hᵦ, hᵧ, hδ, hε, hζ, div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne',
    div_mul_cancel₀ _ hC.ne', and_self]

end Papers.HeineShephard.Planar.Coordinate

end
