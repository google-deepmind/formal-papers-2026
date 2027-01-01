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
# Coordinate areas when some projection has area zero

One opposite product vanishes, and the other two must coincide. A
choice of signs therefore gives the Plücker relation. Realize these
signed minors by a matrix with two columns and apply it to a unit
square. Its image can have rank less than two.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Planar.Coordinate

open MeasureTheory Set VolumePolynomials PlanarEdges PlanarInteraction PlanarExtrusion

variable {a b c d e f : ℝ}

private theorem choose_sign (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0)
    (h : RootTriangle a b c d e f) :
    ∃ t : ℝ, |t| = f ∧ a * t + c * d = b * e := by
  have hp : a * f = 0 ∨ b * e = 0 ∨ c * d = 0 := by
    simp only [mul_eq_zero]
    tauto
  obtain ⟨hx, hy, hw⟩ := h
  rcases hp with hp | hp | hp
  · rw [hp, Real.sqrt_zero, zero_add] at hy hw
    refine ⟨f, abs_of_nonneg hf, ?_⟩
    rw [hp, zero_add]
    exact (Real.sqrt_inj (mul_nonneg hc hd) (mul_nonneg hb he)).mp (le_antisymm hw hy)
  · rw [hp, Real.sqrt_zero, zero_add] at hx
    rw [hp, Real.sqrt_zero, add_zero] at hw
    have hu := (Real.sqrt_inj (mul_nonneg ha hf) (mul_nonneg hc hd)).mp (le_antisymm hx hw)
    exact ⟨-f, by rw [abs_neg, abs_of_nonneg hf], by rw [mul_neg, hu, neg_add_cancel, hp]⟩
  · rw [hp, Real.sqrt_zero, add_zero] at hx hy
    refine ⟨f, abs_of_nonneg hf, ?_⟩
    rw [hp, add_zero]
    exact (Real.sqrt_inj (mul_nonneg ha hf) (mul_nonneg hb he)).mp (le_antisymm hx hy)

/-- Reconstruct four rows from their signed two-by-two minors. -/
private theorem minor_rows (h : a * f + c * d = b * e) :
    ∃ A B C D : Point,
      determinant A B = a ∧ determinant A C = b ∧ determinant A D = c ∧
      determinant B C = d ∧ determinant B D = e ∧ determinant C D = f := by
  by_cases hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  · obtain ⟨u, v, w, hu⟩ : ∃ u v w : ℝ, a * u + b * v + c * w = 1 := by
      rcases hn with hn | hn | hn
      · exact ⟨a⁻¹, 0, 0, by simp [hn]⟩
      · exact ⟨0, b⁻¹, 0, by simp [hn]⟩
      · exact ⟨0, 0, c⁻¹, by simp [hn]⟩
    refine ⟨(1, 0), (v * d + w * e, a), (-u * d + w * f, b), (-u * e - v * f, c),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [determinant]
    · simp [determinant]
    · simp [determinant]
    · simp only [determinant]
      linear_combination d * hu - w * h
    · simp only [determinant]
      linear_combination e * hu + v * h
    · simp only [determinant]
      linear_combination f * hu - u * h
  push Not at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  by_cases hd : d = 0
  · refine ⟨0, (e, 0), (f, 0), (0, 1), ?_⟩
    simp [determinant, hd]
  refine ⟨0, (1, 0), (0, d), (-f / d, e), ?_⟩
  simp [determinant]
  field_simp

private def liftRows (v : Fin 4 → Point) : Point →L[ℝ] Space 4 where
  toFun x i := x.1 * (v i).1 + x.2 * (v i).2
  map_add' x y := by
    ext i
    simp
    ring
  map_smul' t x := by
    ext i
    simp
    ring
  cont := by fun_prop

private theorem area_of_rows (v : Fin 4 → Point) (i j : Fin 4) :
    projectionArea (mapBody (liftRows v) unitSquare) i j = |determinant (v i) (v j)| := by
  let x : Point := ((v i).1, (v j).1)
  let y : Point := ((v i).2, (v j).2)
  have he : (fun z : Space 4 => (z i, z j)) ''
      (mapBody (liftRows v) unitSquare : Set (Space 4)) =
      (mapBody (frame x y) unitSquare : Set Point) := by
    rw [coe_mapBody, Set.image_image, coe_mapBody]
    rfl
  rw [projectionArea, he, area_mapBody, unitSquare_area, mul_one, frame_det]
  simp [determinant, x, y, mul_comm]

/-- Sufficiency of the square-root triangle inequalities on the boundary of
the nonnegative orthant, including when all six prescribed areas vanish. -/
theorem zero_case (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0)
    (h : RootTriangle a b c d e f) : ∃ K : Body 4, HasAreas K a b c d e f := by
  obtain ⟨t, ht, hrel⟩ := choose_sign ha hb hc hd he hf hz h
  obtain ⟨A, B, C, D, h₁, h₂, h₃, h₄, h₅, h₆⟩ := minor_rows hrel
  refine ⟨mapBody (liftRows ![A, B, C, D]) unitSquare, ?_⟩
  simp [HasAreas, area_of_rows, h₁, h₂, h₃, h₄, h₅, h₆, ht,
    abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonneg hd, abs_of_nonneg he]

end Papers.HeineShephard.Planar.Coordinate

end
