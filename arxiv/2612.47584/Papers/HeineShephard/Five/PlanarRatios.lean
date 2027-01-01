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

public import Papers.HeineShephard.Five.PlanarCoordinates
public import Papers.HeineShephard.VolumePolynomial.PlanarNormalization

/-!
# The three width ratios near the reference cubic

The diagonal change of frame normalizes one width along each axis.
Three pairs of coefficients now control the remaining widths, including
an explicit lower bound on each denominator.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.PlanarInteraction VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner

variable {A B C : ConvexBody Plane} {J η u b : ℝ}

private theorem rescale_entries (A B C : ConvexBody Plane) (J : ℝ)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    entries (normalizeA x y A) (normalizeB y z B) (normalizeC x z C) (J * x * y * z) =
      entries A B C J := by
  have h₁ := inv_pos.mpr hx
  have h₂ := inv_pos.mpr hy
  have h₃ := inv_pos.mpr hz
  funext i
  fin_cases i <;>
    simp only [entries, normalizeA, normalizeB, normalizeC, width_map_diagonal,
      height_map_diagonal, area_mapBody, diagonalLinear_det, triple_diagonal,
      abs_of_pos h₁, abs_of_pos h₂, abs_of_pos h₃, abs_mul] <;>
    simp <;> field_simp

/-- Normalize three widths by diagonal maps and retain the full coefficient vector. -/
theorem normalize_entries (hp : ∀ i, 0 < entries A B C J i) (hj : 0 < J) :
    ∃ (f g k : Plane →L[ℝ] Plane) (J' : ℝ), 0 < J' ∧ width (mapBody g B) = 1 ∧
      width (mapBody k C) = 1 ∧ height (mapBody k C) = 1 ∧
      entries (mapBody f A) (mapBody g B) (mapBody k C) J' = entries A B C J := by
  have he {t x : ℝ} (hx : 0 ≤ x) (ht : 0 < t * x) : 0 < x :=
    lt_of_le_of_ne hx (fun e => by rw [← e, mul_zero] at ht; exact ht.false)
  have hx : 0 < width C := he measureReal_nonneg (hp 3)
  have hy : 0 < width B := he measureReal_nonneg (hp 5)
  have hz : 0 < height C := he measureReal_nonneg (hp 1)
  refine ⟨diagonalLinear (width C)⁻¹ (width B)⁻¹, diagonalLinear (width B)⁻¹ (height C)⁻¹,
    diagonalLinear (width C)⁻¹ (height C)⁻¹, J * width C * width B * height C,
    by positivity, ?_, ?_, ?_, ?_⟩
  · rw [width_map_diagonal, abs_of_pos (inv_pos.mpr hy), inv_mul_cancel₀ hy.ne']
  · rw [width_map_diagonal, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  · rw [height_map_diagonal, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  · exact rescale_entries A B C J hx hy hz

theorem unit_maps (h : SevenClose (entries A B C J) u b η) (hj : 0 < J)
    (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100) :
    ∃ (f g k : Plane →L[ℝ] Plane) (J : ℝ), 0 < J ∧ width (mapBody g B) = 1 ∧
      width (mapBody k C) = 1 ∧ height (mapBody k C) = 1 ∧
      SevenClose (entries (mapBody f A) (mapBody g B) (mapBody k C) J) u b η := by
  have hp (i : Fin 7) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3)
    (h.positive hu hb hs i)
  obtain ⟨f, g, k, r, hr, hw, hx, hy, hv⟩ := normalize_entries hp hj
  exact ⟨f, g, k, r, hr, hw, hx, hy, hv.symm ▸ h⟩

theorem unit_entries (h : SevenClose (entries A B C J) u b η) (hj : 0 < J)
    (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100) :
    ∃ (A B C : ConvexBody Plane) (J : ℝ), 0 < J ∧ width B = 1 ∧ width C = 1 ∧
      height C = 1 ∧ SevenClose (entries A B C J) u b η := by
  obtain ⟨f, g, k, r, hr, hw, hx, hy, hv⟩ := unit_maps h hj hu hb hs
  exact ⟨_, _, _, r, hr, hw, hx, hy, hv⟩

/-- Results of measuring the areas and widths at a common volume scale. -/
structure NearBox (A B C : ConvexBody Plane) (u b η T : ℝ) : Prop where
  pos : 0 < T
  unitB : width B = 1
  unitC : width C = 1
  unitH : height C = 1
  x : |width A - 1| ≤ 9 * η
  y : |height A - 2| ≤ 9 * η
  z : |height B - 1| ≤ 9 * η
  areaA : |volume.real (A : Set Plane) - u * T| ≤ 6 * η
  areaB : |volume.real (B : Set Plane) - b * T| ≤ 6 * η
  areaC : |volume.real (C : Set Plane) - b * T| ≤ 6 * η
  mixed : |6 * triple A B C - 3 * T| ≤ 6 * η

private theorem ratio_bound {q a x t : ℝ} (hq : 1 / 3 ≤ q) (hs : 0 ≤ t) (ht : t ≤ 2)
    (ha : |q - a| ≤ η) (hx : |q * x - a * t| ≤ η) :
    |x - t| ≤ 9 * η := by
  have h : q * |x - t| ≤ 3 * η := by
    rw [← abs_of_pos (show 0 < q by linarith), ← abs_mul, abs_le]
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hs
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hs
    have h₃ := mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans ha)
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (x - t))]

theorem near_box (h : SevenClose (entries A B C J) u b η) (hj : 0 < J)
    (hw : width B = 1) (hx : width C = 1) (hy : height C = 1)
    (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100) :
    NearBox A B C u b η J⁻¹ := by
  have h₀ : |J * volume.real (A : Set Plane) * height B - u * 1| ≤ η := by
    simpa [entries] using h 0
  have h₁ : |J * volume.real (A : Set Plane) - u| ≤ η := by
    simpa [entries, hy] using h 1
  have h₂ : |J * volume.real (B : Set Plane) * width A - b * 1| ≤ η := by
    simpa [entries] using h 2
  have h₃ : |J * volume.real (B : Set Plane) - b| ≤ η := by
    simpa [entries, hx] using h 3
  have h₄ : |J * volume.real (C : Set Plane) * height A - b * 2| ≤ η := h 4
  have h₅ : |J * volume.real (C : Set Plane) - b| ≤ η := by
    simpa [entries, hw] using h 5
  have h₆ : |J * (6 * triple A B C) - 3| ≤ η := by
    have he := h 6
    norm_num [entries] at he
    exact he
  have hA : 1 / 3 ≤ J * volume.real (A : Set Plane) := by linarith [(abs_le.mp h₁).1]
  have hB : 1 / 3 ≤ J * volume.real (B : Set Plane) := by linarith [(abs_le.mp h₃).1]
  have hC : 1 / 3 ≤ J * volume.real (C : Set Plane) := by linarith [(abs_le.mp h₅).1]
  have hheight := ratio_bound hA zero_le_one (by norm_num) h₁ h₀
  have ht : J⁻¹ ≤ 6 := by
    have hbound := area_le_width_mul_height B
    rw [hw, one_mul] at hbound
    rw [inv_le_iff_one_le_mul₀ hj]
    nlinarith [mul_le_mul_of_nonneg_left
      (hbound.trans (show height B ≤ 2 by linarith [(abs_le.mp hheight).2])) hj.le]
  have he {a r : ℝ} (hr : |J * a - r| ≤ η) : |a - r * J⁻¹| ≤ 6 * η := by
    rw [show a - r * J⁻¹ = J⁻¹ * (J * a - r) by field_simp,
      abs_mul, abs_of_pos (inv_pos.mpr hj)]
    exact mul_le_mul ht hr (abs_nonneg _) (by norm_num)
  exact ⟨inv_pos.mpr hj, hw, hx, hy, ratio_bound hB zero_le_one (by norm_num) h₃ h₂,
    ratio_bound hC (by norm_num) le_rfl h₅ h₄, hheight, he h₁, he h₃, he h₅, he h₆⟩

theorem exists_near_box (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100)
    (h : PlanarApproximation u b η) :
    ∃ (A B C : ConvexBody Plane) (T : ℝ), NearBox A B C u b η T := by
  obtain ⟨_, _, _, _, hj, he⟩ := approximate_entries hu hb hs h
  obtain ⟨A, B, C, J, hJ, hw, hx, hy, hv⟩ := unit_entries he hj hu hb hs
  exact ⟨A, B, C, J⁻¹, near_box hv hJ hw hx hy hu hb hs⟩

end Comparison

end

end

end Papers.HeineShephard
