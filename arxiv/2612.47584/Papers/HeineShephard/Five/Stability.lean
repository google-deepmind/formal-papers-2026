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

public import Papers.HeineShephard.Five.EqualAreas

/-!
# Returning to the cubic family

After restoring the mixed coefficient, the new parameters differ
from the originals by at most a constant times the coefficient error.
Every operation is performed on nonempty compact convex bodies.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.PlanarInteraction VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarCorner VolumePolynomials.SectionFour

variable {A B C : ConvexBody Plane} {u b S T δ η : ℝ}

/-- The restored parameters realize the exact, unnormalized cubic. -/
theorem BoxWidths.realizable (hw : BoxWidths A B C)
    (he : volume.real (B : Set Plane) = volume.real (C : Set Plane))
    (ht : 6 * triple A B C = 3 * S) :
    family 2 (volume.real (A : Set Plane) / S) (volume.real (B : Set Plane) / S) ∈
      VolumeLocus 3 3 := by
  have hp := hw.mixed_lower
  have hs : 0 < S := by linarith
  let c := family 2 (volume.real (A : Set Plane) / S) (volume.real (B : Set Plane) / S)
  have h : Realizes (cubicTuple A B C) (S • c) := by
    intro t hn
    rw [evaluate_smul, volumeFunction_cubicTuple, coordinate_volume_formula A B C t hn,
      hw.ax, hw.ay, hw.by', hw.bz, hw.cx, hw.cz, ht, ← he]
    dsimp only [c]
    rw [evaluate_family]
    field_simp
    ring
  have hr := smul_mem_volumeLocus (by decide : 0 < 3)
    (show S • c ∈ VolumeLocus 3 3 from ⟨_, h⟩) (inv_pos.mpr hs).le
  rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at hr

private theorem restore_parameter {a p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3) (hd : 0 ≤ δ)
    (hs : 1 / 24 ≤ S) (he : |3 * S - 3 * T| ≤ 12 * δ)
    (ha : |a - p * T| ≤ δ) : |a / S - p| ≤ 312 * δ := by
  have hs' : 0 < S := by linarith
  rw [div_sub' hs'.ne', abs_div, abs_of_pos hs', div_le_iff₀ hs']
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hp
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hp
  have h₃ := mul_le_mul_of_nonneg_right hp' hd
  have h₄ := mul_le_mul_of_nonneg_right hs hd
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]

theorem AreaBounds.stability (h : AreaBounds A B C u b T δ)
    (hu : 2 ≤ u) (hu' : u ≤ 3) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ u' b', family 2 u' b' ∈ VolumeLocus 3 3 ∧
      |u' - u| ≤ 312 * δ ∧ |b' - b| ≤ 312 * δ := by
  obtain ⟨B', C', hw, he, ha, hz⟩ := h.equalize hu
  let S := 6 * triple A B' C' / 3
  have hS : 6 * triple A B' C' = 3 * S := by unfold S; ring
  have hs : 1 / 24 ≤ S := by linarith [hw.mixed_lower]
  rw [hS] at hz
  have hd := (abs_nonneg _).trans ha
  exact ⟨_, _, hw.realizable he hS,
    restore_parameter (by linarith) hu' hd hs hz h.areaA,
    restore_parameter hb (by linarith) hd hs hz ha⟩

/-- Uniform parameter correction for a nearby planar triple, as in §5.6. -/
theorem planar_stability (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hb' : b ≤ 1) (hs : u + b ≤ 3)
    (he : 0 ≤ η) (hsmall : η ≤ 1 / 1000) (h : PlanarApproximation u b η) :
    ∃ u' b', family 2 u' b' ∈ VolumeLocus 3 3 ∧
      |u' - u| ≤ 58032 * η ∧ |b' - b| ≤ 58032 * η := by
  obtain ⟨_, _, _, _, hv⟩ := area_bounds hu hb he hsmall h
  rw [show 58032 * η = 312 * (186 * η) by ring]
  exact hv.stability hu (by linarith) (by linarith) hb'

end Comparison

end

end

end Papers.HeineShephard
