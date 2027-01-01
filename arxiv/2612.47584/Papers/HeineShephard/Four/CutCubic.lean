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

public import Papers.HeineShephard.Four.OppositeCuts
public import Papers.HeineShephard.Four.CutEstimates
public import Papers.HeineShephard.Four.Family
public import Papers.HeineShephard.VolumePolynomial.Zonoids

/-!
# From cut polygons to the normalized cubic

For one or two corners the optimal loss identity makes the increment
exactly the missing area divided by the remaining fraction of the
mixed coefficient. A common dilation then realizes (4.1).
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open PlanarInteraction PlanarExtrusion PlanarCorner PlanarEdges OAI.Paper092

/-- Increase over the box after the common dilation. -/
def cutGain (n : ℕ) (R q m : ℝ) : ℝ := firstLoss n R q m / retained n R q m

/-- Coefficient of the four terms contributed by the two cut squares. -/
def cutCoefficient (n : ℕ) (R q m : ℝ) : ℝ := (1 - squareLoss n q m) / retained n R q m

/-- The normalized cubic of the cut polygons for squared amplitude `q`. -/
def cutFamily (n : ℕ) (R q m : ℝ) : Coefficients 3 3 :=
  family R (R + cutGain n R q m) (cutCoefficient n R q m)

variable {n : ℕ} {R a q m ε : ℝ} {A B : ConvexBody Plane}

theorem CutData.realizes (hR : 1 < R) (ha : a ^ 2 = q)
    (h : CutData n R a (cutScale R q) m A B) (ht : 0 < retained n R q m) :
    Realizes (cubicTuple A B B) (retained n R q m • cutFamily n R q m) := by
  have hA := h.areaA
  have hB := h.areaB
  have hD := h.loss
  rw [deficit, h.widthA, h.heightA] at hA
  rw [deficit, h.widthB, h.heightB, ha] at hB
  rw [cornerLoss, h.widthA, h.heightA, h.widthB, h.heightB, ha] at hD
  have h₁ : retained n R q m * (R + cutGain n R q m) = volume.real (A : Set Plane) := by
    rw [cutGain, mul_add, mul_div_cancel₀ _ ht.ne']
    have h' := optimal_loss hR q m n
    unfold firstLoss at *
    linarith
  have h₂ : retained n R q m * cutCoefficient n R q m = volume.real (B : Set Plane) := by
    rw [cutCoefficient, mul_div_cancel₀ _ ht.ne', squareLoss]
    linarith
  have h₃ : retained n R q m * (R + 1) = 6 * triple A B B := by
    rw [retained, sub_mul, div_mul_cancel₀ _ (show R + 1 ≠ 0 by linarith)]
    linarith
  intro t hn
  rw [evaluate_smul, cutFamily, evaluate_family, volumeFunction_cubicTuple,
    coordinate_volume_formula _ _ _ t hn, h.widthA, h.heightA, h.widthB, h.heightB,
    ← h₁, ← h₂, ← h₃]
  ring

theorem CutData.dilation (hR : 1 < R) (ha : a ^ 2 = q)
    (h : CutData n R a (cutScale R q) m A B) (ht : 0 < retained n R q m) :
    ∃ r : ℝ, 0 < r ∧ Realizes (fun i => r • cubicTuple A B B i) (cutFamily n R q m) := by
  have hp := inv_pos.mpr ht
  have hr := Real.rpow_pos_of_pos hp (((3 : ℕ) : ℝ)⁻¹)
  have he := (h.realizes hR ha ht).dilate hr.le
  rw [Real.rpow_inv_natCast_pow hp.le (by decide : (3 : ℕ) ≠ 0),
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at he
  exact ⟨_, hr, he⟩

theorem CutData.zonoids (hR : 1 < R) (ha : a ^ 2 = q)
    (h : CutData n R a (cutScale R q) m A B) (ht : 0 < retained n R q m)
    (hz : A.IsZonoid) (hy : B.IsZonoid) : ZonoidRealizable (cutFamily n R q m) := by
  obtain ⟨r, hr, he⟩ := h.dilation hR ha ht
  refine ⟨_, he, fun i => ConvexBody.IsZonoid.smul_of_nonneg ?_ hr.le⟩
  apply ZonoidRealizable.map_zonoid
  fin_cases i
  · exact ZonoidRealizable.map_zonoid hz embedXY
  · exact ZonoidRealizable.map_zonoid hy embedYZ
  · exact ZonoidRealizable.map_zonoid hy embedXZ

theorem cut_estimates (hn : 2 ≤ n) (hR : 1 < R) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hε : 0 < ε) (hlt : ε < 1) (hsmall : ε * 4 ^ n ≤ 1) :
    0 < retained n R (amplitudeSq n ε m) m ∧
    1 - ε ≤ cutCoefficient n R (amplitudeSq n ε m) m ∧
    ε ^ 2 * n / 96 ≤ cutGain n R (amplitudeSq n ε m) m := by
  obtain ⟨hl, hu⟩ := retained_bounds hn hR hm hε hsmall
  have hpos := (sub_pos.mpr hlt).trans_le hl
  have hs := squareLoss_bound hn hm hε
  refine ⟨hpos, ?_, ?_⟩
  · rw [cutCoefficient, le_div_iff₀ hpos]
    exact (mul_le_of_le_one_right (sub_pos.mpr hlt).le hu).trans (sub_le_sub_left hs _)
  · rw [cutGain, le_div_iff₀ hpos]
    exact (mul_le_of_le_one_right (by positivity) hu).trans (firstLoss_gain hn hR hm hm' hε)

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
