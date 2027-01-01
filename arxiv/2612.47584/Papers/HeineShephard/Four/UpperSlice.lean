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

public import Papers.HeineShephard.Four.Deficits
public import Papers.HeineShephard.Four.UpperInteraction
public import Papers.HeineShephard.VolumePolynomial.PlanarNormalization

/-!
# Upper bound in Theorem 4.1

The normalized planar data apply also to the higher-dimensional lift.
The proof only uses a lower bound for the area of the first polygon.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open MeasureTheory Set Matrix Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

open PlanarExtrusion PlanarMixedForm PlanarCorner

/-- Upper bounds for the increment `w = u - R` after interchanging the
last two variables and taking `s = 1 / R`. -/
theorem upper_increment {s ε w b : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hε : 0 < ε) (hsmall : lossFactor s * ε ≤ 1 / 64)
    (hexp : lossFactor s * ε ≤ Real.exp (-1))
    (hw : 0 ≤ w) (hb : 1 - ε ≤ b)
    (D : NormalizedPlanarData ((s + s ^ 2 * w) / b) s ((1 + s) / (2 * b))) :
    w + b ≤ 1 ∧ w ≤ (17408 * (lossFactor s) ^ 2) * ε ^ 2 * Real.log (1 / ε) := by
  have he := le_mul_of_one_le_left hε.le (one_le_lossFactor hs)
  have hbp : 0 < b := by linarith
  let T := D.T / b
  have hT : 0 < T := div_pos D.T_pos hbp
  have hbT : b * T = D.T := mul_div_cancel₀ _ hbp.ne'
  have ha := area_le_width_mul_height D.A
  rw [D.A_width, D.A_height, one_mul] at ha
  have harea : (s + s ^ 2 * w) * T ≤ volume.real (D.A : Set Plane) := by
    rw [show (s + s ^ 2 * w) * T = (s + s ^ 2 * w) / b * D.T by unfold T; ring]
    exact D.A_area
  obtain ⟨Q, hQ, hQa⟩ := exists_interaction_area_ge_max D.B D.C
      D.B_width D.B_height D.C_width D.C_height
  have hη := area_le_width_mul_height Q
  rw [hQ.1, hQ.2.1, one_mul] at hη
  rw [D.B_area, D.C_area, max_self] at hQa
  have hm : 2 * mixedArea volume D.A Q = (1 + s) * T := by
    rw [← hQ.2.2, D.triple_value]
    unfold T
    field_simp
  have hc := mixedArea_corner_inequality D.A Q
  rw [hm, D.A_width, D.A_height, hQ.1, hQ.2.1, one_mul, one_mul, mul_one] at hc
  obtain ⟨hnear, hlin, hwi⟩ := corner_losses hs hs1 hε hsmall hT hb hw
    (sub_nonneg.mpr ha) (sub_le_sub_left harea s)
    (sub_nonneg.mpr hη) (by rw [hbT]; exact sub_le_sub_left hQa _) (by linarith only [hc])
  rw [hbT] at hnear
  have hgap := interaction_near_unit D.B_width D.B_height D.C_width D.C_height hQ
    (hε.trans_le he) hsmall hexp (by rw [D.B_area]; exact hnear) (by rw [D.C_area]; exact hnear)
  exact ⟨hlin, hwi.trans ((mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 2)).trans
    (loss_scale_log hs hε))⟩

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction
