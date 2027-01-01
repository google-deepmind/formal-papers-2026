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

public import Papers.HeineShephard.Four.LowerInteraction
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoordinates

/-!
# Realising the lower bound in Theorem 4.1

Take equal inputs from the two-axis closure construction. For the third
polygon the optimal scale is the reciprocal aspect ratio. This choice fits
for every `R > 1` and gives a positive constant for each fixed `R`.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open MeasureTheory Set Matrix Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

open PlanarExtrusion PlanarMixedForm PlanarCorner

/-- The factor retained from the interaction loss after dilation. -/
noncomputable def gainFactor (s : ℝ) : ℝ := (1 - s) / (1 + s)

theorem gainFactor_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 0 < gainFactor s :=
  div_pos (sub_pos.mpr hs1) (by positivity)

private theorem attain_scale {Q : ConvexBody Plane} {s : ℝ}
    (hQp : PolytopeGeometry.IsFiniteHull (Q : Set Plane)) (hQw : width Q = 1) (hQh : height Q = 1)
    (hs : 0 < s) (hs1 : s < 1) {η : ℝ}
    (hη : 0 < η) (hdef : 1 - volume.real (Q : Set Plane) = η) :
    ∃ A : ConvexBody Plane, width A = 1 ∧ height A = s ∧
      volume.real (A : Set Plane) = s - s ^ 2 * η ∧
      2 * mixedArea volume A Q = 1 + s - 2 * s * η ∧
      PolytopeGeometry.IsFiniteHull (A : Set Plane) := by
  have ha : s - s ^ 2 * η ≤ s := sub_le_self _ (by positivity)
  have hc : volume.real (Q : Set Plane) < 1 := by linarith
  obtain ⟨A, hAw, hAh, hAa, hAQ, hAp⟩ :=
    optimizer_attains_finiteHull Q hQp hQw hQh hc ha (by
      rw [hdef, sub_sub_cancel, mul_div_cancel_right₀ _ hη.ne', Real.sqrt_sq hs.le]
      exact le_min hs1.le le_rfl)
  rw [hdef, sub_sub_cancel, show s ^ 2 * η * η = (s * η) ^ 2 by ring,
    Real.sqrt_sq (mul_pos hs hη).le] at hAQ
  exact ⟨A, hAw, hAh, hAa, by rw [hAQ, mul_assoc], hAp⟩

private theorem scale_parameters {s η ε : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hη : 0 < η) (hηε : η ≤ ε) (hsmall : ε ≤ 1 / 2) :
    ∃ w b : ℝ, gainFactor s * η ≤ w ∧ 1 - ε ≤ b ∧
      (s + s ^ 2 * w) / b * (1 - ε) = s - s ^ 2 * η ∧
      2 * (1 - ε) * ((1 + s) / (2 * b)) = 1 + s - 2 * s * η := by
  let T := 1 - 2 * s * η / (1 + s)
  have hp : 0 < 1 + s := by positivity
  have ht : 1 - ε ≤ T := by
    refine sub_le_sub_left ((div_le_iff₀ hp).mpr ?_) 1
    nlinarith only [mul_le_mul_of_nonneg_left hηε (show 0 ≤ 2 * s by positivity),
      mul_le_mul_of_nonneg_right hs1.le (hη.le.trans hηε)]
  have he : 0 < 1 - ε := by linarith only [hsmall]
  have hT := he.trans_le ht
  have ht1 : T ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨gainFactor s * η / T, (1 - ε) / T,
    (le_div_iff₀ hT).mpr (mul_le_of_le_one_right (mul_pos (gainFactor_pos hs hs1) hη).le ht1),
    (le_div_iff₀ hT).mpr (mul_le_of_le_one_right he.le ht1), ?_, ?_⟩
  · unfold gainFactor
    field_simp
    unfold T
    field_simp
    ring
  · field_simp
    unfold T
    field_simp

/-- The lower estimate is witnessed by an actual volume polynomial
for every deficit in the indicated interval. -/
theorem lower_increment {s ε : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 2) :
    ∃ w b : ℝ, (3 / 50) * gainFactor s * ε ^ 2 * Real.log (1 / ε) ≤ w ∧
      0 ≤ w ∧ 1 - ε ≤ b ∧
      CubicSlice.coefficients ((s + s ^ 2 * w) / b) s ((1 + s) / (2 * b)) ∈
        VolumeLocus 3 3 := by
  obtain ⟨B, Q, _, hQp, hBw, hBh, hBa, hQ, hQa, hgap⟩ :=
    interaction_near_unit_witness hε hsmall
  let η := 1 - volume.real (Q : Set Plane)
  have hl : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div hε).mpr (by linarith))
  have hη : 0 < η :=
    lt_of_lt_of_le (by positivity : 0 < (3 / 50 : ℝ) * ε ^ 2 * Real.log (1 / ε)) hgap
  obtain ⟨A, hAw, hAh, hAa, hAQ, _⟩ := attain_scale hQp hQ.1 hQ.2.1 hs hs1 hη rfl
  obtain ⟨w, b, hw, hb, ha, hz⟩ :=
    scale_parameters hs hs1 hη (by unfold η; linarith only [hQa] : η ≤ ε) hsmall
  have hc := gainFactor_pos hs hs1
  have himp := mul_le_mul_of_nonneg_left hgap hc.le
  refine ⟨w, b, ?_, (mul_pos hc hη).le.trans hw, hb, ?_⟩
  · unfold η at hw
    linarith only [himp, hw]
  · have he := ha.trans hAa.symm
    have hm := (hQ.2.2 A).trans (hAQ.trans hz.symm)
    let D : NormalizedPlanarData ((s + s ^ 2 * w) / b) s ((1 + s) / (2 * b)) :=
      ⟨A, B, B, 1 - ε, by linarith, hAw, hAh, he.le, hBw, hBh, hBw, hBh, hBa, hBa, hm⟩
    exact normalized_mem_volumeLocus D he.symm

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction
