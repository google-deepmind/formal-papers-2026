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

public import Papers.HeineShephard.Five.CubicCoefficients
public import Papers.HeineShephard.Five.SharpMatrix

/-!
# The fixed box in §5.6

For the parameter range under consideration the coefficient sum lies
between zero and twelve. Normalizing the realization supplied by (5.7)
and then restoring this mass places all three bodies in a fixed box.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials VolumePolynomials.SectionFour Approximation CoeffSpace MeasureTheory

private theorem unit_box {c : Coefficients 3 3} (hc : c ∈ Normalized 3 3) :
    ∃ K : Fin 3 → Body 3, Realizes K c ∧ (∀ i, 0 ∈ K i) ∧
      ∀ i, ∀ z ∈ K i, ∀ k, |z k| ≤ 18 := by
  obtain ⟨hsim, K, hK⟩ := mem_normalized.mp hc
  have hh : bodyVolume (∑ i, K i) = 1 := hK.sum_coefficients.symm.trans hsim.2
  have hp : 0 < bodyVolume (∑ i, K i) := by rw [hh]; exact one_pos
  have ha := ((∑ i, K i : Body 3).convex.addHaar_pos_iff_affineSpan_eq_top
    (μ := volume)).mp (ENNReal.toReal_pos_iff.mp hp).1
  obtain ⟨L, hl, h0, _, hw⟩ := realizes_normalized_width (by decide) hK ha
  refine ⟨L, hl, h0, ?_⟩
  intro i z hz k
  have hb : widthSum (L i) ≤ 18 := by
    refine (widthSum_mono (body_le_sum_of_zero_mem L h0 i)).trans ?_
    norm_num at hw
    exact hw hh
  have huv := coordinate_difference_le_widthSum _ hz (h0 i) k
  have hlv := coordinate_difference_le_widthSum _ (h0 i) hz k
  rw [Pi.zero_apply, sub_zero] at huv
  rw [Pi.zero_apply, zero_sub] at hlv
  exact (abs_le.mpr ⟨neg_le.mp hlv, huv⟩).trans hb

/-- A point passing the tests through level s admits a bounded approximate
realization in ordinary coefficients, with no affine dimension restrictions. -/
theorem cubic_box {s : ℕ} (hs : 0 < s) {u b : ℝ}
    (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hb' : b ≤ 1) (hub : u + b ≤ 3)
    (h : cubicPoint u b ∈ matrixLevel 3 3 s) :
    ∃ K : Fin 3 → Body 3, (∀ i, 0 ∈ K i) ∧ (∀ i, ∀ z ∈ K i, ∀ k, |z k| ≤ 54) ∧
      ∀ α, |coefficientMap K α - family 2 u b α| ≤ 5196 / s := by
  obtain ⟨c, hc, hg⟩ := matrixLevel_near (by decide) (by decide) hs h
  norm_num at hg
  obtain ⟨L, hL, h0, hw⟩ := unit_box hc
  let m := ∑ α, family 2 u b α
  have hm : 0 < m := by unfold m; rw [cubic_mass]; linarith only [hu, hb]
  have hm' : m ≤ 12 := by unfold m; rw [cubic_mass]; linarith only [hub, hb']
  let r := m ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have he : r ^ 3 = m := Real.rpow_inv_natCast_pow hm.le (by decide)
  have hr' : r ≤ 3 := le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num)
    (he.le.trans (hm'.trans (by norm_num)))
  refine ⟨fun i => r • L i, fun i => ⟨0, h0 i, smul_zero _⟩, ?_, ?_⟩
  · rintro i _ ⟨z, hz, rfl⟩ k
    change |r * z k| ≤ 54
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul hr' (hw i z hz k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro α
    rw [← (hL.dilate hr).eq_coefficientMap, he, Pi.smul_apply, smul_eq_mul, abs_sub_comm]
    have heq : family 2 u b α - m * c α = m * (cubicPoint u b α - c α) := by
      change family 2 u b α - m * c α = m * (m⁻¹ * family 2 u b α - c α)
      rw [mul_sub, mul_inv_cancel_left₀ hm.ne']
    rw [heq, abs_mul, abs_of_pos hm]
    exact (mul_le_mul hm' ((coordinate_le_gap _ _ _).trans hg)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end Papers.HeineShephard.Comparison

end
