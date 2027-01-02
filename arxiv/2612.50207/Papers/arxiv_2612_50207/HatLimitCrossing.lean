/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatSpectralWeakTests
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Strict crossing of the limiting Schur edge equation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set

theorem hatDen_pos {t H u s : ℝ} (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hs : s ≤ H) : 0 < 1+u*(t-s/t) := by
  have hb := (lt_div_iff₀ (sub_pos.mpr hH)).mp hu.2
  have hj := mul_le_mul_of_nonneg_left (sub_le_sub_right hs (t^2)) hu.1.le
  have he : 1+u*(t-s/t) = (t-u*(s-t^2))/t := by field_simp [ht.ne']; ring
  rw [he]
  exact div_pos (sub_pos.mpr (hj.trans_lt hb)) ht

theorem hatKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {t H u : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) :
    Integrable (fun s ↦ (u*(t-s/t)/(1+u*(t-s/t)))^2) μ := by
  let r (s : ℝ) := t-s/t
  have hr : Continuous r := continuous_const.sub (continuous_id.div_const t)
  have hq : ContinuousOn (fun s ↦ u*r s/(1+u*r s)) (Icc 0 H) := (continuous_const.mul hr).continuousOn.div
    (continuous_const.add (continuous_const.mul hr)).continuousOn
    (fun s (hs : s ∈ Icc 0 H) ↦ (hatDen_pos ht hH hu hs.2).ne')
  have hh := (hq.pow 2).integrableOn_compact (μ := μ) isCompact_Icc
  rw [show ((fun s ↦ u*r s/(1+u*r s)) ^ 2 : ℝ → ℝ) =
      (fun s ↦ (u*(t-s/t)/(1+u*(t-s/t)))^2) by ext s; simp only [Pi.pow_apply,r]] at hh
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] using hh

/-- The two rational functions differ by a positive multiplicative factor.
The upper bound r ≤ t controls this factor for every sign of r. -/
theorem hatKernel_scale {v w t r : ℝ} (hv : 0 < v) (hvw : v < w) (ht : 0 < t)
    (hrt : r ≤ t) (hdv : 0 < 1+v*r) (hdw : 0 < 1+w*r) :
    (v*r/(1+v*r))^2 ≤ (v*(1+w*t)/(w*(1+v*t)))^2 * (w*r/(1+w*r))^2 := by
  let a := v*(1+w*r)/(w*(1+v*r))
  let c := v*(1+w*t)/(w*(1+v*t))
  have hw := hv.trans hvw
  have hvt : 0 < 1+v*t := by positivity
  have h₁ : 0 ≤ a := (div_pos (mul_pos hv hdw) (mul_pos hw hdv)).le
  have h₂ : a ≤ c := by
    apply (div_le_div_iff₀ (mul_pos hw hdv) (mul_pos hw hvt)).mpr
    nlinarith only [mul_nonneg (mul_nonneg hv.le hw.le)
      (mul_nonneg (sub_nonneg.mpr hvw.le) (sub_nonneg.mpr hrt))]
  have hratio : v*r/(1+v*r) = a*(w*r/(1+w*r)) := by
    dsimp [a]
    field_simp [hw.ne',hdv.ne',hdw.ne']
    exact (eq_div_iff (show 1+r*w ≠ 0 by simpa only [mul_comm r w] using hdw.ne')).mpr rfl
  rw [hratio,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₂ 2) (sq_nonneg _)

theorem hatLimitEquation_scale (μ : Measure ℝ) [IsFiniteMeasure μ] {H t v w : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H) (hv : 0 < v)
    (hvw : v < w) (hw : w < t/(H-t^2)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ hatLimitEquation μ t v ≤ c * hatLimitEquation μ t w := by
  let c := v*(1+w*t)/(w*(1+v*t))
  have hw₀ := hv.trans hvw
  have hden : 0 < w*(1+v*t) := by positivity
  have hc : 0 < c := div_pos (mul_pos hv (by positivity)) hden
  have hc₁ : c < 1 := by
    apply (div_lt_one hden).mpr
    linarith only [hvw]
  refine ⟨c^2,sq_nonneg _,by nlinarith only [mul_pos (sub_pos.mpr hc₁) (add_pos hc one_pos)],?_⟩
  have hI := hatKernel_integrable μ hμ ht hH ⟨hv,hvw.trans hw⟩
  have hJ := hatKernel_integrable μ hμ ht hH ⟨hw₀,hw⟩
  unfold hatLimitEquation
  rw [← integral_const_mul]
  apply integral_mono_ae hI (hJ.const_mul (c^2))
  filter_upwards [hμ] with s hs
  exact hatKernel_scale hv hvw ht (sub_le_self _ (div_nonneg hs.1 ht.le))
    (hatDen_pos ht hH ⟨hv,hvw.trans hw⟩ hs.2) (hatDen_pos ht hH ⟨hw₀,hw⟩ hs.2)

/-- At every positive interior solution, the limiting equation has values strictly
below the target to the left and strictly above it to the right. -/
theorem hatLimitEquation_crossing (μ : Measure ℝ) [IsFiniteMeasure μ] {t H γ u : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H) (hγ : 0 < γ)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hroot : hatLimitEquation μ t u = γ) :
    (∀ v ∈ Ioo 0 u, hatLimitEquation μ t v < γ) ∧
      ∀ v ∈ Ioo u (t/(H-t^2)), γ < hatLimitEquation μ t v := by
  constructor
  · intro v hv
    obtain ⟨c,_,hc,h⟩ := hatLimitEquation_scale μ hμ ht hH hv.1 hv.2 hu.2
    rw [hroot] at h
    exact h.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc hγ)
  · intro v hv
    obtain ⟨c,hc₀,hc,h⟩ := hatLimitEquation_scale μ hμ ht hH hu.1 hv.1 hv.2
    rw [hroot] at h
    have hpos : 0 < hatLimitEquation μ t v := by
      by_contra! hnon
      exact hγ.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hc₀ hnon))
    exact h.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc hpos)

end Papers.arxiv_2612_50207
