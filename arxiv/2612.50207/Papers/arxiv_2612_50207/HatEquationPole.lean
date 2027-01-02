/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # Divergence of the limiting Schur equation at its first pole -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

private theorem hatPole_kernel_lower {a B : ℝ} (ha : 0 < 1+a) (hb : 1+a ≤ B)
    (hB : B ≤ 1/2) : (1/(2*B))^2 ≤ (a/(1+a))^2 := by
  have hpos := ha.trans_le hb
  have h : 1/(2*B) ≤ -a/(1+a) := by
    apply (div_le_div_iff₀ (by positivity) ha).mpr
    have hmul := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ -a by linarith)
      (show 0 ≤ 2*B by positivity)
    linarith only [hmul,hb]
  simpa only [neg_div, neg_sq] using
    pow_le_pow_left₀ (by positivity : 0 ≤ 1/(2*B)) h 2

/-- A lower mass bound of order `d³` within `d²` of the spectral edge forces
the limiting scalar equation to diverge as its parameter approaches the first pole. -/
theorem hatLimitEquation_tendsto_atTop_of_edgeMass (μ : Measure ℝ) [IsFiniteMeasure μ]
    {t H : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hmass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in 𝓝[>] (0 : ℝ), c*d^3 ≤ μ.real (Ioi (H-d^2))) :
    Tendsto (hatLimitEquation μ t) (𝓝[<] (t/(H-t^2))) atTop := by
  let p := t/(H-t^2)
  let K := 1+p/t
  have hP : 0 < p := div_pos ht (sub_pos.mpr hH)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨c,hc,hm⟩ := hmass
  apply tendsto_atTop.mpr
  intro M
  have hId : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ d in 𝓝[>] (0:ℝ), K*d^2 < 1/2 :=
    (tendsto_const_nhds.mul (hId.pow 2)).eventually_lt_const (by norm_num)
  have hthreshold : 0 < c / (4*K^2*(max M 0+1)) :=
    div_pos hc (mul_pos (by positivity) (by linarith [le_max_right M 0]))
  have hdpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hdB,hdM,hdmass⟩ :=
    (hdpos.and (hsmall.and ((hId.eventually_lt_const hthreshold).and hm))).exists
  change 0 < d at hd
  change d < c/(4*K^2*(max M 0+1)) at hdM
  have hMd : M ≤ c / (4*K^2*d) := by
    have hprod := (lt_div_iff₀ (show 0 < 4*K^2*(max M 0+1) by
      exact mul_pos (by positivity) (by linarith [le_max_right M 0]))).mp hdM
    apply (le_max_left M 0).trans
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hprod, show 0 ≤ 4*K^2*d by positivity]
  have hleft : (1-d^2)*p < p := by nlinarith only [mul_pos (sq_pos_of_pos hd) hP]
  have hid : Tendsto id (𝓝[<] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [hid.eventually_const_lt hleft, hid.eventually_const_lt hP,
    self_mem_nhdsWithin] with u hul hu₀ hu₁
  change (1-d^2)*p < u at hul
  change 0 < u at hu₀
  change u < p at hu₁
  have hfrac := (lt_div_iff₀ hP).mpr hul
  let L := (1/(2*(K*d^2)))^2
  let f := fun s : ℝ ↦ (u*(t-s/t)/(1+u*(t-s/t)))^2
  have hf : Integrable f μ := hatKernel_integrable μ hμ ht hH ⟨hu₀,hu₁⟩
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 H) (hs' : H-d^2 < s) : L ≤ f s := by
    apply hatPole_kernel_lower (hatDen_pos ht hH ⟨hu₀,hu₁⟩ hs.2) _ hdB.le
    have ht₁ : u/t*(H-s) ≤ p/t*d^2 := mul_le_mul
      (div_le_div_of_nonneg_right hu₁.le ht.le) (by linarith) (sub_nonneg.mpr hs.2)
      (div_pos hP ht).le
    have hid' : 1+u*(t-s/t) = 1-u/p + u/t*(H-s) := by
      dsimp [p]
      field_simp [ht.ne', (sub_pos.mpr hH).ne']
      ring
    rw [hid']
    dsimp [K]
    linarith only [hfrac,ht₁]
  calc
    M ≤ c/(4*K^2*d) := hMd
    _ = (c*d^3) * L := by dsimp [L]; field_simp [hd.ne',hK.ne']; ring
    _ ≤ μ.real (Ioi (H-d^2)) * L := mul_le_mul_of_nonneg_right hdmass (sq_nonneg _)
    _ = ∫ _ in Ioi (H-d^2), L ∂μ := by simp [smul_eq_mul]
    _ ≤ ∫ s in Ioi (H-d^2), f s ∂μ := by
      apply setIntegral_mono_ae_restrict (integrable_const _) hf.integrableOn
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hμ] with s hs hs'
      exact hpoint s hs hs'
    _ ≤ hatLimitEquation μ t u :=
      setIntegral_le_integral hf (ae_of_all _ fun s ↦ sq_nonneg _)

end Papers.arxiv_2612_50207
