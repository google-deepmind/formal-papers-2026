/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionShiftedEdge
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # The population shifted edge at zero -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set Filter
open scoped Topology

/-- As the level decreases to zero, the first pole forces the critical point to
zero. The term `-γx/u` then dominates the integral, whose integrand is at most t. -/
theorem companionShiftedEdge_tendsto_atBot_zero {γx γy x y : ℝ} (hγx : 0 < γx)
    (hγy : 0 < γy) (hy : 0 < y) :
    Tendsto (companionShiftedEdge γx γy x y) (𝓝[>] (0 : ℝ)) atBot := by
  let H := companionHatEdge γy y
  let μ := companionHatLaw γy y
  have hH : 0 < H := by dsimp [H,companionHatEdge]; positivity
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem γy hγy)
  have hdiv : Tendsto (fun t : ℝ ↦ γx*H/t) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (mul_pos hγx hH)
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlin : Tendsto (fun t : ℝ ↦ t*(x + μ.real univ + γx)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const (x + μ.real univ + γx)
  apply tendsto_atBot.mpr
  intro B
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hH), hlin.eventually_lt_const zero_lt_one,
    hdiv.eventually_ge_atTop (1-B)] with t ht hsmall hlarge
  have htop := (Real.lt_sqrt ht.1.le).mp ht.2
  let u := companionSchurCriticalPoint γx γy y t
  obtain ⟨hu,_⟩ : u ∈ Ioo 0 (t/(H-t^2)) ∧ hatLimitEquation μ t u = γx :=
    companionSchurCriticalPoint_spec hγx hγy hy ht.1 htop
  have hfrac : γx*(H-t^2)/t ≤ γx/u := by
    apply (div_le_div_iff₀ ht.1 hu.1).mpr
    nlinarith only [mul_le_mul_of_nonneg_left
      ((lt_div_iff₀ (sub_pos.mpr htop)).mp hu.2).le hγx.le]
  have hint : (∫ s, (t-s/t)/(1+u*(t-s/t)) ∂μ) ≤ μ.real univ * t := by
    rw [← smul_eq_mul, ← integral_const]
    apply integral_mono_ae (hatMapKernel_integrable μ hs ht.1 htop hu) (integrable_const t)
    filter_upwards [hs] with s h
    calc (t-s/t)/(1+u*(t-s/t)) ≤ t-s/t := by
            apply (div_le_iff₀ (hatDen_pos ht.1 htop hu h.2)).mpr
            nlinarith only [mul_nonneg hu.1.le (sq_nonneg (t-s/t))]
         _ ≤ t := sub_le_self _ (div_nonneg h.1 ht.1.le)
  change t*x + (-γx/u + ∫ s, (t-s/t)/(1+u*(t-s/t)) ∂μ) ≤ B
  rw [neg_div]
  have he : t*x - γx*(H-t^2)/t + μ.real univ*t =
      t*(x+μ.real univ+γx) - γx*H/t := by
    field_simp [ht.1.ne']
    ring
  linarith only [hint,hfrac,he,hsmall,hlarge]

/-- In particular the shifted edge is negative at all sufficiently small positive levels. -/
theorem companionShiftedEdge_neg_near_zero {γx γy x y : ℝ} (hγx : 0 < γx)
    (hγy : 0 < γy) (hy : 0 < y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), companionShiftedEdge γx γy x y t < 0 :=
  (companionShiftedEdge_tendsto_atBot_zero hγx hγy hy).eventually_lt_atBot 0

end Papers.arxiv_2612_50207
