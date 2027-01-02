/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionShiftedEdge
import Mathlib.Tactic

/-! # The positive sign of the population shifted edge near its upper endpoint -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

private theorem hatMap_trial_lower (μ : Measure ℝ) [IsFiniteMeasure μ] {H t v γ : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hv : v ∈ Ioo 0 (t/(H-t^2))) (hd : 0 < 1+v*(t-H/t)) :
    -γ/v + μ.real univ*((t-H/t)/(1+v*(t-H/t))) ≤ hatLimitMap μ γ t v := by
  unfold hatLimitMap
  apply add_le_add_right
  have hm : ∀ᵐ s ∂μ, (t-H/t)/(1+v*(t-H/t)) ≤ (t-s/t)/(1+v*(t-s/t)) := by
    filter_upwards [hμ] with s hs
    have hr := sub_le_sub_left (div_le_div_of_nonneg_right hs.2 ht.le) t
    have hds := hd.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hr hv.1.le) 1)
    apply (div_le_div_iff₀ hd hds).mpr
    linarith only [hr]
  simpa only [integral_const,smul_eq_mul] using
    integral_mono_ae (integrable_const _) (hatMapKernel_integrable μ hμ ht hH hv) hm

/-- The population shifted edge is positive for levels just below the square root
of the upper ridge hat endpoint. A single positive trial coordinate suffices
for all levels close enough to that endpoint. -/
theorem companionShiftedEdge_pos_near_right {γx γy x y : ℝ}
    (hγx : 0 < γx) (hγy : 0 < γy) (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ t in 𝓝[<] (Real.sqrt (companionHatEdge γy y)), 0 < companionShiftedEdge γx γy x y t := by
  let H := companionHatEdge γy y
  let b := Real.sqrt H
  let μ := companionHatLaw γy y
  have hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem γy hγy)
  have hH : 0 < H := by
    change 0 < (1+Real.sqrt γy)^2 / ((1+Real.sqrt γy)^2+y)
    positivity
  have hb : 0 < b := Real.sqrt_pos.mpr hH
  have hb₂ : b^2 = H := Real.sq_sqrt hH.le
  let v := (γx+1)/(b*x)
  have hbx := mul_pos hb hx
  have hv₀ : 0 < v := div_pos (by linarith) hbx
  have hvlarge : γx/v < b*x := by
    apply (div_lt_iff₀ hv₀).mpr
    dsimp only [v]
    rw [mul_div_cancel₀ _ hbx.ne']
    linarith
  let k (t : ℝ) := t-H/t
  have hkb : k b = 0 := by
    apply sub_eq_zero.mpr
    apply (eq_div_iff hb.ne').mpr
    simpa only [sq] using hb₂
  have hk : ContinuousAt k b := continuousAt_id.sub (continuousAt_const.div continuousAt_id hb.ne')
  have hden : ContinuousAt (fun t ↦ 1+v*k t) b :=
    continuousAt_const.add (continuousAt_const.mul hk)
  have hdenb : 0 < 1+v*k b := by simp [hkb]
  let L (t : ℝ) := t*x + (-γx/v + μ.real univ*(k t/(1+v*k t)))
  have hL : ContinuousAt L b := (continuousAt_id.mul continuousAt_const).add
    (continuousAt_const.add (continuousAt_const.mul (hk.div hden hdenb.ne')))
  have hLb : 0 < L b := by
    simp only [L,hkb,mul_zero,add_zero,zero_div,neg_div]
    linarith
  have hpole : ∀ᶠ t in 𝓝 b, v*(H-t^2) < t := by
    have hc : ContinuousAt (fun t : ℝ ↦ v*(H-t^2)) b := by fun_prop
    exact hc.eventually_lt continuousAt_id (by simpa only [hb₂,sub_self,mul_zero] using hb)
  filter_upwards [(hL.eventually (lt_mem_nhds hLb)).filter_mono nhdsWithin_le_nhds,
    (hden.eventually (lt_mem_nhds hdenb)).filter_mono nhdsWithin_le_nhds,
    hpole.filter_mono nhdsWithin_le_nhds,(lt_mem_nhds hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hLt hDt hpt ht htb
  have hts : t^2 < H := (Real.lt_sqrt ht.le).mp htb
  have hv : v ∈ Ioo 0 (t/(H-t^2)) := ⟨hv₀,(lt_div_iff₀ (sub_pos.mpr hts)).mpr hpt⟩
  have hlo := hatMap_trial_lower (γ := γx) μ hμ ht hts hv hDt
  have hopt := companionHatMap_le_at_criticalPoint hγx hγy hy ht hts hv
  exact hLt.trans_le (add_le_add_right (hlo.trans hopt) (t*x))

end Papers.arxiv_2612_50207
