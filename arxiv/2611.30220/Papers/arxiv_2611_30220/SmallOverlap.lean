/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.OverlapRemainders
public import Mathlib.Topology.UnitInterval

/-! The right-hand small-overlap expansions and the fraction of the
Helstrom error attained by the increasing-branch subentropy lower bound. -/
public section
noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace Papers.arxiv_2611_30220.SmallOverlap
open Papers.arxiv_2611_30220.ClassicalCurve

private theorem eventually_small : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (1 / 2) :=
  Ioo_mem_nhdsGT_of_mem ⟨le_rfl,by norm_num⟩

theorem conditional_expansion :
    (fun s => conditionalCurve s - s ^ 2 / 6) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 4) := by
  refine isBigO_iff.mpr ⟨1/3,?_⟩
  filter_upwards [eventually_small] with s hs
  obtain ⟨hl,hu⟩ := conditional_remainder ⟨hs.1.le,hs.2.le⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  linarith

theorem error_expansion :
    (fun s => errorCurve s - s ^ 2 / 4) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 4) := by
  refine isBigO_iff.mpr ⟨1/4,?_⟩
  filter_upwards [eventually_small] with s hs
  obtain ⟨hl,hu⟩ := error_remainder ⟨hs.1.le,by linarith [hs.2]⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  linarith

private theorem leading_term {f : ℝ → ℝ} {k C : ℝ}
    (h : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ f s - k * s ^ 2 ∧ f s - k * s ^ 2 ≤ C * s ^ 4) :
    Tendsto (fun s => f s / s ^ 2) (𝓝[>] 0) (𝓝 k) := by
  have hzero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hupper : Tendsto (fun s : ℝ => k+C*s^2) (𝓝[>] 0) (𝓝 k) := by
    simpa using (tendsto_const_nhds (x := k)).add ((tendsto_const_nhds (x := C)).mul (hzero.pow 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_small] with s hs
    apply (le_div_iff₀ (sq_pos_of_pos hs.1)).mpr
    linarith [(h s hs).1]
  · filter_upwards [eventually_small] with s hs
    apply (div_le_iff₀ (sq_pos_of_pos hs.1)).mpr
    nlinarith [(h s hs).2]

theorem overlap_leading_terms :
    Tendsto (fun s => conditionalCurve s / s ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) ∧
    Tendsto (fun s => errorCurve s / s ^ 2) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  constructor
  · apply leading_term (C := 1/3)
    intro s hs
    obtain ⟨hl,hu⟩ := conditional_remainder ⟨hs.1.le,hs.2.le⟩
    constructor <;> linarith
  · apply leading_term (C := 1/4)
    intro s hs
    obtain ⟨hl,hu⟩ := error_remainder ⟨hs.1.le,by linarith [hs.2]⟩
    constructor <;> linarith

private theorem coe_right :
    Tendsto (fun s : unitInterval => (s : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    self_mem_nhdsWithin⟩

/-- The genuine inverse satisfies B(s) ~ s^2/6; its ratio to the
optimal Helstrom error tends to two thirds as physical overlaps decrease to zero. -/
theorem inverse_bound_limits :
    Tendsto (fun s : unitInterval => subentropyBound s / (s : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) ∧
    Tendsto (fun s : unitInterval => subentropyBound s / errorCurve s) (𝓝[>] 0) (𝓝 (2 / 3)) := by
  let L := 𝓝[>] (0 : unitInterval)
  have hsmall : ∀ᶠ s : unitInterval in L, (s:ℝ) ∈ Ioo 0 (1/2) :=
    coe_right.eventually eventually_small
  have hpos : ∀ᶠ s : unitInterval in L, 0 < conditionalCurve s := by
    filter_upwards [hsmall] with s hs
    have h := (conditional_remainder ⟨hs.1.le,hs.2.le⟩).1
    linarith [sq_pos_of_pos hs.1]
  have he : Continuous errorCurve := by unfold errorCurve; fun_prop
  have he0 : Tendsto (fun s : unitInterval => errorCurve s) L (𝓝 0) := by
    have h := (he.tendsto 0).comp (tendsto_nhdsWithin_iff.mp coe_right).1
    simpa [Function.comp_def,errorCurve] using h
  have hb0 : Tendsto subentropyBound L (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0
      (fun s => (bound_nonneg_le_error s).1) (fun s => (bound_nonneg_le_error s).2)
  have hb : Tendsto subentropyBound L (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hb0,?_⟩
    filter_upwards [hpos] with s hs
    apply lt_of_le_of_ne (bound_nonneg_le_error s).1
    intro h
    have hq := phi_bound s
    rw [← h,phi_zero] at hq
    linarith
  have ht : Tendsto (fun s : unitInterval => conditionalCurve s/subentropyBound s) L (𝓝 1) := by
    simpa only [Function.comp_def,phi_bound] using (phi_div_error_tendsto_one 0).comp hb
  obtain ⟨hq,hh⟩ := overlap_leading_terms
  have hbq : Tendsto (fun s : unitInterval => subentropyBound s/(s:ℝ)^2) L (𝓝 (1/6)) := by
    have h := (hq.comp coe_right).div ht one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hpos] with s hs
    exact div_div_div_cancel_left₀ _ _ hs.ne'
  refine ⟨hbq,?_⟩
  have h := hbq.div (hh.comp coe_right) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [hsmall] with s hs
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hs.1.ne') _ _

/-- The two fourth-order remainder statements and the limiting ratio
from Section 6.2. -/
theorem small_overlap_asymptotics :
    ((fun s => conditionalCurve s - s ^ 2 / 6) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 4)) ∧
    ((fun s => errorCurve s - s ^ 2 / 4) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 4)) ∧
    Tendsto (fun s : unitInterval => subentropyBound s / errorCurve s) (𝓝[>] 0) (𝓝 (2 / 3)) :=
  ⟨conditional_expansion,error_expansion,inverse_bound_limits.2⟩

end Papers.arxiv_2611_30220.SmallOverlap
