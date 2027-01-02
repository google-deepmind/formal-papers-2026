/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ThresholdExteriorSchur
import Mathlib.Tactic

/-! # The informative coordinate at fixed ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set SphericalPath
open scoped Topology

private theorem one_sub_z_pos {g x w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 ≤ w) :
    0 < 1 - z g x w :=
  sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw).2.1).1

/-- The critical squared correlation tends to infinity as the positive coordinate tends to zero. -/
theorem scalarCriticalSquaredCorrelation_tendsto_atTop_at_zero {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (scalarCriticalSquaredCorrelation g k x y) (𝓝[>] 0) atTop := by
  -- Multiplying r_c(w) by w removes its pole at the left endpoint.
  let m (w : ℝ) := g*k*(1+w)/((1-z g x w)*(1-z k y w))
  have hden := mul_pos (one_sub_z_pos hg hx (le_refl 0)) (one_sub_z_pos hk hy (le_refl 0))
  have hm : 0 < m 0 := div_pos (by positivity) hden
  have hc : ContinuousAt m 0 := by
    unfold m
    apply ContinuousAt.div
    · fun_prop
    · unfold z
      fun_prop
    · exact hden.ne'
  have hlim := (hc.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hm
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply hlim.congr'
  filter_upwards with w
  simp only [m, scalarCriticalSquaredCorrelation, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Above the detection threshold the signal equation has exactly one solution
strictly between zero and the positive stationary point. -/
theorem existsUnique_outlierCoordinate {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    ∃! w : ℝ, w ∈ Ioo 0 (stationaryPoint g k (x,y)) ∧
      scalarCriticalSquaredCorrelation g k x y w = ρ^2 := by
  let W := stationaryPoint g k (x,y)
  let C := scalarCriticalSquaredCorrelation g k x y
  have hW : 0 < W := (stationaryPoint_spec hg hk hx hy).1
  have near : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 W := Ioo_mem_nhdsGT hW
  obtain ⟨a, ha, hca⟩ := (near.and
    ((scalarCriticalSquaredCorrelation_tendsto_atTop_at_zero hg hk hx hy).eventually
      (eventually_gt_atTop (ρ^2)))).exists
  have hc : ContinuousOn C (Icc a W) := by
    intro w hw
    have hpos := ha.1.trans_le hw.1
    apply ContinuousAt.continuousWithinAt
    unfold C scalarCriticalSquaredCorrelation
    apply ContinuousAt.div
    · fun_prop
    · unfold z
      fun_prop
    · exact (mul_pos (mul_pos hpos (one_sub_z_pos hg hx hpos.le)) (one_sub_z_pos hk hy hpos.le)).ne'
  obtain ⟨w,hw,heq⟩ := intermediate_value_Ioo' ha.2.le hc
    (show ρ^2 ∈ Ioo (C W) (C a) from ⟨hsup,hca⟩)
  have hw0 := ha.1.trans hw.1
  refine ⟨w, ⟨⟨hw0,hw.2⟩,heq⟩, ?_⟩
  rintro v ⟨hv,hv'⟩
  exact (scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy).injOn hv.1 hw0 (hv'.trans heq.symm)

end Papers.arxiv_2612_50207.SphericalDesign
