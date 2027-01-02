/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactTraceExpansion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The exterior scalar inverse at fixed positive ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set SphericalPath
open scoped Topology

/-- At the left endpoint of the positive scalar branch the spectral level tends to infinity. -/
theorem scalarSpectral_tendsto_atTop_at_zero {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (scalarSpectral g k x y) (𝓝[>] 0) atTop := by
  -- The function w*q(w) extends continuously to a positive value at zero.
  let m (w : ℝ) := (w + z g x w) * (w + z k y w) / (1 + w)
  have hc : ContinuousAt m 0 := by unfold m z; fun_prop (disch := norm_num)
  have hz {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) : 0 < z γ l 0 := by
    obtain ⟨h, _, hroot⟩ := scalarXi_spec hγ hl (le_refl 0)
    rw [← hroot, sub_zero]
    positivity
  have hm : 0 < m 0 := by
    simpa only [m, zero_add, add_zero, div_one] using (mul_pos (hz hg hx) (hz hk hy))
  have hlim := (hc.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hm
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hq : Tendsto (scalarSpectralSq g k x y) (𝓝[>] 0) atTop := by
    apply hlim.congr'
    filter_upwards with w
    simp only [m, scalarSpectralSq, div_eq_mul_inv, mul_inv_rev]
    ring
  exact Real.tendsto_sqrt_atTop.comp hq

theorem exterior_strictAntiOn {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    StrictAntiOn (scalarSpectral g k p.1 p.2) (Ioo 0 (stationaryPoint g k p)) := by
  obtain ⟨a, ha, hleft, _⟩ := exists_stationary_deriv_sign hg hk hx hy
  rw [show stationaryPoint g k p = a from ha.csInf_eq]
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 a)
  · intro w hw
    exact (scalarSpectral_analyticAt hg hk hx hy hw.1).continuousAt.continuousWithinAt
  · intro w hw
    have hw' : w ∈ Ioo 0 a := interior_subset hw
    rw [(scalarSpectral_hasDerivAt hg hk hx hy hw'.1).deriv]
    exact div_neg_of_neg_of_pos (hleft w hw')
      (mul_pos (by norm_num) (scalar_dyson_solution hg hk hx hy hw'.1).1)

/-- Each spectral level above the candidate edge occurs exactly once before the
positive stationary point. -/
theorem existsUnique_exterior_scalar {g k : ℝ} {p : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (ht : (candidateEdgeValues g k p).1 < t) :
    ∃! w : ℝ, w ∈ Ioo 0 (stationaryPoint g k p) ∧ scalarSpectral g k p.1 p.2 w = t := by
  let W := stationaryPoint g k p
  let T := scalarSpectral g k p.1 p.2
  have hW : 0 < W := (stationaryPoint_spec hg hk hx hy).1
  have near : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 W := Ioo_mem_nhdsGT hW
  obtain ⟨a, ha, hta⟩ := (near.and ((scalarSpectral_tendsto_atTop_at_zero hg hk hx hy).eventually
    (eventually_gt_atTop t))).exists
  have hc : ContinuousOn T (Icc a W) := fun w hw ↦
    (scalarSpectral_analyticAt hg hk hx hy (ha.1.trans_le hw.1)).continuousAt.continuousWithinAt
  obtain ⟨w, hw, heq⟩ := intermediate_value_Ioo' ha.2.le hc (show t ∈ Ioo (T W) (T a) from
    ⟨ht, hta⟩)
  have hwin : w ∈ Ioo 0 W := ⟨ha.1.trans hw.1, hw.2⟩
  refine ⟨w, ⟨hwin, heq⟩, ?_⟩
  rintro u ⟨hu, hu'⟩
  exact (exterior_strictAntiOn hg hk hx hy).injOn hu hwin (hu'.trans heq.symm)

/-- The exterior coordinate at spectral level t. We use it for t above the candidate edge. -/
noncomputable def exteriorScalarInverse (g k : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  Classical.epsilon fun w ↦ w ∈ Ioo 0 (stationaryPoint g k p) ∧ scalarSpectral g k p.1 p.2 w = t

theorem exteriorScalarInverse_spec {g k : ℝ} {p : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (ht : (candidateEdgeValues g k p).1 < t) :
    exteriorScalarInverse g k p t ∈ Ioo 0 (stationaryPoint g k p) ∧
      scalarSpectral g k p.1 p.2 (exteriorScalarInverse g k p t) = t :=
  Classical.epsilon_spec (existsUnique_exterior_scalar hg hk hx hy ht).exists

/-- With t=e+h², the exterior solution agrees with the signed inverse used in
the analytic expansion near the edge. The equality in fact holds for every positive h. -/
theorem exteriorScalarInverse_eq_signed {g k : ℝ} {p : ℝ × ℝ} {h : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hh : 0 < h) :
    exteriorScalarInverse g k p ((candidateEdgeValues g k p).1 + h^2) =
      stationaryPoint g k p + signedEdgeDisplacement g k (p,h) := by
  let W := stationaryPoint g k p
  let w := exteriorScalarInverse g k p ((candidateEdgeValues g k p).1 + h^2)
  obtain ⟨hw, hlevel⟩ := exteriorScalarInverse_spec hg hk hx hy
    (lt_add_of_pos_right _ (sq_pos_of_pos hh))
  have hd : W + (w-W) = w := by abel
  have heq : signedEdgeDisplacement g k (p,h) = w-W := by
    apply signedEdgeDisplacement_eq (a := (p,h)) hg hk hx hy
    · change 0 < W + (w-W)
      rw [hd]
      exact hw.1
    · change scalarSpectral g k p.1 p.2 (W + (w-W)) = _
      rw [hd]
      exact hlevel
    · change 0 < h ↔ W + (w-W) < W
      rw [hd]
      exact iff_of_true hh hw.2
  rw [heq]
  exact hd.symm

/-- The exterior solution tends to zero as the spectral level tends to infinity. -/
theorem exteriorScalarInverse_tendsto_zero {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    Tendsto (exteriorScalarInverse g k p) atTop (𝓝 0) := by
  let W := stationaryPoint g k p
  let T := scalarSpectral g k p.1 p.2
  let e := (candidateEdgeValues g k p).1
  have hW : 0 < W := (stationaryPoint_spec hg hk hx hy).1
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop e] with t ht
    exact hb.trans (exteriorScalarInverse_spec hg hk hx hy ht).1.1
  · intro b hb
    obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hb hW)
    have hab : a < b := ha'.trans_le (min_le_left _ _)
    have hin : a ∈ Ioo 0 W := ⟨ha, ha'.trans_le (min_le_right _ _)⟩
    filter_upwards [eventually_gt_atTop e, eventually_gt_atTop (T a)] with t ht hta
    obtain ⟨hw, hlevel⟩ := exteriorScalarInverse_spec hg hk hx hy ht
    apply lt_trans _ hab
    by_contra! hle
    have hle' := (exterior_strictAntiOn hg hk hx hy).antitoneOn hin hw hle
    exact hta.not_ge (hlevel ▸ hle')

end Papers.arxiv_2612_50207.SphericalDesign
