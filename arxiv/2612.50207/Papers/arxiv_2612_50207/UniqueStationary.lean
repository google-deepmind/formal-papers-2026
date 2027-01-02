/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticFold
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # Uniqueness of the positive stationary point in the scalar edge equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter SignType
open scoped Topology

/-- A continuous function on the positive half-line stays positive to the right of a
zero if its derivative is strictly positive at every positive zero. -/
private theorem pos_after_zero {f : ℝ → ℝ}
    (hc : ∀ z, 0 < z → ContinuousAt f z)
    (hd : ∀ z, 0 < z → f z = 0 → 0 < deriv f z)
    {e b : ℝ} (he : 0 < e) (hz : f e = 0) (heb : e < b) : 0 < f b := by
  have hsign {z : ℝ} (hp : 0 < z) (h : f z = 0) :
      ∀ᶠ a in 𝓝 z, sign (f a) = sign (a-z) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos (hd z hp h) h
  have hright : ∀ᶠ a in 𝓝[>] e, a ∈ Ioo e b ∧ 0 < f a := by
    filter_upwards [Ioo_mem_nhdsGT heb, mem_nhdsWithin_of_mem_nhds (hsign he hz)] with a ha hs
    exact ⟨ha,sign_eq_one_iff.mp (hs.trans (sign_pos (sub_pos.mpr ha.1)))⟩
  obtain ⟨a,ha,hfa⟩ := hright.exists
  by_contra! hfb
  let K := Icc a b ∩ f ⁻¹' Iic 0
  have hcont : ContinuousOn f (Icc a b) :=
    fun z h ↦ (hc z ((he.trans ha.1).trans_le h.1)).continuousWithinAt
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨z,hzmin⟩ := hcompact.exists_isLeast ⟨b,⟨ha.2.le,le_rfl⟩,hfb⟩
  obtain ⟨⟨haz,hzb⟩,(hfz : f z ≤ 0)⟩ := hzmin.1
  have haz' : a < z := lt_of_le_of_ne haz (fun h ↦ hfa.not_ge (h ▸ hfz))
  have hpz := (he.trans ha.1).trans haz'
  have hleft : ∀ᶠ v in 𝓝[<] z, f v < 0 := by
    rcases hfz.lt_or_eq with hn | h0
    · exact mem_nhdsWithin_of_mem_nhds ((hc z hpz).eventually (gt_mem_nhds hn))
    · filter_upwards [Ioo_mem_nhdsLT haz', mem_nhdsWithin_of_mem_nhds (hsign hpz h0)] with v hv hs
      exact sign_eq_neg_one_iff.mp (hs.trans (sign_neg (sub_neg.mpr hv.2)))
  have inside : ∀ᶠ v in 𝓝[<] z, v ∈ Ioo a z := Ioo_mem_nhdsLT haz'
  obtain ⟨v,hv,hfv⟩ := (inside.and hleft).exists
  exact hv.2.not_ge (hzmin.2 (show v ∈ K from ⟨⟨hv.1.le,hv.2.le.trans hzb⟩,hfv.le⟩))

/-- On the positive scalar branch q=t², so q and its derivative are analytic there. -/
theorem scalarSpectralSq_analyticAt {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    AnalyticAt ℝ (scalarSpectralSq g k x y) w := by
  apply ((scalarSpectral_analyticAt hg hk hx hy hw).fun_pow 2).congr
  filter_upwards [lt_mem_nhds hw] with a ha
  exact Real.sq_sqrt (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy ha).1).le

/-- The least positive stationary point already identified by the stability analysis has
strictly negative derivative before it and strictly positive derivative everywhere after it. -/
theorem exists_stationary_deriv_sign {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let q := scalarSpectralSq g k x y
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      (∀ w ∈ Ioo 0 e, deriv q w < 0) ∧ ∀ w > e, 0 < deriv q w := by
  intro q
  obtain ⟨e,he,hbefore,_⟩ := exists_first_stationary_stability hg hk hx hy
  refine ⟨e,he,hbefore,fun w hw ↦ ?_⟩
  exact pos_after_zero (f := deriv q)
    (fun z hz ↦ (scalarSpectralSq_analyticAt hg hk hx hy hz).deriv.continuousAt)
    (fun z hz hstat ↦ scalarSpectralSq_curvature_pos hg hk hx hy hz hstat)
    he.1.1 he.1.2 hw

/-- For every fixed pair of positive aspect ratios and ridge penalties, q has exactly
one positive stationary point. -/
theorem existsUnique_positive_stationary {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    ∃! w : ℝ, 0 < w ∧ deriv (scalarSpectralSq g k x y) w = 0 := by
  obtain ⟨e,he,_,hafter⟩ := exists_stationary_deriv_sign hg hk hx hy
  refine ⟨e,he.1,fun w hw ↦ ?_⟩
  exact (he.2 hw).eq_of_not_lt (fun h ↦ (hafter w h).ne' hw.2) |>.symm

end Papers.arxiv_2612_50207.SphericalDesign
