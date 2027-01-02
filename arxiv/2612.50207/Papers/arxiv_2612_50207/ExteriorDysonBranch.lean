/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExteriorScalarInverse
import Mathlib.Tactic

/-! # Selection of the exterior solution of the bulk Dyson equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter
open scoped Topology

/-- A continuous scalar solution at every level above the candidate edge, normalized
by w(t) → 0 at infinity, must remain on the branch before the stationary point. -/
theorem exterior_scalar_eq_of_continuous {g k : ℝ} {p : ℝ × ℝ} {w : ℝ → ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hc : ContinuousOn w (Ioi (candidateEdgeValues g k p).1))
    (hlim : Tendsto w atTop (𝓝 0))
    (hsol : ∀ t > (candidateEdgeValues g k p).1,
      0 < w t ∧ scalarSpectral g k p.1 p.2 (w t) = t) :
    ∀ t > (candidateEdgeValues g k p).1, w t = exteriorScalarInverse g k p t := by
  let e := (candidateEdgeValues g k p).1
  let W := stationaryPoint g k p
  have hW : 0 < W := (stationaryPoint_spec hg hk hx hy).1
  intro t ht
  have hbelow : w t < W := by
    by_contra! hge
    obtain ⟨b, htb, hb⟩ := ((eventually_gt_atTop t).and (hlim.eventually_lt_const hW)).exists
    have hseg : Icc t b ⊆ Ioi e := fun _ hs ↦ ht.trans_le hs.1
    obtain ⟨s, hs, hcross⟩ := intermediate_value_Icc' htb.le (hc.mono hseg)
      (show W ∈ Icc (w b) (w t) from ⟨hb.le, hge⟩)
    have hes : e < s := ht.trans_le hs.1
    have hlevel := (hsol s hes).2
    rw [hcross] at hlevel
    exact hes.ne hlevel
  exact (existsUnique_exterior_scalar hg hk hx hy ht).unique
    ⟨⟨(hsol t ht).1, hbelow⟩, (hsol t ht).2⟩ (exteriorScalarInverse_spec hg hk hx hy ht)

/-- Positive traces alone give the normalization at infinity. For t > 2 the
denominator in w=uv/𝒟 exceeds t u v, so 0 < w < 1/t. -/
theorem dysonParameter_tendsto_zero_of_eventually_pos {u v : ℝ → ℝ}
    (hp : ∀ᶠ t in atTop, 0 < u t ∧ 0 < v t) :
    Tendsto (fun t ↦ dysonParameter t (u t) (v t)) atTop (𝓝 0) := by
  have bounds : ∀ᶠ t in atTop, 0 < dysonParameter t (u t) (v t) ∧
      dysonParameter t (u t) (v t) < t⁻¹ := by
    filter_upwards [hp, eventually_gt_atTop (2 : ℝ)] with t h ht
    have ht₀ : 0 < t := by linarith only [ht]
    have huv := mul_pos h.1 h.2
    have hcoef : t < t^2-1 := by nlinarith only [ht, sq_nonneg (t-2)]
    have hD : t*(u t*v t) < dysonDenom t (u t) (v t) := by
      unfold dysonDenom
      nlinarith only [mul_lt_mul_of_pos_right hcoef huv, mul_pos ht₀ (add_pos h.1 h.2)]
    have hd := (mul_pos ht₀ huv).trans hD
    refine ⟨div_pos huv hd, ?_⟩
    rw [dysonParameter, ← one_div, div_lt_div_iff₀ hd ht₀, one_mul, mul_comm (u t*v t) t]
    exact hD
  apply tendsto_order.2
  constructor
  · intro b hb
    exact bounds.mono fun _ h ↦ hb.trans h.1
  · intro b hb
    filter_upwards [bounds, (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually_lt_const hb] with t h ht
    exact h.2.trans ht

/-- Continuous positive bulk Dyson traces with positive scalar coordinate agree
with the exterior scalar inverse and its two trace formulas at every t > e. -/
theorem bulkDyson_eq_exterior {g k : ℝ} {p : ℝ × ℝ} {u v : ℝ → ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hu : ContinuousOn u (Ioi (candidateEdgeValues g k p).1))
    (hv : ContinuousOn v (Ioi (candidateEdgeValues g k p).1))
    (hsol : ∀ t > (candidateEdgeValues g k p).1,
      0 < u t ∧ 0 < v t ∧ 0 < dysonParameter t (u t) (v t) ∧
        BulkDysonEquations g k p.1 p.2 t (u t) (v t)) :
    ∀ t > (candidateEdgeValues g k p).1,
      let W := exteriorScalarInverse g k p t
      dysonParameter t (u t) (v t) = W ∧
        u t = scalarXi g p.1 W / t ∧ v t = scalarXi k p.2 W / t := by
  let e := (candidateEdgeValues g k p).1
  let w (t : ℝ) := dysonParameter t (u t) (v t)
  have he : 0 < e := (scalar_dyson_solution hg hk hx hy (stationaryPoint_spec hg hk hx hy).1).1
  have hD : ContinuousOn (fun t ↦ dysonDenom t (u t) (v t)) (Ioi e) := by
    unfold dysonDenom
    fun_prop
  have hc : ContinuousOn w (Ioi e) := by
    apply (hu.mul hv).div hD
    intro t ht hzero
    have hpos := (hsol t ht).2.2.1
    simp [dysonParameter, hzero] at hpos
  have hlim : Tendsto w atTop (𝓝 0) :=
    dysonParameter_tendsto_zero_of_eventually_pos ((eventually_gt_atTop e).mono
      fun t ht ↦ ⟨(hsol t ht).1, (hsol t ht).2.1⟩)
  have reduce (t : ℝ) (ht : e < t) :
      scalarSpectral g k p.1 p.2 (w t) = t ∧
        t*u t = scalarXi g p.1 (w t) ∧ t*v t = scalarXi k p.2 (w t) := by
    obtain ⟨h₁,h₂,hw,hd⟩ := hsol t ht
    obtain ⟨hq,hx',hy'⟩ := (bulkDyson_iff_scalar hg hk hx hy (he.trans ht) h₁ h₂ hw).mp ⟨hd,rfl⟩
    refine ⟨?_,hx',hy'⟩
    change Real.sqrt (scalarSpectralSq g k p.1 p.2 (w t)) = t
    rw [← hq, Real.sqrt_sq (he.trans ht).le]
  have agree := exterior_scalar_eq_of_continuous hg hk hx hy hc hlim
    (fun t ht ↦ ⟨(hsol t ht).2.2.1, (reduce t ht).1⟩)
  intro t ht W
  have hw : w t = W := agree t ht
  obtain ⟨hu',hv'⟩ := (reduce t ht).2
  rw [hw] at hu' hv'
  refine ⟨hw, (eq_div_iff (he.trans ht).ne').2 ?_, (eq_div_iff (he.trans ht).ne').2 ?_⟩
  · simpa only [mul_comm t] using hu'
  · simpa only [mul_comm t] using hv'

end Papers.arxiv_2612_50207.SphericalDesign
