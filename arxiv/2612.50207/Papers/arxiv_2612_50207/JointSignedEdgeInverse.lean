/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.JointQuadraticFactor
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Joint inversion of the signed coordinate at the candidate bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

/-- The signed coordinate as a function of the two penalties and the displacement s from wₑ. -/
noncomputable def signedEdgeCoordinate (g k : ℝ) (a : (ℝ × ℝ) × ℝ) : ℝ :=
  -a.2 * Real.sqrt (edgeQuadraticFactor g k a)

theorem signedEdgeCoordinate_apply (g k : ℝ) (a : (ℝ × ℝ) × ℝ) :
    signedEdgeCoordinate g k a = -a.2 * Real.sqrt (edgeQuadraticFactor g k a) := rfl

-- Apply the analytic implicit function theorem to H(λ,s) − h = 0. The graph
-- characterization gives the left inverse as well as the right inverse.
private theorem local_parameter_inverse {H : (ℝ × ℝ) × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (hH : AnalyticAt ℝ H (p, 0)) (hz : H (p, 0) = 0)
    (hd : HasDerivAt (fun s : ℝ ↦ H (p, s)) d 0) (hne : d ≠ 0) :
    ∃ S : (ℝ × ℝ) × ℝ → ℝ, AnalyticAt ℝ S (p, 0) ∧ S (p, 0) = 0 ∧
      HasDerivAt (fun h : ℝ ↦ S (p, h)) (1 / d) 0 ∧
      (∀ᶠ a in 𝓝 (p, (0 : ℝ)), S (a.1, H a) = a.2) ∧
      (∀ᶠ a in 𝓝 (p, (0 : ℝ)), H (a.1, S a) = a.2) := by
  let b := (p, (0 : ℝ))
  let F (v : ((ℝ × ℝ) × ℝ) × ℝ) := H (v.1.1, v.2) - v.1.2
  let π (v : ((ℝ × ℝ) × ℝ) × ℝ) := (v.1.1, v.2)
  have hπ : ContDiffAt ℝ ω π (b, (0 : ℝ)) := by dsimp [π]; fun_prop
  have hf : ContDiffAt ℝ ω F (b, (0 : ℝ)) :=
    (ContDiffAt.comp (f := π) (g := H) (b, 0) hH.contDiffAt hπ).sub
      (show ContDiffAt ℝ ω (fun v : ((ℝ × ℝ) × ℝ) × ℝ ↦ v.1.2) (b, 0) by fun_prop)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hslice : HasFDerivAt (fun s ↦ F (b, s))
      (fderiv ℝ F (b, 0) ∘L ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) ℝ) 0 :=
    (hf.differentiableAt hn).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) b 0)
  have hs' : HasDerivAt (fun s ↦ F (b, s)) d 0 := by simpa [F, b] using hd
  have hi : (fderiv ℝ F (b, 0) ∘L ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) ℝ).IsInvertible :=
    ⟨_, (hslice.unique (hs'.hasFDerivAt_equiv hne)).symm⟩
  let S := hf.implicitFunction hn hi
  have hS : AnalyticAt ℝ S b := (hf.contDiffAt_implicitFunction hn hi).analyticAt
  have h0 : S b = 0 := hf.implicitFunction_apply_self hn hi
  have hF0 : F (b, 0) = 0 := by simpa only [F, b, sub_zero] using hz
  have hr : ∀ᶠ a in 𝓝 b, H (a.1, S a) = a.2 := by
    filter_upwards [hf.eventually_apply_implicitFunction hn hi] with a ha
    exact sub_eq_zero.mp (ha.trans hF0)
  let G (a : (ℝ × ℝ) × ℝ) := ((a.1, H a), a.2)
  have hG : ContinuousAt G b := (continuousAt_fst.prodMk hH.continuousAt).prodMk continuousAt_snd
  have hGb : G b = (b, 0) := by simp [G, b, hz]
  have hlim : Tendsto G (𝓝 b) (𝓝 (b, 0)) := hGb ▸ hG.tendsto
  have hl : ∀ᶠ a in 𝓝 b, S (a.1, H a) = a.2 := by
    filter_upwards [hlim.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hi)] with a ha
    exact ha.mp (by change H (a.1, a.2) - H a = F (b, 0); rw [hF0]; exact sub_self _)
  let j (u : ℝ) := (p, u)
  have hj : AnalyticAt ℝ j 0 := by dsimp [j]; fun_prop
  have hSj : AnalyticAt ℝ (fun u : ℝ ↦ S (p, u)) 0 := hS.fun_comp_of_eq hj rfl
  have hder := hSj.differentiableAt.hasDerivAt
  have hcomp := hd.comp_of_eq 0 hder h0.symm
  have hId : (fun u : ℝ ↦ H (p, S (p, u))) =ᶠ[𝓝 0] id := hj.continuousAt.tendsto.eventually hr
  have hprod := (hcomp.congr_of_eventuallyEq hId.symm).unique (hasDerivAt_id (0 : ℝ))
  refine ⟨S, hS, h0, hder.congr_deriv ?_, hl, hr⟩
  apply (eq_div_iff hne).mpr
  simpa only [mul_comm] using hprod

/-- Near each positive penalty pair, the same local inverse S works for all nearby
penalties. Its positive signed coordinate selects the exterior side w < wₑ. -/
theorem exists_joint_signed_edge_inverse {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    let H := signedEdgeCoordinate g k
    let W := stationaryPoint g k
    ∃ S : (ℝ × ℝ) × ℝ → ℝ, AnalyticAt ℝ S (p, 0) ∧ S (p, 0) = 0 ∧
      HasDerivAt (fun h : ℝ ↦ S (p, h)) (-1 / Real.sqrt (edgeQuadraticFactor g k (p, 0))) 0 ∧
      (∀ᶠ l in 𝓝 p, S (l, 0) = 0) ∧
      (∀ᶠ a in 𝓝 (p, (0 : ℝ)), S (a.1, H a) = a.2) ∧
      (∀ᶠ a in 𝓝 (p, (0 : ℝ)), AnalyticAt ℝ S a ∧ H (a.1, S a) = a.2 ∧
        0 < W a.1 + S a ∧
        scalarSpectral g k a.1.1 a.1.2 (W a.1 + S a) = (candidateEdgeValues g k a.1).1 + a.2^2 ∧
        (0 < a.2 ↔ W a.1 + S a < W a.1)) := by
  intro H W
  let b := (p, (0 : ℝ))
  let B := edgeQuadraticFactor g k
  have hw := (stationaryPoint_spec hg hk hx hy).1
  have hB : AnalyticAt ℝ B b := edgeQuadraticFactor_analyticAt hg hk hx hy
    (by simpa only [add_zero] using hw)
  have hp : 0 < B b := (edgeQuadraticFactor_at_zero hg hk hx hy).2
  have hR : ContDiffAt ℝ ω (fun a ↦ Real.sqrt (B a)) b := hB.contDiffAt.sqrt hp.ne'
  have hH : AnalyticAt ℝ H b :=
    ((show ContDiffAt ℝ ω (fun a : (ℝ × ℝ) × ℝ ↦ -a.2) b by fun_prop).mul hR).analyticAt
  have hR0 : AnalyticAt ℝ (fun s : ℝ ↦ Real.sqrt (B (p, s))) 0 :=
    hR.analyticAt.fun_comp_of_eq (show AnalyticAt ℝ (fun s : ℝ ↦ (p, s)) 0 by fun_prop) rfl
  have hder : HasDerivAt (fun s : ℝ ↦ H (p, s)) (-Real.sqrt (B b)) 0 := by
    change HasDerivAt (fun s : ℝ ↦ -s * Real.sqrt (B (p, s))) (-Real.sqrt (B (p, 0))) 0
    simpa only [Pi.neg_apply, id_eq, neg_zero, zero_mul, add_zero, neg_one_mul] using
      ((hasDerivAt_id (0 : ℝ)).neg.fun_mul hR0.differentiableAt.hasDerivAt)
  have Hz (l : ℝ × ℝ) : H (l, 0) = 0 := by simp [H, signedEdgeCoordinate]
  obtain ⟨S, hS, hzero, hdS, hl, hr⟩ := local_parameter_inverse hH (Hz p) hder
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')
  have haxis : ∀ᶠ l in 𝓝 p, S (l, 0) = 0 := by
    have hj : ContinuousAt (fun l : ℝ × ℝ ↦ (l, (0 : ℝ))) p := by fun_prop
    filter_upwards [hj.tendsto.eventually hl] with l hl'
    simpa only [Hz] using hl'
  refine ⟨S, hS, hzero, ?_, haxis, hl, ?_⟩
  · simpa only [div_neg, neg_div] using hdS
  let G (a : (ℝ × ℝ) × ℝ) := (a.1, S a)
  have hG : ContinuousAt G b := continuousAt_fst.prodMk hS.continuousAt
  have hGb : G b = b := Prod.ext rfl hzero
  have hlim : Tendsto G (𝓝 b) (𝓝 b) := by simpa only [hGb] using hG.tendsto
  have hW : ContinuousAt W p := (stationaryPoint_analyticOnNhd hg hk p ⟨hx, hy⟩).continuousAt
  have hwnear : ∀ᶠ a in 𝓝 b, 0 < W a.1 + S a := by
    have hw0 : 0 < W p + S b := by rw [hzero, add_zero]; exact hw
    have hwc : ContinuousAt (fun a : (ℝ × ℝ) × ℝ ↦ W a.1) b :=
      ContinuousAt.comp (x := b) (f := Prod.fst) (g := W) hW continuousAt_fst
    exact (hwc.add hS.continuousAt).eventually (lt_mem_nhds hw0)
  filter_upwards [hS.eventually_analyticAt, hr, hwnear,
    hlim.eventually (edgeQuadraticFactor_near_zero hg hk hx hy)] with a hA hi hw' hfac
  have hb : 0 < B (a.1, S a) := hfac.2.1
  have hi' : -(S a) * Real.sqrt (B (a.1, S a)) = a.2 := hi
  have hsquare : (S a)^2 * B (a.1, S a) = a.2^2 := by
    rw [← hi', mul_pow, neg_sq, Real.sq_sqrt hb.le]
  refine ⟨hA, hi, hw', ?_, ?_⟩
  · exact sub_eq_iff_eq_add'.mp (hfac.2.2.trans hsquare)
  · rw [← hi', mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr hb), neg_pos]
    constructor <;> intro h <;> linarith only [h]

end Papers.arxiv_2612_50207.SphericalDesign
