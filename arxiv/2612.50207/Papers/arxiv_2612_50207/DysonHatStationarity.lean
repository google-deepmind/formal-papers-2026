/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionShiftedEdgeZero
public import Papers.arxiv_2612_50207.AnalyticEdgeValues
import Mathlib.Tactic

/-! # Stationarity at the conditional Schur edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set MeasureTheory
open scoped Topology

/-- A zero of the one-view equation at its critical point gives the stationary two-view
spectral value. The input is the scalar relation along ordinary zeros of the one-view map. -/
theorem companionConditionalEdge_eq_candidate_of_hat_zero {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hcurve : ∀ {l t v : ℝ}, 0 < l → 0 < t → t^2 < companionHatEdge k y →
      v ∈ Ioo 0 (t/(companionHatEdge k y-t^2)) →
      t*l + hatLimitMap (companionHatLaw k y) g t v = 0 →
      let w := t*v - (1+t*v)*(g-l*(t*v))
      0 < w ∧ scalarSpectralSq g k l y w = t^2) :
    companionConditionalEdge g k x y = (candidateEdgeValues g k (x,y)).1 := by
  let t := companionConditionalEdge g k x y
  let u := companionSchurCriticalPoint g k y t
  let μ := companionHatLaw k y
  obtain ⟨htU,hzero,_⟩ := companionConditionalEdge_spec hg hk hx hy
  have ht : 0 < t := htU.1
  have hH : t^2 < companionHatEdge k y := (Real.lt_sqrt ht.le).mp htU.2
  obtain ⟨hu,heq⟩ := companionSchurCriticalPoint_spec hg hk hy ht hH
  change t*x + hatLimitMap μ g t u = 0 at hzero
  let X (v : ℝ) := -hatLimitMap μ g t v / t
  let A (v : ℝ) := t*v
  let W (v : ℝ) := A v - (1+A v)*(g-X v*A v)
  have hXu : X u = x := (div_eq_iff ht.ne').mpr (by linarith only [hzero])
  have hlevel (v : ℝ) : t*X v + hatLimitMap μ g t v = 0 := by
    dsimp only [X]
    field_simp [ht.ne']
    ring
  have hboth := hcurve (hXu.symm ▸ hx) ht hH hu (hlevel u)
  change 0 < W u ∧ scalarSpectralSq g k (X u) y (W u) = t^2 at hboth
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 (companionHatEdge k y) :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem k hk)
  have hmap := hatLimitMap_hasDerivAt μ g hs ht hH hu
  rw [heq,sub_self,zero_div] at hmap
  have hX : HasDerivAt X 0 u := by simpa [X] using (hmap.neg.div_const t)
  have hA : HasDerivAt A t u := by simpa [A] using (hasDerivAt_id u).const_mul t
  let d := t*(1-g+x+2*x*A u)
  have hW : HasDerivAt W d u := by
    have h := hA.sub ((hA.const_add 1).mul ((hX.mul hA).const_sub g))
    convert h using 1
    dsimp only [d,Pi.mul_apply]
    rw [hXu]
    ring
  have hd : 0 < d := by
    have ha : 0 < A u := mul_pos ht hu.1
    apply mul_pos ht
    apply pos_of_mul_pos_left (b := A u) _ ha.le
    have hw := hboth.1
    dsimp only [W] at hw
    rw [hXu] at hw
    nlinarith only [hw,hg,mul_nonneg hx.le (sq_nonneg (A u))]
  let Q (p : (ℝ × ℝ) × ℝ) := scalarSpectralSq g k p.1.1 p.1.2 p.2
  have hQ : DifferentiableAt ℝ Q ((X u,y),W u) :=
    (scalarSpectralSq_joint_analyticAt (p := (X u,y)) hg hk (hXu.symm ▸ hx) hy
      hboth.1).differentiableAt
  let D := fderiv ℝ Q ((X u,y),W u)
  have hp : HasDerivAt (fun v ↦ (X v,y)) ((0,0) : ℝ × ℝ) u := hX.prodMk (hasDerivAt_const u y)
  have hpW : HasDerivAt (fun v ↦ ((X v,y),W v)) ((0,0),d) u := hp.prodMk hW
  have hmoving : HasDerivAt (fun v ↦ Q ((X v,y),W v)) (D ((0,0),d)) u :=
    hQ.hasFDerivAt.comp_hasDerivAt_of_eq u hpW rfl
  have hfixed : HasDerivAt (fun v ↦ Q ((X u,y),W v)) (D ((0,0),d)) u :=
    hQ.hasFDerivAt.comp_hasDerivAt_of_eq u (show
      HasDerivAt (fun v ↦ ((X u,y),W v)) ((0,0),d) u from (hasDerivAt_const u (X u,y)).prodMk hW) rfl
  have hloc : (fun v ↦ Q ((X v,y),W v)) =ᶠ[𝓝 u] (fun _ ↦ t^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu,
      hX.continuousAt.eventually (lt_mem_nhds (hXu.symm ▸ hx : 0 < X u))] with v hv hl
    exact (hcurve hl ht hH hv (hlevel v)).2
  have hD : D ((0,0),d) = 0 :=
    (hmoving.congr_of_eventuallyEq hloc.symm).unique (hasDerivAt_const u (t^2))
  have hq := ((scalarSpectralSq_analyticAt hg hk hx hy hboth.1).differentiableAt.hasDerivAt).comp u hW
  have hfixed' : HasDerivAt (fun v ↦ scalarSpectralSq g k x y (W v)) (D ((0,0),d)) u := by
    simpa only [Q,hXu] using hfixed
  have hstat : deriv (scalarSpectralSq g k x y) (W u) = 0 :=
    (mul_eq_zero.mp ((hq.unique hfixed').trans hD)).resolve_right hd.ne'
  have hwe : W u = stationaryPoint g k (x,y) :=
    (existsUnique_positive_stationary hg hk hx hy).unique ⟨hboth.1,hstat⟩
      (stationaryPoint_spec hg hk hx hy)
  change t = Real.sqrt (scalarSpectralSq g k x y (stationaryPoint g k (x,y)))
  rw [← hwe,← hXu,hboth.2,Real.sqrt_sq ht.le]

end Papers.arxiv_2612_50207.SphericalDesign
