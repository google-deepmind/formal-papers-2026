/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierSignalResidue
public import Papers.arxiv_2612_50207.OutlierSchurSimpleZero
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Derivative of the informative Schur determinant in spectral coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix Set
open scoped Topology

/-- Differentiating the signal determinant along the exterior branch at the outlier
leaves only the derivative of the critical correlation. The log spectral derivative
converts the derivative in the spectral parameter to one in the scalar coordinate. -/
theorem outlierSignalSchur_det_deriv_mul_logSpectral {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let w := performanceCoordinate g k ρ (x,y)
    let s := scalarSpectral g k x y w
    let z := exteriorTracePair g k x y s
    let L := fun a ↦ Real.log (scalarSpectralSq g k x y a)
    let R := fun a ↦ Real.log (scalarCriticalSquaredCorrelation g k x y a)
    deriv (fun t ↦ (outlierSignalSchur g k x y ρ t).det) s * (s * deriv L w / 2) =
      (ρ^2 * deriv R w) * (w / (z.1*z.2))^2 := by
  intro w s z L R
  let T := scalarSpectral g k x y
  let Q := scalarSpectralSq g k x y
  let C := scalarCriticalSquaredCorrelation g k x y
  let det := fun t ↦ (outlierSignalSchur g k x y ρ t).det
  let traces := fun a ↦ exteriorTracePair g k x y (T a)
  let scale := fun a : ℝ ↦ (a / ((traces a).1*(traces a).2))^2
  obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy hsup
  change C w = ρ^2 at hr
  obtain ⟨hs,_,hd,_,_⟩ := outlierSignalSchur_simple_zero hg hk hx hy hsup
  have dT := scalarSpectral_hasDerivAt hg hk hx hy hw.1
  have dQ := (scalarSpectralSq_analyticAt hg hk hx hy hw.1).differentiableAt
  have hspos : 0 < s := (scalar_dyson_solution hg hk hx hy hw.1).1
  have hsq : s^2 = Q w := Real.sq_sqrt (Real.sqrt_pos.mp hspos).le
  have logT : HasDerivAt T (s * deriv L w / 2) w := by
    have dl : deriv L w = deriv Q w / Q w := (dQ.hasDerivAt.log (Real.sqrt_pos.mp hspos).ne').deriv
    apply dT.congr_deriv
    change deriv Q w / (2*s) = s * deriv L w / 2
    rw [dl, ← hsq]
    field_simp [hspos.ne']
  have dC : DifferentiableAt ℝ C w := differentiableAt_of_deriv_ne_zero
    (scalarCriticalSquaredCorrelation_deriv_neg (p := (x,y)) hg hk hx hy hw.1).ne
  have hpos : 0 < C w := div_pos (mul_pos (mul_pos hg hk) (by linarith only [hw.1]))
    (mul_pos (mul_pos hw.1 (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.1.le).2.1).1))
      (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.1.le).2.1).1))
  have dlogR : deriv C w = ρ^2 * deriv R w := by
    have dr : deriv R w = deriv C w / C w := (dC.hasDerivAt.log hpos.ne').deriv
    rw [dr, ← hr]
    field_simp [hpos.ne']
  have dtr : DifferentiableAt ℝ traces w :=
    (exteriorTracePair_analyticAt hg hk hx hy hs).differentiableAt.comp w dT.differentiableAt
  obtain ⟨hu,hv,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy hs
  have dscale : DifferentiableAt ℝ scale w :=
    (differentiableAt_id.div (dtr.fst.mul dtr.snd) (mul_pos hu hv).ne').pow 2
  have heq : (fun a ↦ det (T a)) =ᶠ[𝓝 w] fun a ↦ (C a - ρ^2)*scale a := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2, dT.continuousAt.eventually (lt_mem_nhds hs)] with a ha hTa
    have hinv : exteriorScalarInverse g k (x,y) (T a) = a :=
      (existsUnique_exterior_scalar hg hk hx hy hTa).unique
        (exteriorScalarInverse_spec hg hk hx hy hTa) ⟨ha,rfl⟩
    change exteriorScalarInverse g k (x,y) (scalarSpectral g k x y a) = a at hinv
    simpa only [hinv] using exterior_det_factor hg hk hx hy hTa ρ
  have hleft := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt.comp w logT
  have hright := (dC.hasDerivAt.sub_const (ρ^2)).fun_mul dscale.hasDerivAt
  have h := hleft.unique (hright.congr_of_eventuallyEq heq)
  change deriv det s * (s * deriv L w / 2) =
    deriv C w * scale w + (C w - ρ^2) * deriv scale w at h
  simpa only [dlogR, show C w = ρ^2 from hr, sub_self, zero_mul, add_zero] using h

end Papers.arxiv_2612_50207.SphericalDesign
