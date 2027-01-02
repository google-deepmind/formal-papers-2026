/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreVarianceSlope
public import Papers.arxiv_2612_50207.StationaryCurvature
import Mathlib.Tactic

/-! # Scalar identities for the covariance correction at an outlier -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath

private theorem scaled_marginal_parameter {g x w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 < w) :
    let a := scalarXi g x w
    (1-z g x w)*(1+a) = 1+w ∧ (w+z g x w)*(1+a) = a*(1+w) := by
  intro a
  have ha : 0 < a := (scalarXi_spec hg hx hw.le).1
  have hz := (div_eq_iff (by positivity : 1+a ≠ 0)).mp (scalarXi_spec hg hx hw.le).2.2
  change a - w = z g x w * (1+a) at hz
  constructor
  · linear_combination hz
  · linear_combination -hz

/-- The squared spectral parameter expressed using the scaled marginal traces. -/
theorem outlierCovariance_spectral_sq {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    let a := scalarXi g x w
    let b := scalarXi k y w
    (scalarSpectral g k x y w)^2 = a*b*(1+w)/(w*(1+a)*(1+b)) := by
  intro a b
  have ha : 0 < a := (scalarXi_spec hg hx hw.le).1
  have hb : 0 < b := (scalarXi_spec hk hy hw.le).1
  have hq := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
  change (Real.sqrt (scalarSpectralSq g k x y w))^2 = _
  rw [Real.sq_sqrt hq.le]
  unfold scalarSpectralSq
  have hX := (scaled_marginal_parameter hg hx hw).2
  have hY := (scaled_marginal_parameter hk hy hw).2
  change (w+z g x w)*(1+a) = a*(1+w) at hX
  change (w+z k y w)*(1+b) = b*(1+w) at hY
  rw [← eq_div_iff (by positivity : 1+a ≠ 0)] at hX
  rw [← eq_div_iff (by positivity : 1+b ≠ 0)] at hY
  rw [hX,hY]
  field_simp

/-- The penalty times the marginal slope, expressed in terms of the scaled marginal trace. -/
theorem outlierCovariance_penalty_slope {g x w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 < w) :
    let a := scalarXi g x w
    let p := 1/Real.sqrt ((1+g+x)^2-4*g+4*x*w)
    x*p = 1/(1+a) - (1+w)*p/(1+a)^2 := by
  intro a p
  let D := Real.sqrt ((1+g+x)^2-4*g+4*x*w)
  have ha : 0 < a := (scalarXi_spec hg hx hw.le).1
  have hD : 0 < D := Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.le).1
  have hZ : D = 1+g+x-2*z g x w := by dsimp [D,z]; ring
  have hag : a*x = g-z g x w := div_mul_cancel₀ _ hx.ne'
  have heq : D = x*(1+a)+(1-z g x w) := by rw [hZ]; linear_combination -hag
  have hm := (scaled_marginal_parameter hg hx hw).1
  change (1-z g x w)*(1+a) = 1+w at hm
  change x*(1/D) = 1/(1+a)-(1+w)*(1/D)/(1+a)^2
  field_simp
  linear_combination -(1+a)*heq-hm

private theorem marginal_weight_in_scaled_trace {g x w : ℝ}
    (hg : 0 < g) (hx : 0 < x) (hw : 0 < w) :
    let a := scalarXi g x w
    let p := 1/Real.sqrt ((1+g+x)^2-4*g+4*x*w)
    marginalSlopeWeight g x w = w*(1+w)*p/(a*(1+a)) := by
  intro a p
  let Z := z g x w
  let D := Real.sqrt ((1+g+x)^2-4*g+4*x*w)
  have hD : 0 < D := Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.le).1
  have ha : 0 < a := (scalarXi_spec hg hx hw.le).1
  have hZ : 0 < 1-Z := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1
  have hwZ : w+Z = a*(1-Z) := ((eq_div_iff hZ.ne').mp (scalarXi_spec hg hx hw.le).2.1).symm
  have h1 : 1-Z = (1+w)/(1+a) :=
    (eq_div_iff (by positivity)).mpr (scaled_marginal_parameter hg hx hw).1
  change w*(1-Z)^2/((w+Z)*D) = w*(1+w)*(1/D)/(a*(1+a))
  rw [hwZ,h1]
  field_simp

/-- The two logarithmic slopes give a linear balance between the marginal contributions. -/
theorem outlierCovariance_slope_balance {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    let a := scalarXi g x w
    let b := scalarXi k y w
    let p := 1/Real.sqrt ((1+g+x)^2-4*g+4*x*w)
    let q := 1/Real.sqrt ((1+k+y)^2-4*k+4*y*w)
    let d := deriv (fun v ↦ Real.log (scalarSpectralSq g k x y v)) w /
      deriv (fun v ↦ Real.log (scalarCriticalSquaredCorrelation g k x y v)) w
    d*(1+2*w-w*(1+w)*(p/(1+a)+q/(1+b))) =
      1-w*(1+w)*(p/(a*(1+a))+q/(b*(1+b))) := by
  intro a b p q d
  let B := w*(1+w)
  let X := marginalSlopeWeight g x w
  let Y := marginalSlopeWeight k y w
  let T := marginalSlopeTerm g x w
  let U := marginalSlopeTerm k y w
  let Q := scalarSpectralSq g k x y
  let L := fun v ↦ Real.log (Q v)
  let R := fun v ↦ Real.log (scalarCriticalSquaredCorrelation g k x y v)
  have ha : 0 < a := (scalarXi_spec hg hx hw.le).1
  have hb : 0 < b := (scalarXi_spec hk hy hw.le).1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hQ : 0 < Q w := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
  obtain ⟨hEx,hTx,hidX⟩ := marginal_slope_identities hg hx hw
  obtain ⟨hEy,hTy,hidY⟩ := marginal_slope_identities hk hy hw
  have hder := q_derivative hg hk hx hy hw
  have hq : deriv Q w = Q w/B*(X+Y-1) := by simpa only [hEx,hEy] using hder.deriv
  have hL : deriv L w = (X+Y-1)/B := by
    change deriv (fun v ↦ Real.log (Q v)) w = _
    rw [deriv.log (f := Q) hder.differentiableAt hQ.ne',hq]
    field_simp
  have hR : deriv R w = -(1+T+U)/B := by
    rw [show deriv R w = _ from
      (log_scalarCriticalSquaredCorrelation_hasDerivAt (p := (x,y)) hg hk hx hy hw).1.deriv]
    dsimp only [T,U,B,marginalSlopeTerm]
    have hxD := Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.le).1
    have hyD := Real.sqrt_pos.mpr (scalar_root_spec hk hy hw.le).1
    have hxZ := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1
    have hyZ := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1
    have h1 : 0 < 1+w := by positivity
    field_simp
    ring
  have hT : 0 < 1+T+U := by change 0 < 1+marginalSlopeTerm g x w+marginalSlopeTerm k y w; positivity
  have hd : d*(1+T+U) = 1-X-Y := by
    change (deriv L w / deriv R w)*_ = _
    rw [hL,hR]
    field_simp
    ring
  have hX : X = B*p/(a*(1+a)) := marginal_weight_in_scaled_trace hg hx hw
  have hY : Y = B*q/(b*(1+b)) := marginal_weight_in_scaled_trace hk hy hw
  change T+a*X=w at hidX
  change U+b*Y=w at hidY
  have hax : a*X=B*(p/(1+a)) := by rw [hX]; field_simp
  have hby : b*Y=B*(q/(1+b)) := by rw [hY]; field_simp
  rw [hax] at hidX
  rw [hby] at hidY
  have hsum : 1+2*w-B*(p/(1+a)+q/(1+b))=1+T+U := by linear_combination -hidX-hidY
  change d*(1+2*w-B*(p/(1+a)+q/(1+b)))=1-B*(p/(a*(1+a))+q/(b*(1+b)))
  rw [hsum,hd,hX,hY]
  ring

end Papers.arxiv_2612_50207.SphericalDesign
