/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PenaltyPartial
public import Papers.arxiv_2612_50207.SphericalDysonScalar
public import Papers.arxiv_2612_50207.OutlierCoordinate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Fixed-coordinate penalty derivatives of the two scalar performance functions -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath

/-- At fixed scalar coordinate, increasing the penalty decreases the smaller quadratic root. -/
theorem z_hasDerivAt_penalty {g x w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 < w) :
    HasDerivAt (fun a ↦ z g a w)
      (-(w + z g x w)/Real.sqrt ((1+g+x)^2-4*g+4*x*w)) x := by
  let A := fun a : ℝ ↦ 1+g+a
  let T := fun a : ℝ ↦ (A a)^2-4*g+4*a*w
  have hd : 0 < T x := (scalar_root_spec hg hx hw.le).1
  have hA : HasDerivAt A 1 x := (hasDerivAt_id x).const_add (1+g)
  have hT : HasDerivAt T (2*A x+4*w) x := by
    convert ((hA.pow 2).sub_const (4*g)).add (((hasDerivAt_id x).const_mul 4).mul_const w)
      using 1 <;> simp [A,T,id,Pi.add_def]
  apply ((hA.sub (hT.sqrt hd.ne')).div_const 2).congr_deriv
  change (1-(2*A x+4*w)/(2*Real.sqrt (T x)))/2 =
    -(w+(A x-Real.sqrt (T x))/2)/Real.sqrt (T x)
  field_simp [(Real.sqrt_pos.mpr hd).ne']
  ring

private theorem log_partials_first {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    let D := Real.sqrt ((1+g+x)^2-4*g+4*x*w)
    deriv (fun a ↦ Real.log (scalarSpectralSq g k a y w)) x = -1/D ∧
    deriv (fun a ↦ Real.log (scalarCriticalSquaredCorrelation g k a y w)) x =
      -scalarXi g x w/D := by
  intro D
  let X := z g x w
  let Y := z k y w
  have hD : 0 < D := Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.le).1
  have hX : 0 < 1-X := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1
  have hY : 0 < 1-Y := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1
  obtain ⟨hpX,hξ,_⟩ := scalarXi_spec hg hx hw.le
  obtain ⟨hpY,hζ,_⟩ := scalarXi_spec hk hy hw.le
  have hK : 0 < w+X := by
    rw [hξ] at hpX
    exact (div_pos_iff_of_pos_right hX).mp hpX
  have hK' : 0 < w+Y := by
    rw [hζ] at hpY
    exact (div_pos_iff_of_pos_right hY).mp hpY
  have hz : HasDerivAt (fun a ↦ z g a w) (-(w+X)/D) x := z_hasDerivAt_penalty hg hx hw
  have hB : 0 < w*(1+w) := mul_pos hw (by linarith)
  have hN : 0 < g*k*(1+w) := mul_pos (mul_pos hg hk) (by linarith)
  have hDen : 0 < w*(1-X)*(1-Y) := mul_pos (mul_pos hw hX) hY
  constructor
  · have hq := (((hz.const_add w).mul_const (w+Y)).div_const (w*(1+w))).log
      (div_pos (mul_pos hK hK') hB).ne'
    apply (hq.congr_deriv ?_).deriv
    change ((-(w+X)/D)*(w+Y)/(w*(1+w)))/((w+X)*(w+Y)/(w*(1+w))) = -1/D
    field_simp [hK.ne',hK'.ne',hD.ne',hw.ne',(show 0 < 1+w by linarith).ne']
  · have hr := ((hasDerivAt_const x (g*k*(1+w))).fun_div
      (((hz.const_sub 1).const_mul w).mul_const (1-Y)) hDen.ne').log (div_pos hN hDen).ne'
    apply (hr.congr_deriv ?_).deriv
    change ((0 * (w*(1-X)*(1-Y)) - (g*k*(1+w))*(w*(-(-(w+X)/D))*(1-Y))) /
      (w*(1-X)*(1-Y))^2)/(g*k*(1+w)/(w*(1-X)*(1-Y))) = -scalarXi g x w/D
    rw [hξ]
    change _ = -((w+X)/(1-X))/D
    field_simp [hg.ne',hk.ne',hw.ne',hX.ne',hY.ne',hD.ne',(show 0 < 1+w by linarith).ne']
    ring

/-- The ordinary penalty derivatives of log q and log r_c at fixed w, written in terms of
the marginal discriminant and scaled trace for the differentiated view. -/
theorem marginal_log_partials (j : Bool) {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    let γ := if j then k else g
    let l := if j then p.2 else p.1
    let D := Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)
    penaltyPartial j (fun z ↦ Real.log (scalarSpectralSq g k z.1 z.2 w)) p = -1/D ∧
      penaltyPartial j (fun z ↦ Real.log (scalarCriticalSquaredCorrelation g k z.1 z.2 w)) p =
        -scalarXi γ l w/D := by
  cases j
  · exact log_partials_first hg hk hx hy hw
  · have hq (a : ℝ) : scalarSpectralSq g k p.1 a w = scalarSpectralSq k g a p.1 w := by
      unfold scalarSpectralSq
      ring
    have hr (a : ℝ) : scalarCriticalSquaredCorrelation g k p.1 a w =
        scalarCriticalSquaredCorrelation k g a p.1 w := by
      unfold scalarCriticalSquaredCorrelation
      ring
    simpa only [penaltyPartial,ite_true,hq,hr] using
      (show deriv (fun a ↦ Real.log (scalarSpectralSq k g a p.1 w)) p.2 = _ ∧
        deriv (fun a ↦ Real.log (scalarCriticalSquaredCorrelation k g a p.1 w)) p.2 = _
        from log_partials_first hk hg hy hx hw)

end Papers.arxiv_2612_50207.SphericalDesign
