/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CriticalCorrelationDerivative
public import Papers.arxiv_2612_50207.StationaryCurvature
import Mathlib.Tactic

/-! # The logarithmic derivatives in the informative variance formula -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath Set

/-- The marginal weight in the derivative of log q, written using the smaller quadratic root. -/
noncomputable def marginalSlopeWeight (g l w : ℝ) : ℝ :=
  w*(1-z g l w)^2/((w+z g l w)*Real.sqrt ((1+g+l)^2-4*g+4*l*w))

/-- The marginal term in −w(1+w) times the derivative of log r_c. -/
noncomputable def marginalSlopeTerm (g l w : ℝ) : ℝ :=
  w*(1+w)*l/(Real.sqrt ((1+g+l)^2-4*g+4*l*w)*(1-z g l w))

theorem marginal_slope_identities {g l w : ℝ} (hg : 0 < g) (hl : 0 < l) (hw : 0 < w) :
    weight g l w = marginalSlopeWeight g l w ∧ 0 < marginalSlopeTerm g l w ∧
    marginalSlopeTerm g l w + scalarXi g l w * marginalSlopeWeight g l w = w := by
  let Z := z g l w
  let D := Real.sqrt ((1+g+l)^2-4*g+4*l*w)
  obtain ⟨hΔ,hz,hr⟩ := scalar_root_spec hg hl hw.le
  change l*(w+Z) = (g-Z)*(1-Z) at hr
  have hd : 0 < D := Real.sqrt_pos.mpr hΔ
  have ha : 0 < 1-Z := sub_pos.mpr (lt_min_iff.mp hz).1
  obtain ⟨hξ,hxi,_⟩ := scalarXi_spec hg hl hw.le
  change scalarXi g l w = (w+Z)/(1-Z) at hxi
  have hplus : 0 < w+Z := (div_pos_iff_of_pos_right ha).mp (hxi ▸ hξ)
  have h1 : 0 < 1+w := by linarith only [hw]
  have hdZ : D = 1+g+l-2*Z := by dsimp [Z,D,z]; ring
  have hprod : (w+Z)*D = w*(1-Z)^2+(1+w)*(g-Z^2) := by
    rw [hdZ]
    linear_combination hr
  have hnum : (1-Z)*D - (1+w)*l = (1-Z)^2 := by
    rw [hdZ]
    linear_combination -hr
  have hs : scale w + diagRatio g l w = (w+Z)*D/((1+w)*(1-Z)^2) := by
    change w/(1+w)+(g-Z^2)/(1-Z)^2 = _
    rw [hprod]
    field_simp
  change weight g l w = w*(1-Z)^2/((w+Z)*D) ∧ 0 < w*(1+w)*l/(D*(1-Z)) ∧
    w*(1+w)*l/(D*(1-Z)) + scalarXi g l w * (w*(1-Z)^2/((w+Z)*D)) = w
  refine ⟨?_,div_pos (mul_pos (mul_pos hw h1) hl) (mul_pos hd ha),?_⟩
  · unfold weight
    rw [hs]
    unfold scale
    field_simp
  · rw [hxi]
    calc
      _ = w * (((1+w)*l + (1-Z)^2)/((1-Z)*D)) := by field_simp
      _ = w := by rw [show (1+w)*l + (1-Z)^2 = (1-Z)*D by linarith only [hnum],
        div_self (mul_ne_zero ha.ne' hd.ne'),mul_one]

/-- Rewriting L_w/R_w before the stationary point isolates the opposite view's
contribution to the numerator of the informative variance. -/
theorem scoreVarianceSlope_spec (j : Bool) {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hw : w ∈ Ioo 0 (stationaryPoint g k (x,y))) :
    let i := if j then (k,y) else (g,x)
    let o := if j then (g,x) else (k,y)
    let ξ := scalarXi i.1 i.2 w
    let E := marginalSlopeWeight o.1 o.2 w
    let T := marginalSlopeTerm o.1 o.2 w
    let A := 1 + marginalSlopeTerm g x w + marginalSlopeTerm k y w
    let L := fun v ↦ Real.log (scalarSpectralSq g k x y v)
    let R := fun v ↦ Real.log (scalarCriticalSquaredCorrelation g k x y v)
    E < 1 ∧ 0 < A ∧ 1-ξ*(deriv L w / deriv R w) = (1+w+T-ξ*(1-E))/A := by
  intro i o ξ E T A L R
  let B := w*(1+w)
  have hB : 0 < B := mul_pos hw.1 (by linarith only [hw.1])
  obtain ⟨hEx,hTx,hidX⟩ := marginal_slope_identities hg hx hw.1
  obtain ⟨hEy,hTy,hidY⟩ := marginal_slope_identities hk hy hw.1
  have hA : 0 < A := by dsimp only [A]; positivity
  let Q := scalarSpectralSq g k x y
  have hQ : 0 < Q w := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw.1).1
  obtain ⟨e,he,hleft,_⟩ := exists_stationary_deriv_sign hg hk hx hy
  have hw' : w ∈ Ioo 0 e := (show stationaryPoint g k (x,y) = e from he.csInf_eq) ▸ hw
  have hder := q_derivative hg hk hx hy hw.1
  have hq : deriv Q w = Q w/B*(marginalSlopeWeight g x w + marginalSlopeWeight k y w - 1) := by
    simpa only [hEx,hEy] using hder.deriv
  have hneg : marginalSlopeWeight g x w + marginalSlopeWeight k y w - 1 < 0 :=
    neg_of_mul_neg_right (hq ▸ hleft w hw') (div_pos hQ hB).le
  have hxpos := hEx ▸ (marginal hg hx hw.1).2.2.1
  have hypos := hEy ▸ (marginal hk hy hw.1).2.2.1
  have hL : deriv L w = (marginalSlopeWeight g x w+marginalSlopeWeight k y w-1)/B := by
    change deriv (fun v ↦ Real.log (Q v)) w = _
    rw [deriv.log (f := Q) hder.differentiableAt hQ.ne', hq]
    field_simp
  have hR : deriv R w = -A/B := by
    change deriv (fun v ↦ Real.log (scalarCriticalSquaredCorrelation g k x y v)) w = _
    rw [(log_scalarCriticalSquaredCorrelation_hasDerivAt (p := (x,y)) hg hk hx hy hw.1).1.deriv]
    dsimp only [A,B,marginalSlopeTerm]
    have hxD := Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.1.le).1
    have hyD := Real.sqrt_pos.mpr (scalar_root_spec hk hy hw.1.le).1
    have hxZ := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.1.le).2.1).1
    have hyZ := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.1.le).2.1).1
    have hw₀ := hw.1
    have h1 : 0 < 1+w := by linarith
    field_simp
    ring
  have hratio : deriv L w / deriv R w =
      (1-marginalSlopeWeight g x w-marginalSlopeWeight k y w)/A := by
    rw [hL,hR]; field_simp; ring
  rw [hratio,eq_div_iff hA.ne']
  have hfinish (ξ₀ E₀ E₁ T₀ T₁ : ℝ)
      (h : T₀+ξ₀*E₀ = w) (hden : A = 1+T₀+T₁) :
      (1-ξ₀*((1-E₀-E₁)/A))*A = 1+w+T₁-ξ₀*(1-E₁) := by
    rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hA.ne',hden]
    linear_combination h
  cases j
  · exact ⟨by change marginalSlopeWeight k y w < 1; linarith only [hxpos,hneg],hA,
      hfinish _ _ _ _ _ hidX rfl⟩
  · refine ⟨by change marginalSlopeWeight g x w < 1; linarith only [hypos,hneg],hA,?_⟩
    rw [show 1-marginalSlopeWeight g x w-marginalSlopeWeight k y w =
      1-marginalSlopeWeight k y w-marginalSlopeWeight g x w by ring]
    exact hfinish _ _ _ _ _ hidY (by
      change 1 + marginalSlopeTerm g x w + marginalSlopeTerm k y w =
        1 + marginalSlopeTerm k y w + marginalSlopeTerm g x w
      ring)

end Papers.arxiv_2612_50207.SphericalDesign
