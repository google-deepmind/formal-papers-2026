/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CriticalCorrelationDerivative
public import Papers.arxiv_2612_50207.OutlierSchurSigns
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # The scaled inverse signal Schur complement at the noise edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix Set
open scoped Topology
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem inverse_trace_formula {g k u v w ρ r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : r = g*k*u*v/w^2)
    (hgap : ρ^2 < r) :
    let b := -ρ*w/(u*v)
    ((!![g/u,b;b,k/v] : Two)⁻¹).trace = ((g/u+k/v)*(u*v/w)^2)/(r-ρ^2) := by
  intro b
  have hd : (!![g/u,b;b,k/v] : Two).det = (r-ρ^2)*(w/(u*v))^2 := by
    simp only [Matrix.det_fin_two_of]
    rw [hr]
    dsimp only [b]
    field_simp
  rw [Matrix.inv_def, trace_smul, Ring.inverse_eq_inv, adjugate_fin_two_of, hd]
  simp only [Matrix.trace, Fin.sum_univ_two, diag_apply, smul_eq_mul]
  change ((r-ρ^2)*(w/(u*v))^2)⁻¹ * (k/v+g/u) = _
  field_simp [hu.ne',hv.ne',hw.ne',(sub_pos.mpr hgap).ne']
  ring

/-- At or below the detection threshold one can test at a strictly exterior level
where the edge distance times the inverse Schur trace is arbitrarily small. -/
theorem exists_exterior_scaled_inverse_trace_lt {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, (candidateEdgeValues g k (x,y)).1 < t ∧
      (let z := exteriorTracePair g k x y t
       let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
       (t - (candidateEdgeValues g k (x,y)).1) * ((!![g/z.1,b;b,k/z.2] : Two)⁻¹).trace < ε) := by
  let W := stationaryPoint g k (x,y)
  let T := scalarSpectral g k x y
  let R := scalarCriticalSquaredCorrelation g k x y
  let u (w : ℝ) := scalarXi g x w / T w
  let v (w : ℝ) := scalarXi k y w / T w
  let A (w : ℝ) := (g/u w+k/v w)*(u w*v w/w)^2
  obtain ⟨hW,hstat⟩ := stationaryPoint_spec (p := (x,y)) hg hk hx hy
  have hdT : HasDerivAt T 0 W := by
    simpa only [hstat,zero_div] using scalarSpectral_hasDerivAt hg hk hx hy hW
  have hR' : deriv R W < 0 := scalarCriticalSquaredCorrelation_deriv_neg (p := (x,y)) hg hk hx hy hW
  have hdR : DifferentiableAt ℝ R W :=
    (scalarCriticalSquaredCorrelation_joint_analyticAt (p := (x,y)) hg hk hx hy hW).differentiableAt.comp W
      (f := fun a : ℝ ↦ ((x,y), a)) (by fun_prop)
  obtain ⟨hT₀,hu₀,hv₀,_⟩ := scalar_dyson_solution hg hk hx hy hW
  have cu : ContinuousAt u W :=
    (scalarXi_hasDerivAt hg hx hW.le).continuousAt.div hdT.continuousAt hT₀.ne'
  have cv : ContinuousAt v W :=
    (scalarXi_hasDerivAt hk hy hW.le).continuousAt.div hdT.continuousAt hT₀.ne'
  have cA : ContinuousAt A W :=
    ((continuousAt_const.div cu hu₀.ne').add (continuousAt_const.div cv hv₀.ne')).mul
      (((cu.mul cv).div continuousAt_id hW.ne').pow 2)
  -- The spectral level has zero derivative at W, while the critical correlation
  -- has strictly negative derivative. Their secant ratio therefore tends to zero.
  have lim : Tendsto (fun w ↦ (slope T W w / slope R W w) * A w) (𝓝[<] W) (𝓝 0) := by
    have h := ((hdT.tendsto_slope.div hdR.hasDerivAt.tendsto_slope hR'.ne).mul
      (cA.tendsto.mono_left nhdsWithin_le_nhds)).mono_left (nhdsLT_le_nhdsNE W)
    simpa only [zero_div,zero_mul, Pi.div_apply] using h
  have near : ∀ᶠ w in 𝓝[<] W, w ∈ Ioo 0 W := Ioo_mem_nhdsLT hW
  obtain ⟨w,hw,hsmall⟩ := (near.and
    (lim.eventually_lt_const hε)).exists
  have hr : R W < R w := scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy
    hw.1 hW hw.2
  have hrp : 0 ≤ R w := (sq_nonneg ρ).trans (hsub.trans hr.le)
  have ht : (candidateEdgeValues g k (x,y)).1 < T w :=
    (outlier_schur_signs hg hk hx hy hw (Real.sq_sqrt hrp).symm).1
  have hWi : exteriorScalarInverse g k (x,y) (T w) = w :=
    (existsUnique_exterior_scalar hg hk hx hy ht).unique (exteriorScalarInverse_spec hg hk hx hy ht)
      ⟨hw,rfl⟩
  have hpair : exteriorTracePair g k x y (T w) = (u w,v w) := by
    change (scalarXi g x _ / T w, scalarXi k y _ / T w) = _
    rw [hWi]
  obtain ⟨htw,huw,hvw,hD,hparam⟩ := scalar_dyson_solution hg hk hx hy hw.1
  have hrc : R w = g*k*u w*v w/w^2 :=
    (hD.critical_eq_scalar hparam hg hk hx hy htw huw hvw hw.1).symm
  refine ⟨T w, ht, ?_⟩
  rw [hpair,hWi]
  change (T w-T W) * ((!![g/u w,-ρ*w/(u w*v w);-ρ*w/(u w*v w),k/v w] : Two)⁻¹).trace < ε
  have hf : ((!![g/u w,-ρ*w/(u w*v w);-ρ*w/(u w*v w),k/v w] : Two)⁻¹).trace =
      A w / (R w - ρ^2) := inverse_trace_formula huw hvw hw.1 hrc (hsub.trans_lt hr)
  rw [hf]
  have ha : 0 ≤ A w := mul_nonneg ((div_pos hg huw).le.trans
    (le_add_of_nonneg_right (div_pos hk hvw).le)) (sq_nonneg _)
  have hbound : A w/(R w-ρ^2) ≤ A w/(R w-R W) :=
    div_le_div_of_nonneg_left ha (sub_pos.mpr hr) (sub_le_sub_left hsub _)
  apply (mul_le_mul_of_nonneg_left hbound (sub_pos.mpr ht).le).trans_lt
  have hquot : (T w - T W) * (A w / (R w - R W)) =
      slope T W w / slope R W w * A w := by
    rw [slope_def_field,slope_def_field]
    field_simp [(sub_pos.mpr hr).ne', (sub_neg.mpr hw.2).ne]
  exact hquot.trans_lt hsmall

end Papers.arxiv_2612_50207.SphericalDesign
