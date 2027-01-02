/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CriticalCorrelationDerivative
public import Papers.arxiv_2612_50207.OutlierSchurSigns
import Mathlib.Tactic

/-! # The simple zero of the signal Schur determinant above threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix Set
open scoped Topology

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The exterior two-coordinate Schur matrix in the signal directions. -/
noncomputable def outlierSignalSchur (g k x y ρ t : ℝ) : Two :=
  let z := exteriorTracePair g k x y t
  let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
  !![g/z.1,b; b,k/z.2]

theorem exterior_det_factor {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : (candidateEdgeValues g k (x,y)).1 < t) (ρ : ℝ) :
    let w := exteriorScalarInverse g k (x,y) t
    let z := exteriorTracePair g k x y t
    (outlierSignalSchur g k x y ρ t).det =
      (scalarCriticalSquaredCorrelation g k x y w - ρ^2) * (w/(z.1*z.2))^2 := by
  intro w z
  obtain ⟨hu,hv,hD,hparam,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy ht
  have hw : 0 < w := (exteriorScalarInverse_spec hg hk hx hy ht).1.1
  have hr : scalarCriticalSquaredCorrelation g k x y w = g*k*z.1*z.2/w^2 :=
    (hD.critical_eq_scalar hparam hg hk hx hy
      ((candidateEdgeValues_spec hg hk hx hy).1.1.trans ht) hu hv hw).symm
  rw [hr]
  change (!![g/z.1,-ρ*w/(z.1*z.2);-ρ*w/(z.1*z.2),k/z.2] : Two).det = _
  rw [Matrix.det_fin_two_of]
  field_simp [hw.ne',hu.ne',hv.ne']

theorem exterior_inverse_deriv_neg {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : (candidateEdgeValues g k (x,y)).1 < t) :
    deriv (exteriorScalarInverse g k (x,y)) t < 0 := by
  let W := exteriorScalarInverse g k (x,y)
  let T := scalarSpectral g k x y
  obtain ⟨hw,_⟩ := exteriorScalarInverse_spec hg hk hx hy ht
  have ht' : deriv T (W t) < 0 := by
    obtain ⟨a,hmin,hleft,_⟩ := exists_stationary_deriv_sign hg hk hx hy
    rw [show deriv T (W t) = _ from (scalarSpectral_hasDerivAt hg hk hx hy hw.1).deriv]
    exact div_neg_of_neg_of_pos (hleft _ (hmin.csInf_eq ▸ hw))
      (mul_pos (by norm_num) (scalar_dyson_solution hg hk hx hy hw.1).1)
  have d := ((differentiableAt_of_deriv_ne_zero ht'.ne).hasDerivAt.comp t
    ((exteriorScalarInverse_analyticAt hg hk hx hy ht).differentiableAt.hasDerivAt))
  have hlocal : id =ᶠ[𝓝 t] T ∘ W := by
    filter_upwards [lt_mem_nhds ht] with a ha
    exact (exteriorScalarInverse_spec hg hk hx hy ha).2.symm
  have hprod := (d.congr_of_eventuallyEq hlocal).unique (hasDerivAt_id t)
  by_contra! h
  exact (mul_nonpos_of_nonpos_of_nonneg ht'.le h).not_gt (hprod ▸ zero_lt_one)

theorem symmetric_unit_kernel (a b d : ℝ) (ha : 0 < a)
    (hdet : (!![a,b;b,d] : Two).det = 0) :
    ∃ h : Fin 2 → ℝ, h ⬝ᵥ h = 1 ∧ (!![a,b;b,d] : Two) *ᵥ h = 0 ∧
      (b < 0 → 0 < h 0 * h 1) := by
  let L := Real.sqrt (a^2+b^2)
  have hpos : 0 < a^2+b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)
  have hL : 0 < L := Real.sqrt_pos.mpr hpos
  have hsq : L^2 = a^2+b^2 := Real.sq_sqrt hpos.le
  rw [Matrix.det_fin_two_of] at hdet
  refine ⟨![-b/L,a/L], ?_, ?_, fun hb ↦ mul_pos (div_pos (neg_pos.mpr hb) hL) (div_pos ha hL)⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hL.ne']
    nlinarith only [hsq]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp [hL.ne'] <;>
      nlinarith only [hdet]

/-- The informative root is a simple zero of the exterior Schur determinant,
with positive derivative. A unit kernel vector can be chosen with concordant
coordinates for positive population correlation. -/
theorem outlierSignalSchur_simple_zero {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let s := scalarSpectral g k x y (performanceCoordinate g k ρ (x,y))
    let S := outlierSignalSchur g k x y ρ
    (candidateEdgeValues g k (x,y)).1 < s ∧ (S s).det = 0 ∧
      0 < deriv (fun t ↦ (S t).det) s ∧ (∀ i j, DifferentiableAt ℝ (fun t ↦ S t i j) s) ∧
      ∃ h : Fin 2 → ℝ, h ⬝ᵥ h = 1 ∧ S s *ᵥ h = 0 ∧ (0 < ρ → 0 < h 0 * h 1) := by
  intro s S
  let w := performanceCoordinate g k ρ (x,y)
  let W := exteriorScalarInverse g k (x,y)
  let z := exteriorTracePair g k x y
  let R := scalarCriticalSquaredCorrelation g k x y
  let scale (t : ℝ) := (W t/((z t).1*(z t).2))^2
  obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy hsup
  have hs : (candidateEdgeValues g k (x,y)).1 < s := (outlier_schur_signs hg hk hx hy hw hr).1
  have hWs : W s = w :=
    (existsUnique_exterior_scalar hg hk hx hy hs).unique (exteriorScalarInverse_spec hg hk hx hy hs)
      ⟨hw,rfl⟩
  have hR : R (W s) = ρ^2 := hWs ▸ hr
  obtain ⟨hu,hv,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy hs
  have huv : 0 < (z s).1*(z s).2 := mul_pos hu hv
  have hwpos : 0 < W s := hWs ▸ hw.1
  have hz : DifferentiableAt ℝ z s := (exteriorTracePair_analyticAt hg hk hx hy hs).differentiableAt
  have dW : DifferentiableAt ℝ W s := (exteriorScalarInverse_analyticAt hg hk hx hy hs).differentiableAt
  have dA : DifferentiableAt ℝ scale s := (dW.div (hz.fst.mul hz.snd) huv.ne').pow 2
  have hsc : 0 < scale s := sq_pos_of_pos (div_pos hwpos huv)
  have hloc : (fun t ↦ (S t).det) =ᶠ[𝓝 s] fun t ↦ (R (W t)-ρ^2)*scale t := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact exterior_det_factor hg hk hx hy ht ρ
  have hd0 : (S s).det = 0 := hloc.self_of_nhds.trans (by simp only [hR,sub_self,zero_mul])
  have hR' : deriv R (W s) < 0 :=
    scalarCriticalSquaredCorrelation_deriv_neg (p := (x,y)) hg hk hx hy hwpos
  have hW' : deriv W s < 0 := exterior_inverse_deriv_neg hg hk hx hy hs
  have d := (((differentiableAt_of_deriv_ne_zero hR'.ne).hasDerivAt.comp s dW.hasDerivAt).sub_const
    (ρ^2)).fun_mul dA.hasDerivAt
  have hp : 0 < deriv (fun t ↦ (S t).det) s := by
    rw [(d.congr_of_eventuallyEq hloc).deriv]
    change 0 < (deriv R (W s)*deriv W s)*scale s + (R (W s)-ρ^2)*deriv scale s
    rw [hR,sub_self,zero_mul,add_zero]
    exact mul_pos (mul_pos_of_neg_of_neg hR' hW') hsc
  refine ⟨hs,hd0,hp,?_,?_⟩
  · intro i j
    let b (t : ℝ) := -ρ*W t/((z t).1*(z t).2)
    have constD (a : ℝ) : DifferentiableAt ℝ (fun _ : ℝ ↦ a) s := by fun_prop
    have db : DifferentiableAt ℝ b s :=
      ((constD (-ρ)).mul dW).div (hz.fst.mul hz.snd) huv.ne'
    fin_cases i <;> fin_cases j
    · exact (constD g).div hz.fst hu.ne'
    · exact db
    · exact db
    · exact (constD k).div hz.snd hv.ne'
  · obtain ⟨h,hn,hk',hsgn⟩ := symmetric_unit_kernel _ _ _ (div_pos hg hu) hd0
    exact ⟨h,hn,hk',fun hρ ↦ hsgn (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) hwpos) huv)⟩

end Papers.arxiv_2612_50207.SphericalDesign
