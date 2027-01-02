/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SeparatedSmoothing
public import Papers.arxiv_2612_50207.MatrixTraceVariation
public import Papers.arxiv_2612_50207.StieltjesContinuation
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Tactic

/-! # The complex weighted resolvent at fixed bandwidth -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
/-- Compact interval for the transformed spectral coordinate. -/
abbrev cauchyUnitInterval := Icc (0 : ℝ) 1

/-- Compactify the half-line of spectral locations below the edge. Its point at
infinity has cauchyCoordinate zero. -/
noncomputable def cauchyLoc (e x : ℝ) : cauchyUnitInterval :=
  ⟨(1 + max (e-x) 0)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (by linarith only [le_max_right (e-x) 0])⟩

theorem loc_cont (e : ℝ) : Continuous (cauchyLoc e) := by
  apply Continuous.subtype_mk
  exact (continuous_const.add ((continuous_const.sub continuous_id).max continuous_const)).inv₀
    (fun x ↦ ne_of_gt (by dsimp; positivity))

/-- Complex coordinate on the unit interval. -/
noncomputable def cauchyCoordinate : C(cauchyUnitInterval, ℂ) :=
  ⟨fun a ↦ (a.val : ℂ), Complex.continuous_ofReal.comp continuous_subtypeVal⟩

/-- Denominator of the transformed resolvent kernel. -/
noncomputable def cauchyDenom (e : ℝ) (z : ℂ) : C(cauchyUnitInterval, ℂ) :=
  1 + ContinuousMap.const _ (z - e - 1) * cauchyCoordinate

/-- Resolvent kernel expressed in the compact coordinate. -/
noncomputable def cauchyKernel (e : ℝ) (z : ℂ) : C(cauchyUnitInterval, ℂ) :=
  cauchyCoordinate * Ring.inverse (cauchyDenom e z)

private theorem denom_unit (e : ℝ) {z : ℂ} (hz : z.im ≠ 0 ∨ e < z.re) :
    IsUnit (cauchyDenom e z) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro a h
  change 1 + (z - e - 1) * (a.val : ℂ) = 0 at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  rcases hz with hIm | hRe
  · rcases hi with h₁ | h₂
    · exact hIm h₁
    · simp [h₂] at hr
  · nlinarith only [hr, a.property.2, mul_nonneg (sub_nonneg.mpr hRe.le) a.property.1,
      mul_pos (sub_pos.mpr hRe) (lt_of_le_of_ne a.property.1 (by
        intro he
        simp [← he] at hr))]

private theorem kernel_analytic (e : ℝ) {z : ℂ} (hz : z.im ≠ 0 ∨ e < z.re) :
    AnalyticAt ℂ (cauchyKernel e) z := by
  have hconst := (ContinuousLinearMap.const (R := ℂ) (M := ℂ) cauchyUnitInterval).analyticAt
    (z - e - 1)
  have harg : AnalyticAt ℂ (fun w : ℂ ↦ w - e - 1) z :=
    (analyticAt_id.sub analyticAt_const).sub analyticAt_const
  have hd : AnalyticAt ℂ (cauchyDenom e) z :=
    analyticAt_const.add ((AnalyticAt.comp (f := fun w : ℂ ↦ w - e - 1)
      hconst harg).mul analyticAt_const)
  exact analyticAt_const.mul ((analyticOnNhd_inverse (𝕜 := ℂ) _ (denom_unit e hz)).comp hd)

private theorem kernel_at (e : ℝ) {z : ℂ} (hz : z.im ≠ 0 ∨ e < z.re) {x : ℝ} (hx : x ≤ e) :
    cauchyKernel e z (cauchyLoc e x) = (z - x)⁻¹ := by
  let a := cauchyLoc e x
  have ha : (a.val : ℂ) = ((1:ℂ)+(e:ℂ)-x)⁻¹ := by
    dsimp [a, cauchyLoc]
    rw [max_eq_left (sub_nonneg.mpr hx)]
    push_cast
    ring
  have ht : (1:ℂ)+(e:ℂ)-x ≠ 0 := by
    exact_mod_cast (by linarith : (1:ℝ)+e-x ≠ 0)
  have hzx : z - (x:ℂ) ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    subst z
    simp [not_lt.mpr hx] at hz
  have h := congrArg (fun f : C(cauchyUnitInterval, ℂ) ↦ f a)
    (Ring.inverse_mul_cancel _ (denom_unit e hz))
  change Ring.inverse (cauchyDenom e z) a * (1+(z-e-1)*(a.val:ℂ)) = 1 at h
  change (a.val : ℂ) * Ring.inverse (cauchyDenom e z) a = _
  rw [ha] at h ⊢
  field_simp [ht] at h
  field_simp [ht,hzx]
  linear_combination h

/-- Integrate the real part of a continuous function against a matrix entry. -/
noncomputable def cauchyEntryFunctional (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    (e : ℝ) (i j : Fin 2) : C(cauchyUnitInterval, ℂ) →L[ℝ] ℝ := by
  let L := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  let F (f : C(cauchyUnitInterval, ℂ)) (x : ℝ) := (f (cauchyLoc e x)).re
  have hb (f : C(cauchyUnitInterval, ℂ)) (x : ℝ) : ‖F f x‖ ≤ ‖f‖ :=
    (Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm _)
  have hI (f : C(cauchyUnitInterval, ℂ)) : μ.Integrable (F f) :=
    Integrable.of_bound ((Complex.continuous_re.comp (f.continuous.comp
      (loc_cont e))).aestronglyMeasurable) ‖f‖ (.of_forall (hb f))
  let T : C(cauchyUnitInterval, ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ L (∫ᵛ x, F f x ∂•μ)
      map_add' := fun f g ↦ by
        change L (∫ᵛ x, F f x + F g x ∂•μ) = _
        rw [VectorMeasure.integral_fun_add (hI f) (hI g), map_add]
      map_smul' := fun c f ↦ by
        change L (∫ᵛ x, (c • f (cauchyLoc e x)).re ∂•μ) = _
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        change L (∫ᵛ x, c • F f x ∂•μ) = _
        rw [VectorMeasure.integral_fun_smul, map_smul]
        rfl }
  refine T.mkContinuous (‖L‖ * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Two)‖ *
    μ.variation.real univ) fun f ↦ ?_
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := Two)) (.of_forall (hb f))
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring))

/-- The negative weighted Cauchy transform in the complement of the real half-line
ending at the edge. The input measure is real and matrix-valued. -/
noncomputable def weightedCauchyEntry (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    (e : ℝ) (i j : Fin 2) (z : ℂ) : ℂ :=
  - StrongDual.extendRCLike (𝕜 := ℂ) (cauchyEntryFunctional μ e i j) (cauchyKernel e z)

theorem analyticAt_weightedCauchyEntry (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    (e : ℝ) (i j : Fin 2) {z : ℂ} (hz : z.im ≠ 0 ∨ e < z.re) :
    AnalyticAt ℂ (weightedCauchyEntry μ e i j) z :=
  ((StrongDual.extendRCLike (𝕜 := ℂ) (cauchyEntryFunctional μ e i j)).analyticAt _ |>.comp
    (kernel_analytic e hz)).neg

/-- The real part at an upper half-plane argument is precisely the smoothed
spectral integral, also when its real part lies at the edge. -/
theorem weightedCauchyEntry_re (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    {e : ℝ} (hsupp : ∀ᵐ x ∂μ.variation, x ≤ e) (i j : Fin 2) (s : ℝ) {η : ℝ} (hη : 0 < η) :
    (weightedCauchyEntry μ e i j (s + η * Complex.I)).re =
      (-(∫ᵛ x, smoothedInverseWeight η (s-x) ∂•μ)) i j := by
  have hz : ((s:ℂ) + η*Complex.I).im ≠ 0 := by simpa using hη.ne'
  unfold weightedCauchyEntry
  rw [Complex.neg_re]
  rw [← RCLike.re_eq_complex_re, StrongDual.re_extendRCLike_apply]
  change -( (∫ᵛ x, (cauchyKernel e (s+η*Complex.I) (cauchyLoc e x)).re ∂•μ) i j) = _
  apply congrArg (fun A : Two ↦ -(A i j))
  apply VectorMeasure.integral_congr_ae
  filter_upwards [hsupp] with x hx
  rw [kernel_at e (Or.inl hz) hx, Complex.inv_re, smoothedInverseWeight,
    Complex.normSq_apply]
  simp
  ring

/-- On the real exterior the transform equals the ordinary negative resolvent integral. -/
theorem weightedCauchyEntry_real (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    {e : ℝ} (hsupp : ∀ᵐ x ∂μ.variation, x ≤ e) (i j : Fin 2) {t : ℝ} (ht : e < t) :
    weightedCauchyEntry μ e i j t = ↑((-(∫ᵛ x, (t-x)⁻¹ ∂•μ)) i j) := by
  have hz : ((t:ℂ).im ≠ 0 ∨ e < (t:ℂ).re) := Or.inr ht
  rw [weightedCauchyEntry, StrongDual.extendRCLike_apply]
  have h₁ : (cauchyEntryFunctional μ e i j) (cauchyKernel e t) = (∫ᵛ x, (t-x)⁻¹ ∂•μ) i j := by
    change (∫ᵛ x, (cauchyKernel e t (cauchyLoc e x)).re ∂•μ) i j = _
    apply congrArg (fun A : Two ↦ A i j)
    apply VectorMeasure.integral_congr_ae
    filter_upwards [hsupp] with x hx
    simp [kernel_at e hz hx, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
  have h₂ : (cauchyEntryFunctional μ e i j) ((RCLike.I : ℂ) • cauchyKernel e t) = 0 := by
    change (∫ᵛ x, (Complex.I * cauchyKernel e t (cauchyLoc e x)).re ∂•μ) i j = 0
    have hfun : (fun x ↦ (Complex.I * cauchyKernel e t (cauchyLoc e x)).re) =ᵐ[μ.variation] 0 := by
      filter_upwards [hsupp] with x hx
      simp [kernel_at e hz hx, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
    rw [VectorMeasure.integral_congr_ae hfun]
    simp
  rw [h₁,h₂]
  simp

/-- Any analytic continuation of the exterior weighted Schur trace has the measured
real part at a positive bandwidth. Agreement along a single real interval suffices. -/
theorem fixedBandwidth_eq_re_of_analytic_continuation
    (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation] {e : ℝ}
    (hsupp : ∀ᵐ x ∂μ.variation, x ≤ e) (i j : Fin 2) {D : Set ℂ}
    (hD : IsPreconnected D) (hd : ∀ z ∈ D, z.im ≠ 0 ∨ e < z.re)
    {r : ℝ} (her : e < r) (hr : (r : ℂ) ∈ D)
    (G : ℂ → ℂ) (ha : AnalyticOnNhd ℂ G D)
    (hext : ∀ᶠ t : ℝ in 𝓝[>] r, G t = ↑((-(∫ᵛ x, (t-x)⁻¹ ∂•μ)) i j))
    (s : ℝ) {η : ℝ} (hη : 0 < η) (hz : (s:ℂ) + η * Complex.I ∈ D) :
    (-(∫ᵛ x, smoothedInverseWeight η (s-x) ∂•μ)) i j = (G (s + η * Complex.I)).re := by
  have inc : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[>] r) (𝓝[≠] (r:ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t (ht : r < t) ↦ by simpa using ht.ne')
  have hfreq : ∃ᶠ z in 𝓝[≠] (r:ℂ), G z = weightedCauchyEntry μ e i j z := by
    apply inc.frequently
    apply Filter.Eventually.frequently
    filter_upwards [hext,self_mem_nhdsWithin] with t ht (hrt : r < t)
    exact ht.trans (weightedCauchyEntry_real μ hsupp i j (her.trans hrt)).symm
  have hEq := ha.eqOn_of_preconnected_of_frequently_eq
    (fun z h ↦ analyticAt_weightedCauchyEntry μ e i j (hd z h)) hD hr hfreq hz
  rw [hEq,weightedCauchyEntry_re μ hsupp i j s hη]

end Papers.arxiv_2612_50207.SphericalDesign
