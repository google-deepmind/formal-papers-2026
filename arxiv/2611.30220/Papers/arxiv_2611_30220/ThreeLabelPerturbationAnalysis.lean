/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.FixedMarginalTable
public import Papers.arxiv_2611_30220.PerturbationCoefficient

/-! The determinant representation and quartic remainder for the three-label perturbation. -/
public section
noncomputable section
open Matrix MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Papers.arxiv_2611_30220.ThreeLabelPerturbation
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.Representations
open Papers.arxiv_2611_30220.ConditionalContinuity (diagonal_integrand)

/-- Spectrum of the average signal state at perturbation `e`. -/
@[expose] def spectrum (e : ℝ) : Fin 3 → ℝ := ![2/3, 1/6+e, 1/6-e]
/-- Subentropy at the unperturbed spectrum minus subentropy at the perturbed spectrum. -/
@[expose] def spectralDifference (e : ℝ) :=
    classicalSubentropy (spectrum 0) - classicalSubentropy (spectrum e)
/-- The rational integrand for the scaled subentropy difference. -/
@[expose] def integrand (e t : ℝ) := 1 / ((1+2*t/3)*(1+t/6)^2*((1+t/6)^2 - t^2*e^2))
/-- The leading coefficient of the three-label subentropy difference. -/
@[expose] def alpha : ℝ := (256*Real.log 2-150)/27

theorem spectrum_probability {e : ℝ} (he : |e| ≤
    1 / 6) : spectrum e ∈ Set.range (simplexCoordinates (Fin 3)) := by
  obtain ⟨lo,hi⟩ := abs_le.mp he
  apply mem_simplexWeights.mpr
  constructor
  · intro i
    fin_cases i <;> simp only [spectrum, one_div, Fin.zero_eta, Fin.isValue, cons_val_zero,
      Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val, sub_nonneg] <;> linarith
  · simp only [spectrum, one_div, Fin.sum_univ_succ, Fin.isValue, cons_val_zero, cons_val_succ,
    Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_singleton, one_smul, add_add_sub_cancel]
    ring

/-- The exact spectral difference as an integral, through the degenerate endpoint. -/
theorem spectralDifference_integral {e : ℝ} (he : |e| ≤ 1 / 6) :
    spectralDifference e = e ^ 2 * ∫ t in Ioi (0 : ℝ), integrand e t := by
  obtain ⟨h0,t0⟩ := diagonal_density (spectrum_probability (e := 0) (by norm_num))
  obtain ⟨he',te⟩ := diagonal_density (spectrum_probability he)
  obtain ⟨i0,q0⟩ := reciprocal_determinant_integral _ h0 t0
  obtain ⟨ie,qe⟩ := reciprocal_determinant_integral _ he' te
  unfold spectralDifference classicalSubentropy
  rw [q0,qe,← integral_sub i0 ie,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [diagonal_integrand, spectrum, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one, add_zero, sub_zero]
  change (1/(1+t)-(1+t*(2/3))⁻¹*((1+t*(1/6))⁻¹*(1+t*(1/6))⁻¹))/t^2 -
    (1/(1+t)-(1+t*(2/3))⁻¹*((1+t*(1/6+e))⁻¹*(1+t*(1/6-e))⁻¹))/t^2 =
      e^2 * integrand e t
  have ht' : 0 < t := ht
  obtain ⟨lo,hi⟩ := abs_le.mp he
  let A := 1+2*t/3
  let B := 1+t/6
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; positivity
  have hp : 0 < B+t*e := by dsimp [B]; nlinarith [mul_nonneg ht'.le (show 0 ≤ 1/6+e by linarith)]
  have hm : 0 < B-t*e := by dsimp [B]; nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr hi)]
  unfold integrand
  rw [show 1+t*(2/3) = A by dsimp [A]; ring, show 1+t*(1/6) = B by dsimp [B]; ring,
    show 1+t*(1/6+e) = B+t*e by dsimp [B]; ring,
    show 1+t*(1/6-e) = B-t*e by dsimp [B]; ring]
  change (1/(1+t)-A⁻¹*(B⁻¹*B⁻¹))/t^2 - (1/(1+t)-A⁻¹*((B+t*e)⁻¹*(B-t*e)⁻¹))/t^2 =
    e^2*(1/(A*B^2*(B^2-t^2*e^2)))
  rw [show B^2-t^2*e^2 = (B+t*e)*(B-t*e) by ring]
  field_simp [ha.ne',hb.ne',hp.ne',hm.ne',ht'.ne']
  ring

/-- Uniform bounds controlling both the integrand and its deviation from the value at e=0. -/
theorem integrand_bounds {e t : ℝ} (he : |e| ≤ 1 / 12) (ht : 0 < t) :
    kernel t ≤ integrand e t ∧ integrand e t ≤ (4 / 3) * kernel t ∧
    integrand e t - kernel t ≤ (48 * e ^ 2) * kernel t := by
  let B := 1+t/6
  let x := (t*e / B)^2
  have hb : 0 < B := by dsimp [B]; positivity
  have ha : 0 < 1+2*t/3 := by positivity
  have hk : 0 < kernel t := by unfold kernel; positivity
  have hratio : t/B ≤ 6 := (div_le_iff₀ hb).2 (by dsimp [B]; linarith)
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx36 : x ≤ 36*e^2 := by
    have hp := pow_le_pow_left₀ (div_nonneg ht.le hb.le) hratio 2
    have hg := mul_le_mul_of_nonneg_right hp (sq_nonneg e)
    dsimp [x]
    convert hg using 1 <;> ring
  have he2 := pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [sq_abs] at he2
  have hx : x ≤ 1/4 := by nlinarith
  have hx1 : 0 < 1-x := by linarith
  have form : integrand e t = kernel t/(1-x) := by
    change 1/((1+2*t/3)*B^2*(B^2-t^2*e^2)) = (1/((1+2*t/3)*B^4))/(1-x)
    have hB : B^2*(1-x) = B^2-t^2*e^2 := by dsimp [x]; field_simp [hb.ne']
    rw [← hB]
    field_simp [hb.ne',hx1.ne']
  rw [form]
  constructor
  · exact (le_div_iff₀ hx1).2 (by nlinarith [mul_nonneg hk.le hx0])
  constructor
  · apply (div_le_iff₀ hx1).2
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hx)]
  · have h : kernel t/(1-x) - kernel t = kernel t*x/(1-x) := by field_simp [hx1.ne']; ring
    rw [h]
    apply (div_le_iff₀ hx1).2
    have hg := mul_le_mul_of_nonneg_left hx36 hk.le
    have hj := mul_nonneg (mul_nonneg (sq_nonneg e) hk.le) (sub_nonneg.mpr hx)
    nlinarith

/-- A signed, explicit quartic remainder on the full interval in the paper. -/
theorem spectralDifference_remainder {e : ℝ} (he : |e| ≤ 1 / 12) :
    0 ≤ spectralDifference e - alpha * e ^ 2 ∧
    spectralDifference e - alpha * e ^ 2 ≤ 48 * alpha * e ^ 4 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hk : Integrable kernel μ := coefficient_integral.1
  have hkv : (∫ t, kernel t ∂μ) = alpha := coefficient_integral.2
  have hkn (t : ℝ) (ht : 0 < t) : 0 ≤ kernel t := by unfold kernel; positivity
  have hm : AEStronglyMeasurable (integrand e) μ := by
    apply Measurable.aestronglyMeasurable
    unfold integrand
    fun_prop
  have hbool := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
  have hi : Integrable (integrand e) μ := (hk.const_mul (4/3:ℝ)).mono' hm (by
    filter_upwards [hbool] with t ht
    rw [Real.norm_of_nonneg ((hkn t ht).trans (integrand_bounds he ht).1)]
    exact (integrand_bounds he ht).2.1)
  have hlo : alpha ≤ ∫ t, integrand e t ∂μ := by
    rw [← hkv]
    apply integral_mono_ae hk hi
    filter_upwards [hbool] with t ht
    exact (integrand_bounds he ht).1
  have hup : (∫ t, integrand e t ∂μ)-alpha ≤ (48*e^2)*alpha := by
    rw [← hkv, ← integral_sub hi hk, ← integral_const_mul]
    apply integral_mono_ae (hi.sub hk) (hk.const_mul _)
    filter_upwards [hbool] with t ht
    exact (integrand_bounds he ht).2.2
  rw [spectralDifference_integral (he.trans (by norm_num : (1:ℝ)/12 ≤ 1/6))]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo (sq_nonneg e)]
  · nlinarith [mul_le_mul_of_nonneg_left hup (sq_nonneg e)]

theorem spectralDifference_expansion :
    (fun e ↦ spectralDifference e - alpha * e ^ 2) =O[𝓝 (0 : ℝ)] (fun e ↦ e ^ 4) := by
  refine isBigO_iff.mpr ⟨48*alpha,?_⟩
  have hsmall : ∀ᶠ e : ℝ in 𝓝 0, |e| ≤ 1/12 := by
    filter_upwards [Ioo_mem_nhds (show -(1/12:ℝ)<0 by norm_num)
      (show (0:ℝ)<1/12 by norm_num)] with e he
    exact abs_le.mpr ⟨he.1.le,he.2.le⟩
  filter_upwards [hsmall] with e he
  obtain ⟨hl,hu⟩ := spectralDifference_remainder he
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ e^4)]
  exact hu

/-- The dimensionless partial fraction identity used after the change of variable t=6x. -/
theorem scaled_partial_fraction {x : ℝ} (hx : 0 ≤ x) :
    1 / ((1 + 4 * x) * (1 + x) ^ 4) = (256 / 81) / (1 + 4 * x) - (64 / 81) / (1 + x) -
      (16 / 27) / (1 + x) ^ 2 - (4 / 9) / (1 + x) ^ 3 - (1 / 3) / (1 + x) ^ 4 := by
  have hp : 0 < 1+4*x := by positivity
  have hq : 0 < 1+x := by positivity
  field_simp [hp.ne',hq.ne']
  ring

theorem coefficient_log_comparison : (177 : ℝ) / 256 < 842 / 1215 ∧
    (842 : ℝ) / 1215 < Real.log 2 := by
  have h := (Papers.arxiv_2611_30220.LogEnclosure.rational_log_enclosure (y := 2) (by norm_num) 4).1
  norm_num [Finset.sum_range_succ] at h
  exact ⟨by norm_num, by linarith⟩

end Papers.arxiv_2611_30220.ThreeLabelPerturbation
