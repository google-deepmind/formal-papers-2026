/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.OrdinaryCompanionTrace
public import Papers.arxiv_2612_42617.CompanionStieltjesRoot
public import Papers.arxiv_2612_42617.OrdinaryCompanionFluctuation

/-! # The ordinary Gaussian companion equation at fixed positive height -/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Companion Stieltjes transform of the full ordinary sample, normalized by
the number of rows even when the two matrix dimensions differ. -/
noncomputable def ordinaryCompanionTransform (X : Design n p) (z : ℂ) : ℂ :=
  normalizedResolventTrace ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z

/-- The normalized trace stays in the closed upper half-disk of radius
`1 / Im z` for every real symmetric matrix, including singular sample matrices. -/
theorem normalizedResolventTrace_halfDisk {A : Covariance n} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    let m := normalizedResolventTrace (A.map Complex.ofReal) z
    0 ≤ m.im ∧ ‖m‖ ≤ 1 / z.im := by
  intro m
  let R := (A.map Complex.ofReal - z • 1)⁻¹
  have hcoord (i : Fin n) : 0 ≤ (R i i).im := (coordinate_resolvent_im_pos hA i hz).le
  have hnorm := norm_hermitian_resolvent_le (hA.map Complex.ofReal (by intro x; simp)) hz
  have hrank : (R.rank : ℝ) ≤ n := by exact_mod_cast R.rank_le_width
  constructor
  · change 0 ≤ (R.trace / (n : ℂ)).im
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
    apply div_nonneg _ (Nat.cast_nonneg _)
    simp only [Matrix.trace, Complex.im_sum]
    exact Finset.sum_nonneg fun i _ => hcoord i
  · change ‖R.trace / (n : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_natCast]
    rcases n.eq_zero_or_pos with h | hn
    · simp [h, hz.le]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
      rw [mul_comm]
      exact (norm_trace_le_rank_mul_opNorm R).trans (mul_le_mul hrank hnorm
        (norm_nonneg _) (Nat.cast_nonneg _))

theorem ordinaryCompanionTransform_halfDisk (X : Design n p) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (ordinaryCompanionTransform X z).im ∧ ‖ordinaryCompanionTransform X z‖ ≤ 1/z.im := by
  apply normalizedResolventTrace_halfDisk _ hz
  rw [← unitTail_empty_eq_isotropicCompanion]
  exact (weightedCompanion_posSemidef _ _ (fun j => by simp)).isHermitian

/-- Multiplying the trace equation by `1+m` cancels this denominator exactly.
Only the denominators involving the individual columns require a bound. -/
private theorem ordinary_residual_le_sum {z m : ℂ} {q : Fin p → ℂ} {B : ℝ}
    (heq : 1 + z * m = (n : ℂ)⁻¹ * ∑ j, q j / (1 + q j))
    (hnz : ∀ j, 1 + q j ≠ 0) (hB : ∀ j, ‖(1 + q j)⁻¹‖ ≤ B) :
    ‖z*m^2 + (z+1-((p : ℂ)/n))*m + 1‖ ≤
      (n : ℝ)⁻¹ * B * ∑ j, ‖q j-m‖ := by
  have hid (j : Fin p) : (q j / (1+q j)) * (1+m) - m = (q j-m)/(1+q j) := by
    field_simp [hnz j]
    ring
  have he : z*m^2 + (z+1-((p : ℂ)/n))*m + 1 = (n : ℂ)⁻¹ * ∑ j, (q j-m)/(1+q j) := by
    calc _ = (1+z*m)*(1+m) - (n : ℂ)⁻¹*((p : ℂ)*m) := by ring
         _ = (n : ℂ)⁻¹ * (∑ j : Fin p, (q j/(1+q j))*(1+m) - ∑ _j : Fin p, m) := by
           rw [heq, ← Finset.sum_mul]
           simp [mul_sub, mul_assoc]
         _ = _ := by simp_rw [← Finset.sum_sub_distrib, hid]
  rw [he, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [div_eq_mul_inv, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _)

/-- A finite bound before taking any aspect-ratio limit. The last term permits
evaluation of the residual at an aspect different from the empirical one. -/
theorem ordinaryCompanion_polynomial_L1 (hn : 0 < n) {z : ℂ} (hz : 0 < z.im)
    (φ : ℝ) :
    let μ := gaussianRows n (1 : Covariance p)
    let r := fun X : Design n p => let m := ordinaryCompanionTransform X z
      ‖companionPolynomial z φ m‖
    Integrable r μ ∧ (∫ X, r X ∂μ) ≤
      ((p : ℝ)/n)*(‖z‖/z.im)*(Real.sqrt (2/(n*z.im^2)) + 1/(n*z.im)) +
      |(p : ℝ)/n-φ| * (1/z.im) := by
  intro μ r
  let m := fun X : Design n p => ordinaryCompanionTransform X z
  let q := fun (i : Fin p) (X : Design n p) => heldOutQuadratic X (fun _ => 1) i z
  let e := fun (i : Fin p) (X : Design n p) => ‖q i X - m X‖
  let B := ‖z‖/z.im
  let D := |(p : ℝ)/n-φ| * (1/z.im)
  let U := Real.sqrt (2/(n*z.im^2)) + 1/(n*z.im)
  have he (i) : Integrable (e i) μ ∧ (∫ X, e i X ∂μ) ≤ U := ordinaryCompanion_column_L1 hn i hz
  have hs := integrable_finsetSum Finset.univ (fun i _ => (he i).1)
  let M := fun X : Design n p => ((n : ℝ)⁻¹*B)*(∑ i, e i X) + D
  have hM : Integrable M μ := (hs.const_mul _).add (integrable_const _)
  have hm : Measurable m := measurable_ordinaryCompanionTrace n p z
  have hr : Measurable r := by
    change Measurable (fun X => ‖z*(m X)^2+(z+1-(φ : ℂ))*m X+1‖)
    fun_prop
  have hle (X) : r X ≤ M X := by
    have ht := ordinary_residual_le_sum (ordinaryCompanion_trace_identity X hn hz)
      (fun j => (ordinaryCompanion_denom_bound X j hz).1)
      (fun j => (ordinaryCompanion_denom_bound X j hz).2)
    have hshift : z*(m X)^2+(z+1-(φ : ℂ))*m X+1 =
        (z*(m X)^2+(z+1-(p : ℂ)/n)*m X+1) + (((p : ℝ)/n-φ : ℝ) : ℂ)*m X := by push_cast; ring
    have hD : ‖(((p : ℝ)/n-φ : ℝ) : ℂ)*m X‖ ≤ D := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ordinaryCompanionTransform_halfDisk X hz).2 (abs_nonneg _)
    change ‖z*(m X)^2+(z+1-(φ : ℂ))*m X+1‖ ≤ _
    rw [hshift]
    exact (norm_add_le _ _).trans (add_le_add ht hD)
  have hi : Integrable r μ := hM.mono' hr.aestronglyMeasurable (.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hle X)
  refine ⟨hi, (integral_mono hi hM hle).trans ?_⟩
  change (∫ X, ((n : ℝ)⁻¹*B)*(∑ i, e i X) + D ∂μ) ≤ _
  rw [integral_add (hs.const_mul _) (integrable_const _), integral_const_mul,
    integral_finsetSum _ (fun i _ => (he i).1), integral_const]
  simp only [probReal_univ, one_smul]
  have hsum : ∑ i, ∫ X, e i X ∂μ ≤ (p : ℝ)*U := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he i).2)
  have hB : 0 ≤ (n : ℝ)⁻¹ * B := by dsimp [B]; positivity
  calc _ ≤ ((n : ℝ)⁻¹*B)*((p : ℝ)*U)+D := add_le_add (mul_le_mul_of_nonneg_left hsum hB) le_rfl
       _ = _ := by dsimp [B,U,D]; ring

private theorem ordinary_residual_budget_tendsto {p : ℕ → ℕ} {φ : ℝ} (z : ℂ)
    (haspect : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ)) :
    Tendsto (fun n : ℕ => ((p n : ℝ)/n)*(‖z‖/z.im)*(Real.sqrt (2/(n*z.im^2)) + 1/(n*z.im)) +
      |(p n : ℝ)/n-φ| * (1/z.im)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => 2/((n : ℝ)*z.im^2)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    convert hbase.mul_const (2/(z.im^2)) using 1 <;> simp [div_eq_mul_inv,
      mul_left_comm, mul_comm, mul_assoc]
  have h₂ : Tendsto (fun n : ℕ => 1/((n : ℝ)*z.im)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.mul_const (z.im)⁻¹
  have herr := (h₁.sqrt.add h₂)
  have hoff := ((haspect.sub_const φ).abs).mul_const (1/z.im)
  simpa using (((haspect.mul_const (‖z‖/z.im)).mul herr).add hoff)

private theorem ordinaryCompanion_error_integrable (n p : ℕ) {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    Integrable (fun X : Design n p => ‖ordinaryCompanionTransform X z-w‖)
      (gaussianRows n (1 : Covariance p)) := by
  have hm := (measurable_ordinaryCompanionTrace n p z).sub_const w
  apply (integrable_const (1/z.im + ‖w‖)).mono' hm.norm.aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add (ordinaryCompanionTransform_halfDisk X hz).2 le_rfl)

/-- At a fixed positive height the ordinary trace converges in mean absolute
error to the upper-half-plane solution of the companion equation. -/
theorem ordinaryCompanionTransform_L1_tendsto {p : ℕ → ℕ} {φ : ℝ} (hφ : 0 < φ)
    (haspect : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n : ℕ => ∫ X, ‖ordinaryCompanionTransform X z - companionStieltjesRoot z φ‖
      ∂gaussianRows n (1 : Covariance (p n))) atTop (𝓝 0) := by
  obtain ⟨L, hL, hstab⟩ := companionStieltjesRoot_stability hz hφ
  have hbudget := (ordinary_residual_budget_tendsto z haspect).const_mul L
  simp only [mul_zero] at hbudget
  apply squeeze_zero' (.of_forall (fun _ => integral_nonneg fun _ => norm_nonneg _)) _ hbudget
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := ordinaryCompanion_polynomial_L1 (p := p n) hn hz φ
  refine (integral_mono (ordinaryCompanion_error_integrable n (p n) hz _) (h.1.const_mul L)
    (fun X => hstab _ (ordinaryCompanionTransform_halfDisk X hz).1)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hL.le

/-- Fixed-parameter convergence in probability for Gaussian arrays of changing
dimensions. There is no assumed coupling between sample sizes. -/
theorem ordinaryCompanionTransform_probability {p : ℕ → ℕ} {φ : ℝ} (hφ : 0 < φ)
    (haspect : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ)) {z : ℂ} (hz : 0 < z.im)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => gaussianRows n (1 : Covariance (p n))
      {X | ε ≤ ‖ordinaryCompanionTransform X z - companionStieltjesRoot z φ‖}) atTop (𝓝 0) := by
  let μ := fun n => gaussianRows n (1 : Covariance (p n))
  let f := fun n (X : Design n (p n)) => ‖ordinaryCompanionTransform X z -
    companionStieltjesRoot z φ‖
  have havg : Tendsto (fun n => (∫ X, f n X ∂μ n)/ε) atTop (𝓝 0) := by
    simpa only [zero_div] using (ordinaryCompanionTransform_L1_tendsto hφ haspect hz).div_const ε
  have hreal : Tendsto (fun n : ℕ => (μ n).real {X | ε ≤ f n X}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) havg
    apply (le_div_iff₀ hε).2
    simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg (μ := μ n)
      (ae_of_all _ fun X => norm_nonneg _) (ordinaryCompanion_error_integrable n (p n) hz
        (companionStieltjesRoot z φ)) ε
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  exact ofReal_measureReal (measure_ne_top _ _)

end Papers.arxiv_2612_42617
