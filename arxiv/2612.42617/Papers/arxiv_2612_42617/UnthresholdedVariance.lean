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

public import Papers.arxiv_2612_42617.InstanceGainVariance
public import Papers.arxiv_2612_42617.GaussianCovarianceMoment
public import Papers.arxiv_2612_42617.GoodEventVariance

/-! # Variance of unthresholded iterated Tikhonov regularization

The trace of the response is bounded below by testing the variational formula
for the sample resolvent with a multiple of the inverse population covariance.
The Gaussian sandwich moment evaluates the only quadratic sample term. -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617
variable {p n : ℕ}

/-- Completing the square with a symmetric matrix trial value for the resolvent. -/
private theorem gain_variational {S W : Covariance p} (hS : S.PosSemidef)
    (hW : W.IsHermitian) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    2 * (S*W).trace - (S*(W*regularizedPopulation S r*W)).trace ≤
      (cfc (fun t => t * thresholdTikhonov (k+1) r 0 t) S).trace := by
  let P := regularizedPopulation S r
  have hP : P.PosDef := regularizedPopulation_posDef hS hr
  have hinv := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hf : (P⁻¹-W).IsHermitian := hP.inv.isHermitian.sub hW
  have hrem := hP.posSemidef.conjTranspose_mul_mul_same (P⁻¹-W)
  rw [hf.eq] at hrem
  have htest : W+W-W*P*W ≤ P⁻¹ := by
    apply Matrix.le_iff.mpr
    convert hrem using 1
    simp only [sub_mul, mul_sub, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
    abel
  have htr := trace_mul_mono_psd hS htest
  simp only [Matrix.mul_sub, Matrix.mul_add, trace_add, trace_sub] at htr
  have hbase : S * P⁻¹ = cfc (fun t : ℝ => t * (t+r)⁻¹) S := by
    rw [cfc_mul _ _ S (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _),
      cfc_id' ℝ S hS.isHermitian.isSelfAdjoint, regularizedPopulation_inv_cfc S hS hr]
  calc
    _ ≤ (S * P⁻¹).trace := by dsimp only [P] at htr ⊢; linarith
    _ ≤ _ := by
      rw [hbase, trace_matrixCFC hS.isHermitian, trace_matrixCFC hS.isHermitian]
      apply Finset.sum_le_sum
      intro i _
      let t := hS.isHermitian.eigenvalues i
      have ht : 0 ≤ t := hS.eigenvalues_nonneg i
      have hden : 0 < t+r := by linarith
      have hzero : 0 ≤ r/(t+r) := div_nonneg hr.le hden.le
      have hone : r/(t+r) ≤ 1 := (div_le_one hden).2 (by linarith)
      have hpow := mul_le_mul_of_nonneg_right (pow_le_one₀ hzero hone (n := k)) hzero
      change t * (t+r)⁻¹ ≤ t * thresholdTikhonov (k+1) r 0 t
      rw [thresholdTikhonov_response _ hr, ite_eq_left ht, iteratedTikhonovResponse, pow_succ]
      have hsum : t*(t+r)⁻¹ + r/(t+r) = 1 := by field_simp
      linarith


/-- Gaussian first moment of the sample covariance tested by diagonal weights. -/
private theorem gaussian_weighted_sample_trace (hn : 0 < n) (s w : Fin p → ℝ)
    (hs : ∀ i, 0 ≤ s i) :
    let ρ := gaussianRows n (diagonal s)
    let f := fun X : Design n p => (sampleCovariance X * diagonal w).trace
    Integrable f ρ ∧ (∫ X, f X ∂ρ) = (diagonal s * diagonal w).trace := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal]
  have hi (i : Fin p) := (integrable_sampleCovariance_diag_gaussianRows n s i).mul_const (w i)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_mul_const, integral_sampleCovariance_diag_gaussianRows hn hs,
    Matrix.diagonal_apply_eq]

private theorem gaussian_inverse_weighted_fluctuation (hn : 0 < n)
    {s : Fin p → ℝ} (hs : ∀ i, 0 < s i) :
    let D := diagonal s
    let M := diagonal fun i => (s i)⁻¹
    let ρ := gaussianRows n D
    let Δ := fun X : Design n p => sampleCovariance X-D
    let f := fun X => (Δ X*M*Δ X*M).trace
    Integrable f ρ ∧ (∫ X, f X ∂ρ) = ((p+1:ℝ)/n)*p := by
  intro D M ρ Δ f
  have hm : D*M = 1 := by
    simp [D,M,diagonal_mul_diagonal, fun i => (hs i).ne', Matrix.diagonal_one]
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => (hs i).le
  have hM : M.IsHermitian := isHermitian_diagonal _
  obtain ⟨hint, hval⟩ := gaussianSampleCovariance_sandwich hn hD hM
  let φ : Covariance p →ₗ[ℝ] ℝ := {
    toFun := fun S => (S*M).trace
    map_add' := fun A B => by simp [add_mul]
    map_smul' := fun r A => by simp }
  let ψ := φ.toContinuousLinearMap
  refine ⟨ψ.integrable_comp hint, ?_⟩
  change (∫ X, ψ (Δ X*M*Δ X) ∂ρ) = _
  rw [ψ.integral_comp_comm hint, hval]
  change (((n:ℝ)⁻¹ • (D*M*D + (D*M).trace • D))*M).trace = _
  simp [hm, Matrix.trace_smul, add_mul, div_eq_mul_inv]
  ring


/-- The expected variational objective, with trial matrix a scalar multiple
of the inverse population covariance. -/
private theorem gaussian_resolvent_trial (hn : 0 < n) {s : Fin p → ℝ}
    (hs : ∀ i, 0 < s i) (a r : ℝ) :
    let M := diagonal fun i => (s i)⁻¹
    let W := a • M
    let ρ := gaussianRows n (diagonal s)
    let obj := fun X : Design n p => let S := sampleCovariance X
      2 * (S*W).trace - (S*(W*regularizedPopulation S r*W)).trace
    Integrable obj ρ ∧ (∫ X, obj X ∂ρ) =
      2*a*p - a^2*(p + ((p+1:ℝ)/n)*p + r*(∑ i, (s i)⁻¹)) := by
  intro M W ρ obj
  let D := diagonal s
  have hDM : D*M = 1 := by simp [D, M, diagonal_mul_diagonal, fun i =>
    (hs i).ne', Matrix.diagonal_one]
  have hMD : M*D = 1 := by simp [D, M, diagonal_mul_diagonal, fun i =>
    (hs i).ne', Matrix.diagonal_one]
  let Δ := fun X : Design n p => sampleCovariance X-D
  let L := fun X : Design n p => (sampleCovariance X*M).trace
  let H := fun X : Design n p => ((sampleCovariance X*M)*M).trace
  let Q := fun X : Design n p => (Δ X*M*Δ X*M).trace
  have ⟨hL, eL⟩ := gaussian_weighted_sample_trace hn s (fun i => (s i)⁻¹) (fun i => (hs i).le)
  change Integrable L ρ at hL
  change (∫ X, L X ∂ρ) = (D*M).trace at eL
  rw [hDM, trace_one] at eL
  simp only [Fintype.card_fin] at eL
  have ⟨hH, eH⟩ := gaussian_weighted_sample_trace hn s (fun i =>
    (s i)⁻¹*(s i)⁻¹) (fun i => (hs i).le)
  have hM₂ : M*M = diagonal (fun i => (s i)⁻¹*(s i)⁻¹) := diagonal_mul_diagonal _ _
  simp_rw [← hM₂, ← Matrix.mul_assoc] at hH eH
  change Integrable H ρ at hH
  change (∫ X, H X ∂ρ) = (D*M*M).trace at eH
  rw [hDM, Matrix.one_mul] at eH
  obtain ⟨hQ,eQ⟩ := gaussian_inverse_weighted_fluctuation hn hs
  change Integrable Q ρ at hQ
  change (∫ X, Q X ∂ρ) = _ at eQ
  have hobj : obj = fun X => (2*a)*L X - a^2*(Q X + 2*L X - p + r*H X) := by
    funext X
    let S := sampleCovariance X
    have hdelta : Δ X*M*Δ X = S*M*S - S - S + D := by
      change (S-D)*M*(S-D) = _
      simp only [sub_mul, mul_sub, hDM, Matrix.one_mul, Matrix.mul_assoc, hMD, Matrix.mul_one]
      abel
    simp only [obj,W,regularizedPopulation,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul]
    dsimp only [Q,L,H]
    rw [hdelta]
    simp only [Matrix.add_mul, Matrix.sub_mul, hDM, Matrix.trace_add, Matrix.trace_sub,
      trace_one,Fintype.card_fin]
    dsimp only [S]
    simp only [Matrix.mul_assoc]
    ring
  rw [hobj]
  have hquad := ((hQ.add (hL.const_mul 2)).sub (integrable_const (p:ℝ))).add (hH.const_mul r)
  refine ⟨(hL.const_mul _).sub (hquad.const_mul _), ?_⟩
  have hQL : Integrable (fun X => Q X + 2*L X) ρ := hQ.add (hL.const_mul 2)
  have hQLp : Integrable (fun X => Q X + 2*L X - (p:ℝ)) ρ := hQL.sub (integrable_const _)
  have hquad' : Integrable (fun X => Q X + 2*L X - p + r*H X) ρ := hquad
  rw [integral_sub (hL.const_mul (2*a)) (hquad'.const_mul (a^2)),
    integral_const_mul, integral_const_mul,
    integral_add hQLp (hH.const_mul r),
    integral_sub hQL (integrable_const (p:ℝ)),
    integral_add hQ (hL.const_mul 2),integral_const_mul,integral_const_mul,integral_const,
    eL,eQ,eH]
  simp [ρ,M,trace_diagonal]
  ring_nf
  simp


/-- Unthresholded iterated Tikhonov, including ridge (k = 0), pays a variance
cost of order (p/n) (c/(c+r))² at every positive noise level and tuning. -/
theorem gaussian_unthresholded_variance_lower (k : ℕ) (hn : 0 < n)
    {s : Fin p → ℝ} {c r v : ℝ} (hc : 0 < c) (hr : 0 < r) (hv : 0 < v)
    (hs : ∀ i, c ≤ s i) :
    let f := thresholdTikhonov (k+1) r 0
    ENNReal.ofReal ((v/n)*p*(1/(1+((p:ℝ)+1)/n+r/c))^2) ≤
      ∫⁻ X, ENNReal.ofReal (v / n *
        (diagonal s * cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)).trace)
          ∂gaussianRows n (diagonal s) := by
  intro f
  let ρ := gaussianRows n (diagonal s)
  let G := fun X : Design n p => cfc (fun t => t*f t) (sampleCovariance X)
  let a : ℝ := 1/(1+((p:ℝ)+1)/n+r/c)
  have ha : 0 < a := by dsimp [a]; positivity
  have hs' (i) : 0 < s i := hc.trans_le (hs i)
  have hs₀ (i) := (hs' i).le
  let W := a • diagonal (fun i => (s i)⁻¹)
  let obj := fun X : Design n p => let S := sampleCovariance X
    2*(S*W).trace - (S*(W*regularizedPopulation S r*W)).trace
  have hW : W.IsHermitian := by
    dsimp [W]
    exact (isHermitian_diagonal _).smul (IsSelfAdjoint.all a)
  have ⟨hint, hval⟩ := gaussian_resolvent_trial hn hs' a r
  change Integrable obj ρ at hint
  change (∫ X, obj X ∂ρ) = _ at hval
  let V := ∫⁻ X, ENNReal.ofReal (v / n *
      (diagonal s * cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)).trace) ∂ρ
  change ENNReal.ofReal ((v/n)*p*a^2) ≤ V
  by_cases hV : V = ⊤
  · rw [hV]; exact le_top
  have hf : Measurable f := measurable_thresholdTikhonov _ _ _
  have hgi (i : Fin p) : Integrable (fun X => G X i i) ρ :=
    integrable_coordinate_filterGain_of_variance_ne_top hn hs₀ hf hv hV i
  have htrace := integral_mono hint (integrable_finsetSum Finset.univ fun i _ => hgi i)
    (fun X => gain_variational (sampleCovariance_posSemidef X) hW hr k)
  change (∫ X, obj X ∂ρ) ≤ ∫ X, ∑ i, G X i i ∂ρ at htrace
  rw [hval, integral_finsetSum _ (fun i _ => hgi i)] at htrace
  have hi : (∑ i, (s i)⁻¹) ≤ p/c := by
    calc
      _ ≤ ∑ _ : Fin p, c⁻¹ := Finset.sum_le_sum fun i _ => inv_anti₀ hc (hs i)
      _ = _ := by simp [div_eq_mul_inv]
  have hnorm : a*(1+((p:ℝ)+1)/n+r/c) = 1 := by
    have hd : 0 < 1+((p:ℝ)+1)/n+r/c := by positivity
    dsimp [a]; field_simp
  have hpen : a^2*(p + ((p+1:ℝ)/n)*p + r*(∑ i, (s i)⁻¹)) ≤ a*p := calc
    _ ≤ a^2*(p + ((p+1:ℝ)/n)*p + r*((p:ℝ)/c)) := by gcongr
    _ = (a*(1+((p:ℝ)+1)/n+r/c))*(a*p) := by ring
    _ = _ := by rw [hnorm,one_mul]
  let g := fun i => ∫ X, G X i i ∂ρ
  have hsum : a*p ≤ ∑ i, g i := by dsimp only [g]; linarith
  have hsq := Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin p) _ => sq_nonneg (g i-a))
  have hid (i : Fin p) : (g i-a)^2 = (g i)^2-(2*a)*(g i)+a^2 := by ring
  simp only [hid,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsq
  have hsq' : (p:ℝ)*a^2 ≤ ∑ i, (g i)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsum ha.le]
  apply le_trans _ (gaussian_meanGain_variance_lower hn hs₀ hf hv.le)
  apply ENNReal.ofReal_le_ofReal
  change (v/n)*p*a^2 ≤ ∑ i, (v/n)*(g i)^2
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq' (by positivity)

end Papers.arxiv_2612_42617
