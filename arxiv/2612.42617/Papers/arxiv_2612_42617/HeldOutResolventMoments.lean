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

public import Papers.arxiv_2612_42617.GaussianQuadraticFluctuation
public import Papers.arxiv_2612_42617.ResolventTraceRank
public import Papers.arxiv_2612_42617.HeldOutColumnLaw
import Papers.arxiv_2612_42617.GoodEventBias
import Papers.arxiv_2612_42617.TrainingReduction

/-!
# Gaussian held-out resolvent moments

Conditioning on the deleted companion leaves a standard Gaussian test column.
The squared error of the normalized quadratic form is integrable, with explicit
conditional and unconditional bounds at positive height and at minus one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ProbabilityTheory Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Transfer a uniformly bounded fiber moment through the independent product law. -/
private theorem independent_fiber_moments {Ω Y : Type*} [MeasurableSpace Ω]
    [mY : MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Y} {g : Ω → Feature n} (hZ : Measurable Z)
    (hg : HasLaw g (stdGaussian (Feature n)) μ) (hi : IndepFun Z g μ)
    (F : Y × Feature n → ℝ) (hm : StronglyMeasurable F) (hpos : ∀ u, 0 ≤ F u)
    {b : ℝ} (hfin : ∀ ω, Integrable (fun x => F (Z ω, x)) (stdGaussian (Feature n)))
    (hbound : ∀ ω, (∫ x, F (Z ω, x) ∂stdGaussian (Feature n)) ≤ b) :
    Integrable (fun ω => F (Z ω, g ω)) μ ∧
      (μ[fun ω => F (Z ω, g ω) | mY.comap Z] ≤ᵐ[μ] fun _ => b) ∧
      (∫ ω, F (Z ω, g ω) ∂μ) ≤ b := by
  let ν := stdGaussian (Feature n)
  have hlaw : HasLaw Z (μ.map Z) μ := ⟨hZ.aemeasurable, rfl⟩
  have hj := hi.hasLaw_prod hlaw hg
  have hκ : condDistrib g Z μ =ᵐ[μ.map Z] Kernel.const Y ν := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hg.aemeasurable
    rw [Measure.compProd_const]
    exact hj.map_eq
  have hfiber : ∀ᵐ y ∂μ.map Z, Integrable (fun x => F (y, x)) ν :=
    (ae_map_iff hZ.aemeasurable (measurableSet_integrable (μ := ν) (f :=
      fun y x => F (y, x)) hm)).2 (.of_forall hfin)
  have hmean : ∀ᵐ y ∂μ.map Z, (∫ x, F (y, x) ∂ν) ≤ b :=
    (ae_map_iff hZ.aemeasurable (measurableSet_le hm.integral_prod_right'.measurable
      measurable_const)).2 (.of_forall hbound)
  have hp : Integrable F ((μ.map Z).prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨hfiber, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    apply (integrable_const b).mono' hm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hmean] with y hy
    have hzero : 0 ≤ ∫ x, F (y,x) ∂ν := integral_nonneg (fun x => hpos (y,x))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hzero] using hy
  have hint : Integrable (fun ω => F (Z ω, g ω)) μ := hj.integrable_comp hp
  have hcond := condExp_prod_ae_eq_integral_condDistrib hZ hg.aemeasurable hm hint
  refine ⟨hint, ?_, ?_⟩
  · filter_upwards [hcond, ae_of_ae_map hZ.aemeasurable hκ] with ω h₁ h₂
    rw [h₁, h₂, Kernel.const_apply]
    exact hbound ω
  · calc
      _ = ∫ u, F u ∂(μ.map Z).prod ν := hj.integral_comp hm.aestronglyMeasurable
      _ = _ := integral_prod F hp
      _ ≤ ∫ _ : Y, b ∂μ.map Z := integral_mono_ae hp.integral_prod_left (integrable_const _) hmean
      _ = b := by simp

private theorem centered_complex_integrable (A : Matrix (Fin n) (Fin n) ℂ) (hs : A.IsSymm) :
    Integrable (fun g => ‖complexQuadraticForm A g - A.trace‖ ^ 2) (stdGaussian (Feature n)) := by
  by_cases hA : A = 0
  · simp [hA, complexQuadraticForm]
  apply Integrable.of_integral_ne_zero
  rw [integral_norm_sq_complexQuadraticForm_sub_trace A hs]
  apply mul_ne_zero (by norm_num)
  intro h
  apply hA
  ext i j
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (i : Fin n) _ => Finset.sum_nonneg (fun (j : Fin n) _ =>
      sq_nonneg ‖A i j‖))).1 h i (by simp)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (j : Fin n) _ => sq_nonneg ‖A i j‖)).1 hrow j (by simp)
  simpa using hij

private theorem centered_real_integrable (A : Covariance n) (hs : A.IsHermitian) :
    Integrable (fun g => (quadraticLoss A g - A.trace) ^ 2) (stdGaussian (Feature n)) := by
  have h := centered_complex_integrable (A.map Complex.ofReal) (hs.isSymm.map _)
  have he (x : Feature n) : complexQuadraticForm (A.map Complex.ofReal) x =
      (quadraticLoss A x : ℂ) := by
    simp only [complexQuadraticForm, quadraticLoss, dotProduct, mulVec, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  simpa only [he, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, ← Complex.ofReal_sum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private theorem measure_tail_of_second_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {b ε : ℝ} (hε : 0 < ε)
    (hf : Integrable (fun ω => (f ω) ^ 2) μ) (hb : (∫ ω, (f ω) ^ 2 ∂μ) ≤ b) :
    μ {ω | ε ≤ f ω} ≤ ENNReal.ofReal (b/ε^2) := by
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  calc
    _ ≤ μ.real {ω | ε^2 ≤ (f ω)^2} * ε^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact measureReal_mono (fun ω hω => pow_le_pow_left₀ hε.le hω 2)
    _ ≤ _ := by simpa only [mul_comm] using
      mul_meas_ge_le_integral_of_nonneg (μ := μ) (.of_forall fun ω => sq_nonneg (f ω)) hf (ε^2)
    _ ≤ _ := hb

private noncomputable def complexError (z : ℂ) (u : Covariance n × Feature n) : ℝ :=
  ‖(n : ℂ)⁻¹ * complexQuadraticForm ((u.1.map Complex.ofReal - z • 1)⁻¹) u.2 -
    normalizedResolventTrace (u.1.map Complex.ofReal) z‖

private noncomputable def negativeError (u : Covariance n × Feature n) : ℝ :=
  |(n : ℝ)⁻¹ * quadraticLoss (u.1 + 1)⁻¹ u.2 - normalizedResolventTrace u.1 (-1)|

private theorem complexError_sq_measurable (z : ℂ) :
    StronglyMeasurable (fun u : Covariance n × Feature n => (complexError z u)^2) := by
  have hA : Measurable (fun u : Covariance n × Feature n =>
      (u.1.map Complex.ofReal - z • 1)⁻¹) := measurable_matrixInverse.comp (by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun u : Covariance n × Feature n => (u.1 i j :
      ℂ) - (z • (1 : Matrix _ _ ℂ)) i j)
    fun_prop)
  apply Measurable.stronglyMeasurable
  unfold complexError normalizedResolventTrace complexQuadraticForm
    dotProduct mulVec Matrix.trace Matrix.diag
  fun_prop

private theorem negativeError_sq_measurable :
    StronglyMeasurable (fun u : Covariance n × Feature n => (negativeError u)^2) := by
  have hA : Measurable (fun u : Covariance n × Feature n => (u.1 + 1)⁻¹) :=
    measurable_matrixInverse.comp (measurable_fst.add_const _)
  apply Measurable.stronglyMeasurable
  simp only [negativeError, normalizedResolventTrace_neg_one]
  unfold quadraticLoss dotProduct mulVec Matrix.trace Matrix.diag
  fun_prop

private theorem complexError_sq_eq (A : Covariance n) (z : ℂ) (x : Feature n) :
    (complexError z (A,x))^2 = ((n : ℝ)⁻¹)^2 *
      ‖complexQuadraticForm (A.map Complex.ofReal - z • 1)⁻¹ x -
        (A.map Complex.ofReal - z • 1)⁻¹.trace‖^2 := by
  simp only [complexError, normalizedResolventTrace, div_eq_inv_mul, ← mul_sub,
    norm_mul, mul_pow, norm_inv, Complex.norm_natCast]

private theorem negativeError_sq_eq (A : Covariance n) (x : Feature n) :
    (negativeError (A,x))^2 = ((n : ℝ)⁻¹)^2 *
      (quadraticLoss (A+1)⁻¹ x - (A+1)⁻¹.trace)^2 := by
  simp only [negativeError, normalizedResolventTrace_neg_one, div_eq_inv_mul,
    ← mul_sub, sq_abs, mul_pow]

private theorem complexError_fiber (hn : 0 < n) {A : Covariance n} (hA : A.PosSemidef)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun x => (complexError z (A,x))^2) (stdGaussian (Feature n)) ∧
      (∫ x, (complexError z (A,x))^2 ∂stdGaussian (Feature n)) ≤ 2 / (n * z.im^2) := by
  let R := (A.map Complex.ofReal - z • 1)⁻¹
  have hs : R.IsSymm := ((hA.isHermitian.isSymm.map _).sub (isSymm_one.smul _)).inv
  have hnorm : ‖R‖ ≤ 1 / z.im :=
    norm_hermitian_resolvent_le (hA.isHermitian.map Complex.ofReal (by intro x; simp)) hz
  simp_rw [complexError_sq_eq]
  refine ⟨(centered_complex_integrable R hs).const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ ((n : ℝ)⁻¹)^2 * (2 * n * ‖R‖^2) :=
      mul_le_mul_of_nonneg_left (integral_norm_sq_complexQuadraticForm_sub_trace_le
        R hs) (sq_nonneg _)
    _ ≤ ((n : ℝ)⁻¹)^2 * (2 * n * (1 / z.im)^2) := by gcongr
    _ = _ := by field_simp

private theorem negativeError_fiber (hn : 0 < n) {A : Covariance n} (hA : A.PosSemidef) :
    Integrable (fun x => (negativeError (A,x))^2) (stdGaussian (Feature n)) ∧
      (∫ x, (negativeError (A,x))^2 ∂stdGaussian (Feature n)) ≤ 2 / n := by
  let R := (A+1)⁻¹
  have hs : R.IsHermitian := (hA.add PosSemidef.one).inv.isHermitian
  have hnorm : ‖R‖ ≤ 1 := by
    simpa [R, regularizedPopulation] using populationResolvent_norm_le_one hA (r := 1) zero_lt_one
  simp_rw [negativeError_sq_eq]
  refine ⟨(centered_real_integrable R hs).const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ ((n : ℝ)⁻¹)^2 * (2 * n * ‖R‖^2) :=
      mul_le_mul_of_nonneg_left (integral_sq_quadraticLoss_sub_trace_le hs) (sq_nonneg _)
    _ ≤ ((n : ℝ)⁻¹)^2 * (2 * n * (1 : ℝ)^2) := by gcongr
    _ = _ := by field_simp

/-- The normalized resolvent quadratic form in the actual standardized held-out column. -/
noncomputable def heldOutQuadratic (X : Design n p) (γ : Fin p → ℝ) (i : Fin p) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * complexQuadraticForm (((deletedWeightedCompanion X γ i).map Complex.ofReal - z • 1)⁻¹)
    (standardDesignColumn X i)

/-- Real-valued normalized held-out quadratic form at the spectral parameter minus one. -/
noncomputable def heldOutNegativeQuadratic (X : Design n p) (γ : Fin p → ℝ) (i : Fin p) : ℝ :=
  (n : ℝ)⁻¹ * quadraticLoss (deletedWeightedCompanion X γ i + 1)⁻¹ (standardDesignColumn X i)

private theorem complex_resolvent_neg_one {A : Covariance n} (hA : A.PosSemidef) :
    (A.map Complex.ofReal - (-1 : ℂ) • 1)⁻¹ = ((A + 1)⁻¹).map Complex.ofReal := by
  let f : Covariance n →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have h := (psd_add_one_isUnit hA).map_ringInverse f
  change (f A - (-1 : ℂ) • 1)⁻¹ = f (A + 1)⁻¹
  simpa only [neg_smul, one_smul, sub_neg_eq_add, Matrix.nonsing_inv_eq_ringInverse,
    map_add, map_one] using h.symm

/-- At minus one the complex trace is the canonical embedding of the real trace. -/
theorem normalizedResolventTrace_map_neg_one {A : Covariance n} (hA : A.PosSemidef) :
    normalizedResolventTrace (A.map Complex.ofReal) (-1) =
      Complex.ofReal (normalizedResolventTrace A (-1)) := by
  rw [normalizedResolventTrace_neg_one, normalizedResolventTrace, complex_resolvent_neg_one hA]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

/-- At minus one the complex held-out form is the canonical embedding of its real version. -/
theorem heldOutQuadratic_neg_one_eq (X : Design n p) (γ : Fin p → ℝ) (i : Fin p) :
    heldOutQuadratic X γ i (-1) = (heldOutNegativeQuadratic X γ i : ℂ) := by
  have hA : (deletedWeightedCompanion X γ i).PosSemidef :=
    leaveOneCompanion_posSemidef _ (by positivity) i
  rw [heldOutQuadratic, complex_resolvent_neg_one hA]
  simp only [heldOutNegativeQuadratic, complexQuadraticForm, quadraticLoss, dotProduct, mulVec,
    Matrix.map_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]

/-- At positive height, the squared fluctuation is integrable and both its conditional
expectation given the deleted matrix and its expectation are bounded by 2/(n Im(z)²). -/
theorem heldOutQuadratic_moments (hn : 0 < n) (γ : Fin p → ℝ) (i : Fin p)
    {z : ℂ} (hz : 0 < z.im) :
    let μ := gaussianRows n (1 : Covariance p)
    let A := fun X : Design n p => deletedWeightedCompanion X γ i
    let err := fun X => ‖heldOutQuadratic X γ i z -
      normalizedResolventTrace ((A X).map Complex.ofReal) z‖^2
    Integrable err μ ∧
      (μ[err | (inferInstance : MeasurableSpace (Covariance n)).comap A] ≤ᵐ[μ] fun _ =>
        2 / (n*z.im^2)) ∧
      (∫ X, err X ∂μ) ≤ 2 / (n*z.im^2) := by
  have hf (X : Design n p) := complexError_fiber hn
    (leaveOneCompanion_posSemidef (sqrtWeightedColumns (designMatrix X) γ)
      (by positivity : 0 ≤ (n : ℝ)⁻¹) i) hz
  exact independent_fiber_moments (measurable_deletedWeightedCompanion n γ i)
    (standardDesignColumn_hasLaw n i) (deletedWeightedCompanion_indep_column n γ i)
    (fun u => (complexError z u)^2) (complexError_sq_measurable z) (fun _ => sq_nonneg _)
    (fun X => (hf X).1) (fun X => (hf X).2)

/-- At minus one, the real centered quadratic form has conditional and unconditional
second moment at most 2/n, for every deleted coordinate. -/
theorem heldOutNegativeQuadratic_moments (hn : 0 < n) (γ : Fin p → ℝ) (i : Fin p) :
    let μ := gaussianRows n (1 : Covariance p)
    let A := fun X : Design n p => deletedWeightedCompanion X γ i
    let err := fun X => |heldOutNegativeQuadratic X γ i - normalizedResolventTrace (A X) (-1)|^2
    Integrable err μ ∧
      (μ[err | (inferInstance : MeasurableSpace (Covariance n)).comap A] ≤ᵐ[μ] fun _ => 2 / n) ∧
      (∫ X, err X ∂μ) ≤ 2 / n := by
  have hf (X : Design n p) := negativeError_fiber hn
    (leaveOneCompanion_posSemidef (sqrtWeightedColumns (designMatrix X) γ)
      (by positivity : 0 ≤ (n : ℝ)⁻¹) i)
  exact independent_fiber_moments (measurable_deletedWeightedCompanion n γ i)
    (standardDesignColumn_hasLaw n i) (deletedWeightedCompanion_indep_column n γ i)
    (fun u => (negativeError u)^2) negativeError_sq_measurable (fun _ => sq_nonneg _)
    (fun X => (hf X).1) (fun X => (hf X).2)

/-- Finite-sample Chebyshev bound for a fixed held-out column at positive height. -/
theorem heldOutQuadratic_tail (hn : 0 < n) (γ : Fin p → ℝ) (i : Fin p)
    {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 < ε) :
    gaussianRows n (1 : Covariance p) {X | ε ≤ ‖heldOutQuadratic X γ i z -
      normalizedResolventTrace ((deletedWeightedCompanion X γ i).map Complex.ofReal) z‖} ≤
      ENNReal.ofReal (2 / (n * z.im^2 * ε^2)) := by
  obtain ⟨hf, _, hb⟩ := heldOutQuadratic_moments hn γ i hz
  simpa only [div_div] using measure_tail_of_second_moment hε hf hb

/-- Finite-sample Chebyshev bound for a fixed held-out column at minus one. -/
theorem heldOutNegativeQuadratic_tail (hn : 0 < n) (γ : Fin p → ℝ) (i : Fin p)
    {ε : ℝ} (hε : 0 < ε) :
    gaussianRows n (1 : Covariance p) {X | ε ≤ |heldOutNegativeQuadratic X γ i -
      normalizedResolventTrace (deletedWeightedCompanion X γ i) (-1)|} ≤
      ENNReal.ofReal (2 / (n * ε^2)) := by
  obtain ⟨hf, _, hb⟩ := heldOutNegativeQuadratic_moments hn γ i
  simpa only [div_div] using measure_tail_of_second_moment hε hf hb

end Papers.arxiv_2612_42617
