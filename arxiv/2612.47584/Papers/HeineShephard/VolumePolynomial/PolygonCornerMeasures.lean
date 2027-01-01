/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.CauchySpectralMeasure
public import Papers.HeineShephard.VolumePolynomial.CornerAreaIdentity
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.KernelFourier
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section KernelLogMass

/-!
# The logarithmic mass estimate for finite signed measures

This is Lemma5.1 with the explicit absolute constant34. Its energy is the actual
double integral of `exp (-|x-y|/2)` against the signed measure, not an assumed
quadratic form. The proof uses the constructed Hilbert features and the exactly
integrated test measure.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

theorem signed_mass_zero_of_energy_zero (ν : SignedMeasure ℝ)
    (hInt : Integrable (fun x : ℝ => Real.exp (|x| / 2)) ν.totalVariation)
    (hMoment : (∫ x : ℝ, Real.exp (|x| / 2) ∂ν.totalVariation) ≤ 4)
    (hEnergy : cornerSignedEnergy ν = 0) : ν univ = 0 := by
  have hnorm : ‖cornerSignedMean ν‖ = 0 := by
    rw [cornerSignedEnergy_eq_norm_sq] at hEnergy
    nlinarith [norm_nonneg (cornerSignedMean ν)]
  have hbound : ∀ᶠ R : ℝ in atTop, |ν univ| ≤ 4 * Real.exp (-R / 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa only [hnorm, zero_mul, zero_add] using signed_mass_test_bound hR ν hInt hMoment
  have hlim : Tendsto (fun R : ℝ => 4 * Real.exp (-R / 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun R : ℝ => R / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    simpa only [Function.comp_def, neg_div, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_mul 4
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hbound) (abs_nonneg _))

/-- Lemma5.1, with no restriction to discrete measures and an explicit constant. -/
theorem signed_mass_sq_le_log_energy (ν : SignedMeasure ℝ)
    (hInt : Integrable (fun x : ℝ => Real.exp (|x| / 2)) ν.totalVariation)
    (hMoment : (∫ x : ℝ, Real.exp (|x| / 2) ∂ν.totalVariation) ≤ 4)
    (hEnergyPos : 0 < cornerSignedEnergy ν)
    (hEnergySmall : cornerSignedEnergy ν ≤ 1 / 2) :
    |ν univ| ^ 2 ≤ 34 * cornerSignedEnergy ν *
      Real.log (Real.exp 1 / cornerSignedEnergy ν) := by
  let E := cornerSignedEnergy ν
  let R := -Real.log E
  have hE : 0 < E := hEnergyPos
  have hEone : E ≤ 1 := by dsimp [E]; linarith
  have hR : 0 ≤ R := neg_nonneg.mpr (Real.log_nonpos hE.le hEone)
  let n := ‖cornerSignedMean ν‖
  let t := ‖cornerMean (cornerTestMeasure R)‖
  let q := Real.exp (-R / 2)
  have hn : 0 ≤ n := norm_nonneg _
  have ht : 0 ≤ t := norm_nonneg _
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hn2 : n ^ 2 = E := (cornerSignedEnergy_eq_norm_sq ν).symm
  have ht2 : t ^ 2 = 1 + R / 2 := norm_cornerMean_test_sq hR
  have hq2 : q ^ 2 = E := by
    dsimp [q]
    rw [pow_two, ← Real.exp_add]
    have he : -R / 2 + -R / 2 = Real.log E := by dsimp [R]; ring
    rw [he, Real.exp_log hE]
  have hnt2 : (n * t) ^ 2 = E * (1 + R / 2) := by
    rw [mul_pow, hn2, ht2]
  have hbound : |ν univ| ≤ n * t + 4 * q := signed_mass_test_bound hR ν hInt hMoment
  have hBnonneg : 0 ≤ n * t + 4 * q :=
    add_nonneg (mul_nonneg hn ht) (mul_nonneg (by norm_num) hq)
  have hsquare : |ν univ| ^ 2 ≤ (n * t + 4 * q) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hBnonneg).mpr hbound
  have hupper : (n * t + 4 * q) ^ 2 ≤ E * (R + 34) := by
    have htwo : (n * t + 4 * q) ^ 2 ≤ 2 * (n * t) ^ 2 + 32 * q ^ 2 := by
      nlinarith [sq_nonneg (n * t - 4 * q)]
    rw [hnt2, hq2] at htwo
    nlinarith
  have hlog : Real.log (Real.exp 1 / E) = 1 + R := by
    rw [Real.log_div (Real.exp_ne_zero _) hE.ne', Real.log_exp]
    dsimp [R]
    ring
  change |ν univ| ^ 2 ≤ 34 * E * Real.log (Real.exp 1 / E)
  rw [hlog]
  nlinarith [mul_nonneg hE.le hR]

/-- The exponential-moment assumption stated as a nonnegative Lebesgue integral
automatically supplies the integrability needed in the preceding proofs. -/
theorem exponentialMoment_integrable_and_le (ν : SignedMeasure ℝ)
    (hMoment : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (|x| / 2)) ∂ν.totalVariation) ≤ 4) :
    Integrable (fun x : ℝ => Real.exp (|x| / 2)) ν.totalVariation ∧
      (∫ x : ℝ, Real.exp (|x| / 2) ∂ν.totalVariation) ≤ 4 := by
  have hnonneg : ∀ᵐ x : ℝ ∂ν.totalVariation, 0 ≤ Real.exp (|x| / 2) :=
    Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (|x| / 2)) ν.totalVariation := by
    fun_prop
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩, ?_⟩
  · exact hMoment.trans_lt (by norm_num)
  · rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
    simpa using ENNReal.toReal_mono (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hMoment

/-- The exponential-moment estimate for arbitrary finite real signed measures, in the
exact moment formulation and with the universal constant34. -/
theorem logarithmic_mass_bound (ν : SignedMeasure ℝ)
    (hMoment : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (|x| / 2)) ∂ν.totalVariation) ≤ 4) :
    (cornerSignedEnergy ν = 0 → ν univ = 0) ∧
      (0 < cornerSignedEnergy ν → cornerSignedEnergy ν ≤ 1 / 2 →
        |ν univ| ^ 2 ≤ 34 * cornerSignedEnergy ν *
          Real.log (Real.exp 1 / cornerSignedEnergy ν)) := by
  obtain ⟨hInt, hReal⟩ := exponentialMoment_integrable_and_le ν hMoment
  exact ⟨signed_mass_zero_of_energy_zero ν hInt hReal,
    signed_mass_sq_le_log_energy ν hInt hReal⟩

end VolumePolynomials

end KernelLogMass

@[expose] public section SlopeEntryEnergy

/-!
# The entrywise energy and mass inequality

For every finite positive measure with both reciprocal exponential moments at
most one, the genuine corner energy I satisfies m⁴ ≤ I(2-I). No restriction to
atomic measures is made. This supplies the uniform determinant gap.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

theorem slope_mass_le_one (μ : Measure ℝ)
    (hp : slopeExponentialMoment μ (-1 / 2) ≤ 1)
    (hq : slopeExponentialMoment μ (1 / 2) ≤ 1) : μ.real univ ≤ 1 := by
  have hCS := slope_mass_sq_le_moments μ
    (hp.trans_lt (by norm_num)) (hq.trans_lt (by norm_num))
  have hp0 : 0 ≤ ∫ x : ℝ, Real.exp ((-1 / 2) * x) ∂μ :=
    integral_nonneg fun x => (Real.exp_pos _).le
  have hq0 : 0 ≤ ∫ x : ℝ, Real.exp ((1 / 2) * x) ∂μ :=
    integral_nonneg fun x => (Real.exp_pos _).le
  have hprod := mul_le_mul (integral_exponential_le_one hp)
    (integral_exponential_le_one hq) hq0 (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [measureReal_nonneg (μ := μ) (s := univ)]

theorem slope_entry_mass_fourth_le_energy (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hp : slopeExponentialMoment μ (-1 / 2) ≤ 1)
    (hq : slopeExponentialMoment μ (1 / 2) ≤ 1) :
    (μ.real univ) ^ 4 ≤ ‖cornerMean μ‖ ^ 2 * (2 - ‖cornerMean μ‖ ^ 2) := by
  let p : ℝ → ℝ := fun x => Real.exp ((-1 / 2) * x)
  let q : ℝ → ℝ := fun x => Real.exp ((1 / 2) * x)
  let K : ℝ × ℝ → ℝ := fun z => cornerKernel z.1 z.2
  let J : ℝ × ℝ → ℝ := fun z => Real.exp (|z.1 - z.2| / 2)
  have hpint : Integrable p μ := slopeExponentialMoment_integrable (hp.trans_lt (by norm_num))
  have hqint : Integrable q μ := slopeExponentialMoment_integrable (hq.trans_lt (by norm_num))
  have hKint : Integrable K (μ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono' (by dsimp [K]; unfold cornerKernel; fun_prop)
    exact Filter.Eventually.of_forall fun z => by
      simpa only [K, Real.norm_eq_abs, abs_of_pos (cornerKernel_pos _ _)] using
        cornerKernel_le_one z.1 z.2
  have hsum (z : ℝ × ℝ) : K z + J z = p z.1 * q z.2 + q z.1 * p z.2 := by
    dsimp [K, J, p, q, cornerKernel]
    rw [← Real.exp_add, ← Real.exp_add]
    by_cases hz : 0 ≤ z.1 - z.2
    · rw [abs_of_nonneg hz]
      congr 1 <;> congr 1 <;> ring
    · rw [abs_of_neg (lt_of_not_ge hz), add_comm]
      congr 1 <;> congr 1 <;> ring
  have hJint : Integrable J (μ.prod μ) := by
    apply ((hpint.mul_prod hqint).add (hqint.mul_prod hpint)).mono' (by dsimp [J]; fun_prop)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change J z ≤ p z.1 * q z.2 + q z.1 * p z.2
    have hKpos : 0 ≤ K z := (cornerKernel_pos _ _).le
    linarith [hsum z]
  have hIeq : ∫ z : ℝ × ℝ, K z ∂μ.prod μ = ‖cornerMean μ‖ ^ 2 := by
    rw [norm_cornerMean_sq, integral_prod _ hKint]
  have hIJ : ‖cornerMean μ‖ ^ 2 + (∫ z : ℝ × ℝ, J z ∂μ.prod μ) ≤ 2 := by
    rw [← hIeq, ← integral_add hKint hJint]
    simp_rw [hsum]
    rw [integral_add (hpint.mul_prod hqint) (hqint.mul_prod hpint),
      integral_prod_mul, integral_prod_mul]
    have hp0 : 0 ≤ ∫ x, p x ∂μ := integral_nonneg fun x => (Real.exp_pos _).le
    have hq0 : 0 ≤ ∫ x, q x ∂μ := integral_nonneg fun x => (Real.exp_pos _).le
    have hprod := mul_le_mul (integral_exponential_le_one hp)
      (integral_exponential_le_one hq) hq0 (by norm_num : (0 : ℝ) ≤ 1)
    have hprod' : (∫ x, p x ∂μ) * (∫ x, q x ∂μ) ≤ 1 := by
      simpa only [p, q, mul_one] using hprod
    nlinarith
  let f : ℝ × ℝ → ℝ := fun z => Real.exp (-|z.1 - z.2| / 4)
  let g : ℝ × ℝ → ℝ := fun z => Real.exp (|z.1 - z.2| / 4)
  have hfsq (z : ℝ × ℝ) : f z ^ 2 = K z := by
    dsimp [f, K, cornerKernel]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hgsq (z : ℝ × ℝ) : g z ^ 2 = J z := by
    dsimp [g, J]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hfg (z : ℝ × ℝ) : f z * g z = 1 := by
    dsimp [f, g]
    have he : -|z.1 - z.2| / 4 + |z.1 - z.2| / 4 = 0 := by ring
    rw [← Real.exp_add, he, Real.exp_zero]
  have hf : MemLp f 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (by dsimp [f]; fun_prop)).mpr (by simpa only [hfsq] using hKint)
  have hg : MemLp g 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (by dsimp [g]; fun_prop)).mpr (by simpa only [hgsq] using hJint)
  have hmass : (∫ z : ℝ × ℝ, (1 : ℝ) ∂μ.prod μ) = (μ.real univ) ^ 2 := by
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one, pow_two] using
      (integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)))
  have hCS := integral_mul_sq_le hf hg
  simp only [hfg, hfsq, hgsq, hmass, hIeq] at hCS
  have hbound := mul_le_mul_of_nonneg_left hIJ (sq_nonneg ‖cornerMean μ‖)
  nlinarith

end VolumePolynomials

end SlopeEntryEnergy

@[expose] public section FourthMoment

/-!
# The full fourth-moment estimate for admissible Fourier matrices

The entry measures are arbitrary finite Borel measures on the real line.
Every matrix, energy, mass and moment in this statement is computed from those
measures. The proof uses the actual signed determinant measure and the proved
logarithmic energy estimate; no singular-value or spectral representation is
assumed as an additional hypothesis.
-/

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

theorem signedSlopeFourier_zero (ν : SignedMeasure ℝ) :
    signedSlopeFourier ν 0 = (ν univ : ℂ) := by
  rw [signedSlopeFourier_jordan, charFun_zero, charFun_zero,
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν MeasurableSet.univ,
    Complex.ofReal_sub]

theorem slopeDeterminantMeasure_mass
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)] :
    slopeDeterminantMeasure ρ univ = (slopeMassMatrix ρ).det := by
  have h := signedSlopeFourier_determinant ρ 0
  rw [signedSlopeFourier_zero, slopeFourierMatrix_zero] at h
  apply Complex.ofReal_injective
  simpa only [Matrix.det_fin_two, Matrix.map_apply, Complex.ofReal_sub,
    Complex.ofReal_mul] using h

/-- The second moment of the corner measure. -/
noncomputable def slopeSecondMoment (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) : ℝ :=
  ∫ ξ : ℝ, matrixSecondTrace (slopeFourierMatrix ρ ξ) ∂cornerSpectralMeasure

/-- The fourth moment of the corner measure. -/
noncomputable def slopeFourthMoment (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) : ℝ :=
  ∫ ξ : ℝ, matrixFourthTrace (slopeFourierMatrix ρ ξ) ∂cornerSpectralMeasure

theorem integrable_slopeSecondTrace
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)] :
    Integrable (fun ξ : ℝ => matrixSecondTrace (slopeFourierMatrix ρ ξ))
      cornerSpectralMeasure := by
  simp only [matrixSecondTrace_eq_sum, Fin.sum_univ_two, slopeFourierMatrix]
  exact ((integrable_spectral_normSq (ρ 0 0)).add (integrable_spectral_normSq (ρ 0 1))).add
    ((integrable_spectral_normSq (ρ 1 0)).add (integrable_spectral_normSq (ρ 1 1)))

theorem slopeSecondMoment_eq_entry_energies
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)] :
    slopeSecondMoment ρ = ∑ i, ∑ j, ‖cornerMean (ρ i j)‖ ^ 2 := by
  simp only [slopeSecondMoment, matrixSecondTrace_eq_sum, Fin.sum_univ_two, slopeFourierMatrix]
  erw [integral_add
      ((integrable_spectral_normSq (ρ 0 0)).add (integrable_spectral_normSq (ρ 0 1)))
      ((integrable_spectral_normSq (ρ 1 0)).add (integrable_spectral_normSq (ρ 1 1))),
    integral_add (integrable_spectral_normSq (ρ 0 0)) (integrable_spectral_normSq (ρ 0 1)),
    integral_add (integrable_spectral_normSq (ρ 1 0)) (integrable_spectral_normSq (ρ 1 1))]
  simp only [corner_spectral_energy]

theorem integrable_slopeDeterminantEnergy
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) :
    Integrable (fun ξ : ℝ => matrixDeterminantEnergy (slopeFourierMatrix ρ ξ))
      cornerSpectralMeasure := by
  apply (integrable_const (1 : ℝ)).mono' ?_ ?_
  · dsimp [matrixDeterminantEnergy, slopeFourierMatrix]
    simp only [Matrix.det_fin_two, slopeFourierMatrix, ← Complex.sq_norm]
    fun_prop
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (matrixDeterminantEnergy_nonneg _)]
      exact contraction_determinant_le_one _ (admissible_fourier_contraction ρ hρ ξ)

theorem integrable_slopeFourthTrace
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) :
    Integrable (fun ξ : ℝ => matrixFourthTrace (slopeFourierMatrix ρ ξ))
      cornerSpectralMeasure := by
  apply (integrable_const (4 : ℝ)).mono' ?_ ?_
  · simp_rw [matrixFourthTrace_eq]
    exact ((integrable_slopeSecondTrace ρ).aestronglyMeasurable.pow 2).sub
      ((integrable_slopeDeterminantEnergy ρ hρ).aestronglyMeasurable.const_mul 2)
  · apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixFourthTrace_nonneg _), matrixFourthTrace_eq]
    have ht := matrixSecondTrace_nonneg (slopeFourierMatrix ρ ξ)
    have hd := matrixDeterminantEnergy_nonneg (slopeFourierMatrix ρ ξ)
    have hF := admissible_fourier_contraction ρ hρ ξ
    have hlow := contraction_determinant_lower _ hF
    have hupp := contraction_determinant_le_one _ hF
    have ht2 : matrixSecondTrace (slopeFourierMatrix ρ ξ) ≤ 2 := by linarith
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht2)]

/-- Both integrated matrix inequalities use the actual spectral probability measure. -/
theorem slopeFourthMoment_determinant_bounds
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) :
    slopeFourthMoment ρ ≤ 1 + (slopeMassMatrix ρ).det ^ 2 * (slopeSecondMoment ρ - 1) ∧
      (1 - (slopeMassMatrix ρ).det ^ 2) * cornerSignedEnergy (slopeDeterminantMeasure ρ) ≤
        slopeSecondMoment ρ - slopeFourthMoment ρ := by
  have hpoint (ξ : ℝ) := matrixFourthTrace_bounds (slopeFourierMatrix ρ ξ)
    ((slopeMassMatrix ρ).map Complex.ofReal)
    (admissible_fourier_contraction ρ hρ ξ) (admissible_mass_contraction ρ hρ)
    (admissible_fourier_domination ρ ξ)
  simp only [matrixDeterminantEnergy_ofReal] at hpoint
  constructor
  · have h := integral_mono (integrable_slopeFourthTrace ρ hρ)
      ((integrable_const (1 : ℝ)).add
        (((integrable_slopeSecondTrace ρ).sub (integrable_const (1 : ℝ))).const_mul
          ((slopeMassMatrix ρ).det ^ 2))) (fun ξ => (hpoint ξ).1)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h
    erw [integral_add (integrable_const (1 : ℝ))
        (((integrable_slopeSecondTrace ρ).sub (integrable_const (1 : ℝ))).const_mul
          ((slopeMassMatrix ρ).det ^ 2)), integral_const_mul,
      integral_sub (integrable_slopeSecondTrace ρ) (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul] at h
    simpa only [slopeFourthMoment, slopeSecondMoment] using h
  · have h := integral_mono
      ((integrable_slopeDeterminantEnergy ρ hρ).const_mul (1 - (slopeMassMatrix ρ).det ^ 2))
      ((integrable_slopeSecondTrace ρ).sub (integrable_slopeFourthTrace ρ hρ))
      (fun ξ => (hpoint ξ).2)
    dsimp only [Pi.sub_apply] at h
    erw [integral_const_mul,
      ← determinant_measure_energy,
      integral_sub (integrable_slopeSecondTrace ρ) (integrable_slopeFourthTrace ρ hρ)] at h
    simpa only [slopeFourthMoment, slopeSecondMoment] using h

/-- A uniform gap for the genuine determinant mass when the second moment is small. -/
theorem admissible_determinant_gap
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) (hsmall : slopeSecondMoment ρ ≤ 3 / 2) :
    (slopeMassMatrix ρ).det ^ 2 ≤ 31 / 32 := by
  apply nonnegative_mass_matrix_determinant_gap (slopeMassMatrix ρ)
    (fun i j => ‖cornerMean (ρ i j)‖ ^ 2)
  · exact fun i j => measureReal_nonneg
  · exact fun i j => slope_mass_le_one (ρ i j)
      (admissible_entry_negative_moment hρ i j) (admissible_entry_positive_moment hρ i j)
  · exact fun i j => sq_nonneg _
  · exact fun i j => slope_entry_mass_fourth_le_energy (ρ i j)
      (admissible_entry_negative_moment hρ i j) (admissible_entry_positive_moment hρ i j)
  · rwa [← slopeSecondMoment_eq_entry_energies]

/-- Elementary monotonicity of the logarithmic energy scale, proved from log's
supporting-line inequality rather than a differentiability assumption. -/
theorem mul_log_exp_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * Real.log (Real.exp 1 / x) ≤ y * Real.log (Real.exp 1 / y) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hlog : Real.log (Real.exp 1 / x) =
      Real.log (Real.exp 1 / y) + Real.log (y / x) := by
    rw [Real.log_div (Real.exp_ne_zero _) hx.ne', Real.log_div (Real.exp_ne_zero _) hy0.ne',
      Real.log_div hy0.ne' hx.ne']
    ring
  have hLy : 1 ≤ Real.log (Real.exp 1 / y) := by
    rw [Real.log_div (Real.exp_ne_zero _) hy0.ne', Real.log_exp]
    linarith [Real.log_nonpos hy0.le hy]
  have hsec := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy0 hx)) hx.le
  have hsec' : x * Real.log (y / x) ≤ y - x := by
    convert hsec using 1
    field_simp [hx.ne']
  rw [hlog, mul_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hLy)]

theorem log_inverse_ge_one {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ Real.exp (-1)) :
    1 ≤ Real.log (1 / ε) := by
  have hlog := Real.log_le_log hε hsmall
  rw [Real.log_exp] at hlog
  rw [Real.log_div one_ne_zero hε.ne', Real.log_one]
  linarith

theorem logarithmic_energy_scale_bound {E ε : ℝ} (hE : 0 < E) (hε : 0 < ε)
    (hEε : E ≤ 32 * ε) (hsmall : ε ≤ 1 / 64) (hlog : 1 ≤ Real.log (1 / ε)) :
    E * Real.log (Real.exp 1 / E) ≤ 64 * ε * Real.log (1 / ε) := by
  have h32 : 0 < 32 * ε := by positivity
  have hmono := mul_log_exp_div_mono hE hEε (by linarith : 32 * ε ≤ 1)
  have hlog32 : Real.log (Real.exp 1 / (32 * ε)) ≤ 1 + Real.log (1 / ε) := by
    have harg : Real.exp 1 / (32 * ε) ≤ Real.exp 1 / ε := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le hε
      linarith
    have h := Real.log_le_log (div_pos (Real.exp_pos _) h32) harg
    rw [Real.log_div (Real.exp_ne_zero _) hε.ne', Real.log_exp] at h
    rw [Real.log_div one_ne_zero hε.ne', Real.log_one]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog32 h32.le
  nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hlog)]

/-- The determinant gap with explicit universal constants and a sufficiently small
range. This retains every admissible finite slope measure, not just polygons or
atomic measures. -/
theorem slope_fourth_moment_bound
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) [∀ i j, IsFiniteMeasure (ρ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ min (1 / 64) (Real.exp (-1)))
    (hsecond : slopeSecondMoment ρ = 1 + ε) :
    slopeFourthMoment ρ ≤ 1 + 2176 * ε ^ 2 * Real.log (1 / ε) := by
  have hε64 : ε ≤ 1 / 64 := hsmall.trans (min_le_left _ _)
  have hεexp : ε ≤ Real.exp (-1) := hsmall.trans (min_le_right _ _)
  have hlog : 1 ≤ Real.log (1 / ε) := log_inverse_ge_one hε hεexp
  have hL0 : 0 ≤ Real.log (1 / ε) := zero_le_one.trans hlog
  by_cases hfourth : slopeFourthMoment ρ ≤ 1
  · exact hfourth.trans (le_add_of_nonneg_right (by positivity))
  have hfourth' : 1 < slopeFourthMoment ρ := lt_of_not_ge hfourth
  let E := cornerSignedEnergy (slopeDeterminantMeasure ρ)
  let β := (slopeMassMatrix ρ).det ^ 2
  have hβ0 : 0 ≤ β := sq_nonneg _
  have hβgap : β ≤ 31 / 32 := admissible_determinant_gap ρ hρ (by rw [hsecond]; linarith)
  obtain ⟨hupper, hlower⟩ := slopeFourthMoment_determinant_bounds ρ hρ
  change slopeFourthMoment ρ ≤ 1 + β * (slopeSecondMoment ρ - 1) at hupper
  change (1 - β) * E ≤ slopeSecondMoment ρ - slopeFourthMoment ρ at hlower
  rw [hsecond] at hupper hlower
  have hE0 : 0 ≤ E := cornerSignedEnergy_nonneg _
  have hEε : E ≤ 32 * ε := by
    have hgapE := mul_le_mul_of_nonneg_right hβgap hE0
    nlinarith
  have hmoment := slopeDeterminantMeasure_exponential_moment ρ hρ
  have hmass := logarithmic_mass_bound (slopeDeterminantMeasure ρ) hmoment
  have hEpos : 0 < E := by
    by_contra hn
    have hzero : E = 0 := le_antisymm (le_of_not_gt hn) hE0
    have hmzero := hmass.1 hzero
    rw [slopeDeterminantMeasure_mass] at hmzero
    have hβzero : β = 0 := by dsimp [β]; rw [hmzero]; norm_num
    rw [hβzero] at hupper
    linarith
  have hmassBound := hmass.2 hEpos (by change E ≤ 1 / 2; linarith)
  rw [slopeDeterminantMeasure_mass, sq_abs] at hmassBound
  change β ≤ 34 * E * Real.log (Real.exp 1 / E) at hmassBound
  have hscale := logarithmic_energy_scale_bound hEpos hε hEε hε64 hlog
  have hβ : β ≤ 2176 * ε * Real.log (1 / ε) := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hβ hε.le
  nlinarith

end VolumePolynomials

end FourthMoment

@[expose] public section PolygonCornerMeasures

/-! # Literal finite corner measures and their geometric second moment

The four measures are constructed from the actual facet representation. Axis
vectors have zero mass. Their admissibility follows from the actual projection
widths, and the spectral second moment is exactly twice the area deficit.
-/

noncomputable section
open Set MeasureTheory Matrix
open scoped ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

/-- Index zero for a nonnegative coordinate and one for a negative coordinate. -/
def signIndex (x : ℝ) : Fin 2 := if 0 ≤ x then 0 else 1

/-- Logarithm of the ratio of the absolute vertical and horizontal components. -/
def atomSlope (e : Plane) : ℝ := Real.log (|e.2| / |e.1|)

/-- Geometric mean of the absolute horizontal and vertical components. -/
def atomWeight (e : Plane) : ℝ≥0 :=
  NNReal.mk (Real.sqrt (|e.1| * |e.2|)) (Real.sqrt_nonneg _)

/-- Point mass of the edge weight at the logarithmic slope. -/
def slopeAtom (e : Plane) : Measure ℝ := atomWeight e • Measure.dirac (atomSlope e)

instance slopeAtom_finite (e : Plane) : IsFiniteMeasure (slopeAtom e) := by
  unfold slopeAtom
  infer_instance

/-- Corner feature at the slope multiplied by the edge weight. -/
def atomFeature (e : Plane) : Lp ℝ 2 (volume : Measure ℝ) :=
  (atomWeight e : ℝ) • cornerFeature (atomSlope e)

/-- Slope atom in the sign sector containing the edge and zero in every other sector. -/
def cornerAtom (e : Plane) (i j : Fin 2) : Measure ℝ :=
  if signIndex e.1 = i ∧ signIndex e.2 = j then slopeAtom e else 0

instance cornerAtom_finite (e : Plane) (i j : Fin 2) : IsFiniteMeasure (cornerAtom e i j) := by
  unfold cornerAtom
  split_ifs <;> infer_instance

/-- Matrix of slope measures obtained by summing the edge atoms in each sign sector. -/
def cornerMatrix {ι : Type*} [Fintype ι] (e : ι → Plane) :
    Matrix (Fin 2) (Fin 2) (Measure ℝ) := fun i j => ∑ k, cornerAtom (e k) i j

instance cornerMatrix_finite {ι : Type*} [Fintype ι] (e : ι → Plane) (i j : Fin 2) :
    IsFiniteMeasure (cornerMatrix e i j) := by
  unfold cornerMatrix
  infer_instance

theorem integrable_slopeAtom (e : Plane) (f : ℝ → ℝ) : Integrable f (slopeAtom e) :=
  (integrable_dirac (f := f) (a := atomSlope e) eNorm_lt_top).smul_measure_nnreal

theorem integrable_cornerAtom (e : Plane) (i j : Fin 2) (f : ℝ → ℝ) :
    Integrable f (cornerAtom e i j) := by
  unfold cornerAtom
  split_ifs
  · exact integrable_slopeAtom e f
  · exact integrable_zero_measure

theorem integrable_cornerMatrix {ι : Type*} [Fintype ι] (e : ι → Plane)
    (i j : Fin 2) (f : ℝ → ℝ) : Integrable f (cornerMatrix e i j) := by
  exact integrable_finsetSum_measure.mpr (fun k _ => integrable_cornerAtom (e k) i j f)

theorem integral_slopeAtom (e : Plane) (f : ℝ → ℝ) :
    (∫ x, f x ∂slopeAtom e) = (atomWeight e : ℝ) * f (atomSlope e) := by
  change (∫ x, f x ∂(atomWeight e • Measure.dirac (atomSlope e))) = _
  rw [integral_smul_nnreal_measure, integral_dirac]
  rfl

theorem slopeAtom_exponential_moments (e : Plane) :
    (∫ x, Real.exp ((-1 / 2 : ℝ) * x) ∂slopeAtom e) ≤ |e.1| ∧
      (∫ x, Real.exp ((1 / 2 : ℝ) * x) ∂slopeAtom e) ≤ |e.2| := by
  rw [integral_slopeAtom, integral_slopeAtom]
  change Real.sqrt (|e.1| * |e.2|) * Real.exp ((-1 / 2 : ℝ) * Real.log (|e.2| / |e.1|)) ≤ |e.1| ∧
    Real.sqrt (|e.1| * |e.2|) * Real.exp ((1 / 2 : ℝ) * Real.log (|e.2| / |e.1|)) ≤ |e.2|
  by_cases hx : e.1 = 0
  · simp [hx, abs_nonneg e.2]
  by_cases hy : e.2 = 0
  · simp [hy, abs_nonneg e.1]
  have h := HalfZonotope.atom_exponential_moments (abs_pos.mpr hx) (abs_pos.mpr hy)
  constructor
  · convert h.1.le using 1; congr 2; ring
  · convert h.2.le using 1; congr 2; ring

theorem integral_cornerMatrix_row {ι : Type*} [Fintype ι] (e : ι → Plane)
    (i : Fin 2) (f : ℝ → ℝ) :
    (∑ j, ∫ x, f x ∂cornerMatrix e i j) =
      ∑ k, if signIndex (e k).1 = i then ∫ x, f x ∂slopeAtom (e k) else 0 := by
  simp only [cornerMatrix, integral_finsetSum_measure
    (fun k _ => integrable_cornerAtom (e k) i _ f)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : signIndex (e k).1 = i
  · simp only [cornerAtom, hi, true_and, ite_true]
    by_cases hs : 0 ≤ (e k).2 <;> simp [signIndex, hs]
  · simp [cornerAtom, hi]

theorem integral_cornerMatrix_col {ι : Type*} [Fintype ι] (e : ι → Plane)
    (j : Fin 2) (f : ℝ → ℝ) :
    (∑ i, ∫ x, f x ∂cornerMatrix e i j) =
      ∑ k, if signIndex (e k).2 = j then ∫ x, f x ∂slopeAtom (e k) else 0 := by
  simp only [cornerMatrix, integral_finsetSum_measure
    (fun k _ => integrable_cornerAtom (e k) _ j f)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hj : signIndex (e k).2 = j
  · simp only [cornerAtom, hj, and_true, ite_true]
    by_cases hs : 0 ≤ (e k).1 <;> simp [signIndex, hs]
  · simp [cornerAtom, hj]

theorem sign_part_bound (x a : ℝ) (r : Fin 2) (ha : a ≤ |x|) :
    (if signIndex x = r then a else 0) ≤
      if r = 0 then max x 0 else max (-x) 0 := by
  fin_cases r
  · by_cases hx : 0 ≤ x
    · simpa [signIndex, hx, abs_of_nonneg hx, max_eq_left hx] using ha
    · simp [signIndex, hx, max_eq_right (le_of_not_ge hx)]
  · by_cases hx : 0 ≤ x
    · simp [signIndex, hx]
    · simpa [signIndex, hx, abs_of_nonpos (le_of_not_ge hx),
        max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))] using ha

theorem Represents.row_moment_le_width {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) (i : Fin 2) :
    (∑ j, ∫ x, Real.exp ((-1 / 2 : ℝ) * x) ∂cornerMatrix e i j) ≤ width P := by
  rw [integral_cornerMatrix_row]
  calc
    _ ≤ ∑ k, if i = 0 then max (e k).1 0 else max (-(e k).1) 0 :=
      Finset.sum_le_sum (fun k _ => sign_part_bound _ _ i (slopeAtom_exponential_moments (e k)).1)
    _ = width P := by
      fin_cases i
      · simpa using h.signed_variation.1
      · simpa using h.signed_variation.2.2.1

theorem Represents.col_moment_le_height {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) (j : Fin 2) :
    (∑ i, ∫ x, Real.exp ((1 / 2 : ℝ) * x) ∂cornerMatrix e i j) ≤ height P := by
  rw [integral_cornerMatrix_col]
  calc
    _ ≤ ∑ k, if j = 0 then max (e k).2 0 else max (-(e k).2) 0 :=
      Finset.sum_le_sum (fun k _ => sign_part_bound _ _ j (slopeAtom_exponential_moments (e k)).2)
    _ = height P := by
      fin_cases j
      · simpa using h.signed_variation.2.1
      · simpa using h.signed_variation.2.2.2

theorem cornerMatrix_moment_eq_ofReal_integral {ι : Type*} [Fintype ι]
    (e : ι → Plane) (i j : Fin 2) (a : ℝ) :
    slopeExponentialMoment (cornerMatrix e i j) a =
      ENNReal.ofReal (∫ x, Real.exp (a * x) ∂cornerMatrix e i j) := by
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_cornerMatrix e i j _)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm

/-- Admissibility is proved for the genuine nonnegative exponential integrals. -/
theorem Represents.admissible {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e)
    (hw : width P = 1) (hh : height P = 1) : IsAdmissibleSlopeMatrix (cornerMatrix e) := by
  constructor
  · intro i
    simp_rw [cornerMatrix_moment_eq_ofReal_integral]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg
      (fun x => (Real.exp_pos ((-1 / 2 : ℝ) * x)).le))]
    have hm := h.row_moment_le_width i
    rw [hw] at hm
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm
  · intro j
    simp_rw [cornerMatrix_moment_eq_ofReal_integral]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg
      (fun x => (Real.exp_pos ((1 / 2 : ℝ) * x)).le))]
    have hm := h.col_moment_le_height j
    rw [hh] at hm
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm

@[simp] theorem cornerMean_slopeAtom (e : Plane) : cornerMean (slopeAtom e) = atomFeature e := by
  simp only [cornerMean, slopeAtom, integral_smul_nnreal_measure, integral_dirac,
    NNReal.smul_def, atomFeature]

theorem inner_atomFeature (e f : Plane) :
    ⟪atomFeature e, atomFeature f⟫_ℝ = min (|e.1| * |f.2|) (|f.1| * |e.2|) := by
  simp only [atomFeature, real_inner_smul_left, real_inner_smul_right,
    inner_cornerFeature, atomWeight, NNReal.coe_mk, atomSlope]
  rw [← mul_assoc]
  change Real.sqrt (|f.1| * |f.2|) * Real.sqrt (|e.1| * |e.2|) *
    cornerKernel (Real.log (|e.2| / |e.1|)) (Real.log (|f.2| / |f.1|)) = _
  rw [mul_comm (Real.sqrt (|f.1| * |f.2|)) (Real.sqrt (|e.1| * |e.2|))]
  exact HalfZonotope.weighted_cornerKernel (abs_nonneg e.1) (abs_nonneg e.2)
    (abs_nonneg f.1) (abs_nonneg f.2)

theorem cornerMean_cornerAtom (e : Plane) (i j : Fin 2) :
    cornerMean (cornerAtom e i j) =
      if signIndex e.1 = i ∧ signIndex e.2 = j then atomFeature e else 0 := by
  unfold cornerAtom
  split_ifs
  · exact cornerMean_slopeAtom e
  · simp [cornerMean]

theorem cornerMean_cornerMatrix {ι : Type*} [Fintype ι] (e : ι → Plane) (i j : Fin 2) :
    cornerMean (cornerMatrix e i j) = ∑ k, cornerMean (cornerAtom (e k) i j) := by
  exact integral_finsetSum_measure (fun k _ => integrable_cornerFeature (cornerAtom (e k) i j))

theorem signIndex_eq_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signIndex a = signIndex b ↔ 0 < a * b := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · simp [signIndex, not_le_of_gt ha, not_le_of_gt hb, mul_pos_of_neg_of_neg ha hb]
  · simp [signIndex, not_le_of_gt ha, hb.le, not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg ha.le hb.le)]
  · simp [signIndex, ha.le, not_le_of_gt hb, not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos ha.le hb.le)]
  · simp [signIndex, ha.le, hb.le, mul_pos ha hb]

theorem cornerAtom_inner_sum (e f : Plane) :
    (∑ i, ∑ j, ⟪cornerMean (cornerAtom e i j), cornerMean (cornerAtom f i j)⟫_ℝ) =
      if signIndex e.1 = signIndex f.1 ∧ signIndex e.2 = signIndex f.2
        then ⟪atomFeature e, atomFeature f⟫_ℝ else 0 := by
  have h (i j : Fin 2) :
      ⟪cornerMean (cornerAtom e i j), cornerMean (cornerAtom f i j)⟫_ℝ =
        if signIndex e.1 = i then if signIndex e.2 = j then
          (if signIndex e.1 = signIndex f.1 ∧ signIndex e.2 = signIndex f.2
            then ⟪atomFeature e, atomFeature f⟫_ℝ else 0) else 0 else 0 := by
    rw [cornerMean_cornerAtom, cornerMean_cornerAtom]
    by_cases hi : signIndex e.1 = i <;> by_cases hj : signIndex e.2 = j
    · subst i
      subst j
      by_cases hf : signIndex e.1 = signIndex f.1 ∧ signIndex e.2 = signIndex f.2
      · simp [hf.1, hf.2]
      · have hf' : ¬(signIndex f.1 = signIndex e.1 ∧ signIndex f.2 = signIndex e.2) :=
          fun h => hf ⟨h.1.symm, h.2.symm⟩
        simp [hf, hf']
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  simp_rw [h]
  simp

theorem pairKernel_eq_cornerAtom_inner (e f : Plane) :
    pairKernel e f = ∑ i, ∑ j,
      ⟪cornerMean (cornerAtom e i j), cornerMean (cornerAtom f i j)⟫_ℝ := by
  rw [cornerAtom_inner_sum, inner_atomFeature, pairKernel_eq_min]
  by_cases he1 : e.1 = 0
  · simp [he1, mul_nonneg (abs_nonneg f.1) (abs_nonneg e.2)]
  by_cases he2 : e.2 = 0
  · simp [he2, mul_nonneg (abs_nonneg e.1) (abs_nonneg f.2)]
  by_cases hf1 : f.1 = 0
  · simp [hf1, mul_nonneg (abs_nonneg e.1) (abs_nonneg f.2)]
  by_cases hf2 : f.2 = 0
  · simp [hf2, mul_nonneg (abs_nonneg f.1) (abs_nonneg e.2)]
  simp only [signIndex_eq_iff he1 hf1, signIndex_eq_iff he2 hf2]
  congr 1
  rw [mul_comm |e.2| |f.1|]

theorem cornerPairing_eq_matrix_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → Plane) (f : κ → Plane) :
    cornerPairing e f = ∑ i, ∑ j,
      ⟪cornerMean (cornerMatrix e i j), cornerMean (cornerMatrix f i j)⟫_ℝ := by
  simp_rw [cornerMean_cornerMatrix, sum_inner, inner_sum]
  simp_rw [cornerPairing, pairKernel_eq_cornerAtom_inner]
  let g (a : ι) (b : κ) (i j : Fin 2) :=
    ⟪cornerMean (cornerAtom (e a) i j), cornerMean (cornerAtom (f b) i j)⟫_ℝ
  change (∑ a, ∑ b, ∑ i, ∑ j, g a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, g a b i j
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, g a b i j :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ i, ∑ a, ∑ b, ∑ j, g a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, g a b i j :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ i, ∑ j, ∑ a, ∑ b, g a b i j :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- Formula for the polygon using the Cauchy spectral measure. -/
theorem Represents.second_moment {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) :
    slopeSecondMoment (cornerMatrix e) =
      2 * (width P * height P - volume.real (P : Set Plane)) := by
  have ha := h.area_identity
  rw [cornerPairing_eq_matrix_inner] at ha
  simp only [real_inner_self_eq_norm_sq] at ha
  rw [slopeSecondMoment_eq_entry_energies]
  linarith

theorem Represents.unit_second_moment {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e)
    (hw : width P = 1) (hh : height P = 1) :
    slopeSecondMoment (cornerMatrix e) = 2 * (1 - volume.real (P : Set Plane)) := by
  rw [h.second_moment, hw, hh, one_mul]

end VolumePolynomials.PlanarEdges

end
end PolygonCornerMeasures

end Papers.HeineShephard
