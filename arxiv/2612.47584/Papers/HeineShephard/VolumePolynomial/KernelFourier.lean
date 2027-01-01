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
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section MatrixDeterminantReduction

/-!
# The two-by-two determinant reduction for the fourth moment

All quantities below are the traces and determinant of an actual complex matrix.
The contraction predicate is the usual squared Euclidean norm inequality, and is
proved equivalent to positivity of `1 - Fᴴ * F`. No singular-value data are assumed.
-/

open Matrix
open scoped BigOperators ComplexOrder

namespace VolumePolynomials

/-- The usual Euclidean contraction condition, with no choice of matrix norm. -/
def IsEuclideanContraction {m n : Type*} [Fintype m] [Fintype n]
    (F : Matrix m n ℂ) : Prop :=
  ∀ x : n → ℂ, (∑ i, Complex.normSq ((F *ᵥ x) i)) ≤ ∑ j, Complex.normSq (x j)

/-- The contraction predicate is precisely the operator-norm bound for the
associated linear map on the standard Euclidean spaces. -/
theorem isEuclideanContraction_iff_operatorNorm_le_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ) :
    IsEuclideanContraction F ↔ ‖F.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  constructor
  · intro h x
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply,
      Complex.sq_norm] using h (WithLp.ofLp x)
  · intro h x
    have hx := h (WithLp.toLp 2 x)
    rw [one_mul] at hx
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply,
      WithLp.ofLp_toLp, Complex.sq_norm] using hsquare

theorem star_dotProduct_self_eq_normSq_sum {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((∑ j, Complex.normSq (x j) : ℝ) : ℂ) := by
  simp only [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Complex.normSq_eq_conj_mul_self.symm

theorem contraction_gram_form {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((1 - Fᴴ * F) *ᵥ x) =
      (((∑ j, Complex.normSq (x j)) - ∑ i, Complex.normSq ((F *ᵥ x) i) : ℝ) : ℂ) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, star_dotProduct_self_eq_normSq_sum,
    star_dotProduct_self_eq_normSq_sum, Complex.ofReal_sub]

theorem isEuclideanContraction_iff_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n ℂ) :
    IsEuclideanContraction F ↔ (1 - Fᴴ * F).PosSemidef := by
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self F)) ?_
    intro x
    rw [contraction_gram_form]
    exact_mod_cast sub_nonneg.mpr (h x)
  · intro h x
    have hx := h.dotProduct_mulVec_nonneg x
    rw [contraction_gram_form] at hx
    have hx' : 0 ≤ (∑ j, Complex.normSq (x j)) - ∑ i, Complex.normSq ((F *ᵥ x) i) := by
      exact_mod_cast hx
    exact sub_nonneg.mp hx'

/-- The weighted row/column Cauchy--Schwarz argument used for admissible matrices. -/
theorem isEuclideanContraction_of_weighted_entries {m n : Type*}
    [Fintype m] [Fintype n] (F : Matrix m n ℂ) (p q : Matrix m n ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hentry : ∀ i j, Complex.normSq (F i j) ≤ p i j * q i j)
    (hrow : ∀ i, ∑ j, p i j ≤ 1) (hcol : ∀ j, ∑ i, q i j ≤ 1) :
    IsEuclideanContraction F := by
  classical
  intro x
  have hrowNorm (i : m) :
      Complex.normSq ((F *ᵥ x) i) ≤ ∑ j, q i j * Complex.normSq (x j) := by
    have htri : ‖(F *ᵥ x) i‖ ≤ ∑ j, ‖F i j‖ * ‖x j‖ := by
      simpa only [mulVec, dotProduct, norm_mul] using
        (norm_sum_le (s := Finset.univ) (f := fun j => F i j * x j))
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => ‖F i j‖ * ‖x j‖) (f := fun j => p i j)
      (g := fun j => q i j * Complex.normSq (x j))
      (fun j _ => hp i j)
      (fun j _ => mul_nonneg (hq i j) (Complex.normSq_nonneg _))
      (fun j _ => by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
        nlinarith [mul_le_mul_of_nonneg_right (hentry i j) (Complex.normSq_nonneg (x j))])
    have hsum : 0 ≤ ∑ j, q i j * Complex.normSq (x j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hq i j) (Complex.normSq_nonneg _)
    have hsquare := (sq_le_sq₀ (norm_nonneg ((F *ᵥ x) i))
      (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
    rw [Complex.sq_norm] at hsquare
    exact hsquare.trans (hcs.trans (by simpa using mul_le_mul_of_nonneg_right (hrow i) hsum))
  calc
    (∑ i, Complex.normSq ((F *ᵥ x) i)) ≤ ∑ i, ∑ j, q i j * Complex.normSq (x j) :=
      Finset.sum_le_sum fun i _ => hrowNorm i
    _ = ∑ j, (∑ i, q i j) * Complex.normSq (x j) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ j, Complex.normSq (x j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa using mul_le_mul_of_nonneg_right (hcol j) (Complex.normSq_nonneg (x j))

/-- The pointwise second spectral moment. -/
def matrixSecondTrace (F : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (Fᴴ * F).trace.re

/-- The pointwise fourth spectral moment. -/
def matrixFourthTrace (F : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ((Fᴴ * F) * (Fᴴ * F)).trace.re

/-- The pointwise determinant energy. -/
def matrixDeterminantEnergy (F : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := Complex.normSq F.det

theorem matrixSecondTrace_eq_sum (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSecondTrace F = ∑ i, ∑ j, Complex.normSq (F i j) := by
  simp [matrixSecondTrace, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
  ring

/-- The complex trace is genuinely real; taking its real part loses no data. -/
theorem gram_trace_eq_real (F : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fᴴ * F).trace = (matrixSecondTrace F : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.add_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

/-- The fourth-moment trace too has zero imaginary part. -/
theorem gram_square_trace_eq_real (F : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Fᴴ * F) * (Fᴴ * F)).trace = (matrixFourthTrace F : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

theorem matrixSecondTrace_nonneg (F : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ matrixSecondTrace F := by
  rw [matrixSecondTrace_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem matrixFourthTrace_nonneg (F : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ matrixFourthTrace F := by
  simpa only [matrixSecondTrace, matrixFourthTrace, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using matrixSecondTrace_nonneg (Fᴴ * F)

theorem matrixDeterminantEnergy_nonneg (F : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ matrixDeterminantEnergy F := Complex.normSq_nonneg _

/-- The Cayley--Hamilton trace identity, expanded and checked in actual matrix entries. -/
theorem matrixFourthTrace_eq (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixFourthTrace F = matrixSecondTrace F ^ 2 - 2 * matrixDeterminantEnergy F := by
  simp [matrixFourthTrace, matrixSecondTrace, matrixDeterminantEnergy,
    Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.det_fin_two,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem det_one_sub_gram (F : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 - Fᴴ * F).det = ((1 - matrixSecondTrace F + matrixDeterminantEnergy F : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [matrixSecondTrace, matrixDeterminantEnergy, Matrix.trace, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.det_fin_two, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem contraction_determinant_lower (F : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsEuclideanContraction F) :
    matrixSecondTrace F - 1 ≤ matrixDeterminantEnergy F := by
  have h := ((isEuclideanContraction_iff_posSemidef F).mp hF).det_nonneg
  rw [det_one_sub_gram] at h
  have hreal : 0 ≤ 1 - matrixSecondTrace F + matrixDeterminantEnergy F := by exact_mod_cast h
  linarith

theorem matrixDeterminantEnergy_le_column_product (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixDeterminantEnergy F ≤
      (Complex.normSq (F 0 0) + Complex.normSq (F 1 0)) *
        (Complex.normSq (F 0 1) + Complex.normSq (F 1 1)) := by
  have h := Complex.normSq_nonneg (star (F 0 0) * F 0 1 + star (F 1 0) * F 1 1)
  simp only [matrixDeterminantEnergy, Matrix.det_fin_two, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at *
  nlinarith

theorem contraction_determinant_le_one (F : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsEuclideanContraction F) : matrixDeterminantEnergy F ≤ 1 := by
  have h0 := hF ![1, 0]
  have h1 := hF ![0, 1]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
    Complex.normSq_one, Complex.normSq_zero] at h0 h1
  have hnonneg : 0 ≤ Complex.normSq (F 0 1) + Complex.normSq (F 1 1) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact (matrixDeterminantEnergy_le_column_product F).trans (by nlinarith)

/-- Scalar algebra behind the fourth-moment improvement. -/
theorem fourth_moment_scalar_bounds {t d b : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (htb : t ≤ 1 + b) (hdt : t - 1 ≤ d) :
    t ^ 2 - 2 * d ≤ 1 + b * (t - 1) ∧
      (1 - b) * d ≤ t - (t ^ 2 - 2 * d) := by
  constructor
  · by_cases ht1 : t ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 1 + t - b)]
    · have ht1' : 0 ≤ t - 1 := by linarith
      nlinarith [mul_nonneg ht1' (by linarith : 0 ≤ b - (t - 1))]
  · by_cases ht1 : t ≤ 1
    · nlinarith [mul_nonneg hb hd, mul_nonneg ht (sub_nonneg.mpr ht1)]
    · have ht1' : 0 ≤ t - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdt (by linarith : 0 ≤ 1 + b)
      nlinarith [mul_nonneg ht1' (sub_nonneg.mpr htb)]

/-- Pointwise fourth-moment control for an entrywise dominated pair of contractions. -/
theorem matrixFourthTrace_bounds (F M : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsEuclideanContraction F) (hM : IsEuclideanContraction M)
    (hdom : ∀ i j, Complex.normSq (F i j) ≤ Complex.normSq (M i j)) :
    matrixFourthTrace F ≤ 1 + matrixDeterminantEnergy M * (matrixSecondTrace F - 1) ∧
      (1 - matrixDeterminantEnergy M) * matrixDeterminantEnergy F ≤
        matrixSecondTrace F - matrixFourthTrace F := by
  have htrace : matrixSecondTrace F ≤ matrixSecondTrace M := by
    simp only [matrixSecondTrace_eq_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdom i j
  have hbound : matrixSecondTrace F ≤ 1 + matrixDeterminantEnergy M := by
    linarith [contraction_determinant_lower M hM]
  rw [matrixFourthTrace_eq]
  exact fourth_moment_scalar_bounds (matrixSecondTrace_nonneg F)
    (matrixDeterminantEnergy_nonneg F) (matrixDeterminantEnergy_nonneg M)
    (contraction_determinant_le_one M hM) hbound (contraction_determinant_lower F hF)

/-- A small entry energy forces a quantitative gap in its mass fourth power. -/
theorem mass_fourth_le_of_small_energy {m I : ℝ}
    (hmoment : m ^ 4 ≤ I * (2 - I)) (hsmall : I ≤ 3 / 4) :
    m ^ 4 ≤ 15 / 16 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 4 - I)
    (by linarith : 0 ≤ 5 / 4 - I)]

theorem determinant_gap_of_entry {D m I : ℝ} (_hm : 0 ≤ m)
    (hdom : |D| ≤ m) (hmoment : m ^ 4 ≤ I * (2 - I)) (hsmall : I ≤ 3 / 4) :
    D ^ 2 ≤ 31 / 32 := by
  have hpow : |D| ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (abs_nonneg D) hdom 4
  rw [(by decide : Even (4 : ℕ)).pow_abs] at hpow
  have hm4 := mass_fourth_le_of_small_energy hmoment hsmall
  nlinarith [sq_nonneg (D ^ 2 - 1)]

/-- A rational uniform determinant gap. The hypotheses are precisely the entry
mass/energy consequences of the two exponential moment bounds. -/
theorem nonnegative_mass_matrix_determinant_gap (M I : Matrix (Fin 2) (Fin 2) ℝ)
    (hm0 : ∀ i j, 0 ≤ M i j) (hm1 : ∀ i j, M i j ≤ 1)
    (hI0 : ∀ i j, 0 ≤ I i j)
    (hentry : ∀ i j, M i j ^ 4 ≤ I i j * (2 - I i j))
    (hsmall : (∑ i, ∑ j, I i j) ≤ 3 / 2) :
    M.det ^ 2 ≤ 31 / 32 := by
  have hsum : I 0 0 + I 0 1 + (I 1 0 + I 1 1) ≤ 3 / 2 := by
    simpa only [Fin.sum_univ_two] using hsmall
  by_cases hdiag : M 0 1 * M 1 0 ≤ M 0 0 * M 1 1
  · have hD : 0 ≤ M.det := by rw [Matrix.det_fin_two]; linarith
    have h00 : |M.det| ≤ M 0 0 := by
      rw [abs_of_nonneg hD, Matrix.det_fin_two]
      have hprod := mul_le_mul_of_nonneg_left (hm1 1 1) (hm0 0 0)
      nlinarith [mul_nonneg (hm0 0 1) (hm0 1 0)]
    have h11 : |M.det| ≤ M 1 1 := by
      rw [abs_of_nonneg hD, Matrix.det_fin_two]
      have hprod := mul_le_mul_of_nonneg_right (hm1 0 0) (hm0 1 1)
      nlinarith [mul_nonneg (hm0 0 1) (hm0 1 0)]
    by_cases hI : I 0 0 ≤ 3 / 4
    · exact determinant_gap_of_entry (hm0 0 0) h00 (hentry 0 0) hI
    · exact determinant_gap_of_entry (hm0 1 1) h11 (hentry 1 1)
        (by linarith [hI0 0 1, hI0 1 0])
  · have hD : M.det ≤ 0 := by rw [Matrix.det_fin_two]; linarith
    have h01 : |M.det| ≤ M 0 1 := by
      rw [abs_of_nonpos hD, Matrix.det_fin_two]
      have hprod := mul_le_mul_of_nonneg_left (hm1 1 0) (hm0 0 1)
      nlinarith [mul_nonneg (hm0 0 0) (hm0 1 1)]
    have h10 : |M.det| ≤ M 1 0 := by
      rw [abs_of_nonpos hD, Matrix.det_fin_two]
      have hprod := mul_le_mul_of_nonneg_right (hm1 0 1) (hm0 1 0)
      nlinarith [mul_nonneg (hm0 0 0) (hm0 1 1)]
    by_cases hI : I 0 1 ≤ 3 / 4
    · exact determinant_gap_of_entry (hm0 0 1) h01 (hentry 0 1) hI
    · exact determinant_gap_of_entry (hm0 1 0) h10 (hentry 1 0)
        (by linarith [hI0 0 0, hI0 1 1])

theorem matrixDeterminantEnergy_ofReal (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixDeterminantEnergy (M.map Complex.ofReal) = M.det ^ 2 := by
  simp only [matrixDeterminantEnergy, Matrix.det_fin_two, Matrix.map_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.normSq_ofReal, pow_two]

end VolumePolynomials

end MatrixDeterminantReduction

@[expose] public section SlopeMeasureMoments

/-!
# Exponential moment bounds for arbitrary finite slope measures

Admissibility uses nonnegative Lebesgue integrals. Thus an infinite exponential
moment cannot be mistaken for a vanishing Bochner integral. The real integrals
and the weighted contraction are derived only after integrability is proved.
-/

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators MeasureTheory InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

/-- The exponential moment, with its genuine extended nonnegative value. -/
noncomputable def slopeExponentialMoment (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x)) ∂μ

theorem slopeExponentialMoment_integrable {μ : Measure ℝ} {a : ℝ}
    (h : slopeExponentialMoment μ a < ∞) :
    Integrable (fun x : ℝ => Real.exp (a * x)) μ := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr h⟩

theorem integral_exponential_eq_moment (μ : Measure ℝ) (a : ℝ) :
    (∫ x : ℝ, Real.exp (a * x) ∂μ) = (slopeExponentialMoment μ a).toReal := by
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le) (by fun_prop)

theorem integral_exponential_le_one {μ : Measure ℝ} {a : ℝ}
    (h : slopeExponentialMoment μ a ≤ 1) :
    (∫ x : ℝ, Real.exp (a * x) ∂μ) ≤ 1 := by
  rw [integral_exponential_eq_moment]
  simpa using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) h

theorem slopeExponentialMoment_conv (μ ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    slopeExponentialMoment (μ ∗ ν) a =
      slopeExponentialMoment μ a * slopeExponentialMoment ν a := by
  unfold slopeExponentialMoment
  rw [Measure.lintegral_conv (by fun_prop)]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) := by fun_prop
  simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    lintegral_const_mul _ hm]
  exact lintegral_mul_const _ hm

/-- Squared Cauchy--Schwarz with the actual real integrals. -/
theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  let u := hf.toLp f
  let v := hg.toLp g
  have hu : (u : α → ℝ) =ᵐ[μ] f := hf.coeFn_toLp
  have hv : (v : α → ℝ) =ᵐ[μ] g := hg.coeFn_toLp
  have hinner : ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, hv] with x hux hvx
    simp [hux, hvx, mul_comm]
  have hnu : ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp [hx, pow_two]
  have hnv : ‖v‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp [hx, pow_two]
  have hCS := abs_real_inner_le_norm u v
  have hsquare := (sq_le_sq₀ (abs_nonneg ⟪u, v⟫_ℝ)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr hCS
  rw [sq_abs, mul_pow, hinner, hnu, hnv] at hsquare
  exact hsquare

/-- The mass is bounded by the geometric mean of the reciprocal exponential moments. -/
theorem slope_mass_sq_le_moments (μ : Measure ℝ)
    (hp : slopeExponentialMoment μ (-1 / 2) < ∞)
    (hq : slopeExponentialMoment μ (1 / 2) < ∞) :
    (μ.real univ) ^ 2 ≤
      (∫ x : ℝ, Real.exp ((-1 / 2) * x) ∂μ) * ∫ x : ℝ, Real.exp ((1 / 2) * x) ∂μ := by
  have hf : MemLp (fun x : ℝ => Real.exp (-x / 4)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert slopeExponentialMoment_integrable hp using 1
    funext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hg : MemLp (fun x : ℝ => Real.exp (x / 4)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert slopeExponentialMoment_integrable hq using 1
    funext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hprod (x : ℝ) : Real.exp (-x / 4) * Real.exp (x / 4) = 1 := by
    have he : -x / 4 + x / 4 = 0 := by ring
    rw [← Real.exp_add, he, Real.exp_zero]
  have hfsq (x : ℝ) : Real.exp (-x / 4) ^ 2 = Real.exp ((-1 / 2) * x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hgsq (x : ℝ) : Real.exp (x / 4) ^ 2 = Real.exp ((1 / 2) * x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [hprod, hfsq, hgsq, integral_const, smul_eq_mul, mul_one] using
    integral_mul_sq_le hf hg

/-- The measure-matrix hypothesis with its full measure semantics. -/
def IsAdmissibleSlopeMatrix (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) : Prop :=
  (∀ i, ∑ j, slopeExponentialMoment (ρ i j) (-1 / 2) ≤ 1) ∧
    (∀ j, ∑ i, slopeExponentialMoment (ρ i j) (1 / 2) ≤ 1)

/-- Matrix of characteristic functions of the slope measures at frequency ξ. -/
noncomputable def slopeFourierMatrix (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => charFun (ρ i j) ξ

/-- Matrix of total masses of the four slope measures. -/
noncomputable def slopeMassMatrix (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j => (ρ i j).real univ

theorem admissible_entry_negative_moment {ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)}
    (hρ : IsAdmissibleSlopeMatrix ρ) (i j : Fin 2) :
    slopeExponentialMoment (ρ i j) (-1 / 2) ≤ 1 :=
  (Finset.single_le_sum (fun k _ => (zero_le : 0 ≤ slopeExponentialMoment (ρ i k) (-1 / 2)))
    (Finset.mem_univ j)).trans (hρ.1 i)

theorem admissible_entry_positive_moment {ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)}
    (hρ : IsAdmissibleSlopeMatrix ρ) (i j : Fin 2) :
    slopeExponentialMoment (ρ i j) (1 / 2) ≤ 1 :=
  (Finset.single_le_sum (fun k _ => (zero_le : 0 ≤ slopeExponentialMoment (ρ k j) (1 / 2)))
    (Finset.mem_univ i)).trans (hρ.2 j)

theorem normSq_slopeFourier_le_mass (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    (ξ : ℝ) (i j : Fin 2) :
    Complex.normSq (slopeFourierMatrix ρ ξ i j) ≤ (slopeMassMatrix ρ i j) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) measureReal_nonneg).mpr (norm_charFun_le ξ)

/-- Fourier estimate for the complete class of admissible finite measures. -/
theorem admissible_fourier_contraction
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    (hρ : IsAdmissibleSlopeMatrix ρ) (ξ : ℝ) :
    IsEuclideanContraction (slopeFourierMatrix ρ ξ) := by
  let p : Matrix (Fin 2) (Fin 2) ℝ := fun i j => ∫ x : ℝ, Real.exp ((-1 / 2) * x) ∂ρ i j
  let q : Matrix (Fin 2) (Fin 2) ℝ := fun i j => ∫ x : ℝ, Real.exp ((1 / 2) * x) ∂ρ i j
  have hp0 : ∀ i j, 0 ≤ p i j := fun i j => integral_nonneg fun x => (Real.exp_pos _).le
  have hq0 : ∀ i j, 0 ≤ q i j := fun i j => integral_nonneg fun x => (Real.exp_pos _).le
  have hrow : ∀ i, ∑ j, p i j ≤ 1 := by
    intro i
    have hfinite : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        slopeExponentialMoment (ρ i j) (-1 / 2) ≠ ∞ := fun j _ =>
      ((admissible_entry_negative_moment hρ i j).trans_lt (by norm_num)).ne
    have hreal := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (hρ.1 i)
    simpa only [p, integral_exponential_eq_moment, ENNReal.toReal_sum hfinite,
      ENNReal.toReal_one] using hreal
  have hcol : ∀ j, ∑ i, q i j ≤ 1 := by
    intro j
    have hfinite : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        slopeExponentialMoment (ρ i j) (1 / 2) ≠ ∞ := fun i _ =>
      ((admissible_entry_positive_moment hρ i j).trans_lt (by norm_num)).ne
    have hreal := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (hρ.2 j)
    simpa only [q, integral_exponential_eq_moment, ENNReal.toReal_sum hfinite,
      ENNReal.toReal_one] using hreal
  apply isEuclideanContraction_of_weighted_entries _ p q hp0 hq0 _ hrow hcol
  intro i j
  exact (normSq_slopeFourier_le_mass ρ ξ i j).trans
    (slope_mass_sq_le_moments (ρ i j)
      ((admissible_entry_negative_moment hρ i j).trans_lt (by norm_num))
      ((admissible_entry_positive_moment hρ i j).trans_lt (by norm_num)))

/-- The operator-norm bound for the matrix of measures. -/
theorem admissible_fourier_operatorNorm_le_one
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    (hρ : IsAdmissibleSlopeMatrix ρ) (ξ : ℝ) :
    ‖(slopeFourierMatrix ρ ξ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
  (isEuclideanContraction_iff_operatorNorm_le_one _).mp
    (admissible_fourier_contraction ρ hρ ξ)

theorem slopeFourierMatrix_zero (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) :
    slopeFourierMatrix ρ 0 = (slopeMassMatrix ρ).map Complex.ofReal := by
  ext i j
  simp only [slopeFourierMatrix, slopeMassMatrix, Matrix.map_apply, charFun_zero]

theorem admissible_mass_contraction
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    (hρ : IsAdmissibleSlopeMatrix ρ) :
    IsEuclideanContraction ((slopeMassMatrix ρ).map Complex.ofReal) := by
  rw [← slopeFourierMatrix_zero]
  exact admissible_fourier_contraction ρ hρ 0

theorem admissible_fourier_domination
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) (ξ : ℝ) (i j : Fin 2) :
    Complex.normSq (slopeFourierMatrix ρ ξ i j) ≤
      Complex.normSq (((slopeMassMatrix ρ).map Complex.ofReal) i j) := by
  simpa only [Matrix.map_apply, Complex.normSq_ofReal, pow_two] using
    normSq_slopeFourier_le_mass ρ ξ i j

/-- The signed determinant measure uses actual additive convolution. -/
noncomputable def slopeDeterminantMeasure
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] : SignedMeasure ℝ :=
  (ρ 0 0 ∗ ρ 1 1).toSignedMeasure - (ρ 0 1 ∗ ρ 1 0).toSignedMeasure

/-- Total variation is bounded by the two positive convolution measures. -/
theorem slopeDeterminantMeasure_totalVariation_le
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] :
    (slopeDeterminantMeasure ρ).totalVariation ≤ (ρ 0 0 ∗ ρ 1 1) + (ρ 0 1 ∗ ρ 1 0) := by
  rw [SignedMeasure.totalVariation_eq_variation]
  simpa only [slopeDeterminantMeasure, Measure.variation_toSignedMeasure] using
    (VectorMeasure.variation_sub_le (μ := (ρ 0 0 ∗ ρ 1 1).toSignedMeasure)
      (ν := (ρ 0 1 ∗ ρ 1 0).toSignedMeasure))

/-- Exponential-moment bound for the determinant measure. -/
theorem slopeDeterminantMeasure_exponential_moment
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] (hρ : IsAdmissibleSlopeMatrix ρ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (|x| / 2))
      ∂(slopeDeterminantMeasure ρ).totalVariation) ≤ 4 := by
  have hconv (i j k l : Fin 2) :
      slopeExponentialMoment (ρ i j ∗ ρ k l) (-1 / 2) ≤ 1 ∧
        slopeExponentialMoment (ρ i j ∗ ρ k l) (1 / 2) ≤ 1 := by
    constructor
    · rw [slopeExponentialMoment_conv]
      exact (mul_le_mul' (admissible_entry_negative_moment hρ i j)
        (admissible_entry_negative_moment hρ k l)).trans_eq (one_mul 1)
    · rw [slopeExponentialMoment_conv]
      exact (mul_le_mul' (admissible_entry_positive_moment hρ i j)
        (admissible_entry_positive_moment hρ k l)).trans_eq (one_mul 1)
  have habs (x : ℝ) : Real.exp (|x| / 2) ≤ Real.exp ((-1 / 2) * x) + Real.exp ((1 / 2) * x) := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have heq : (1 / 2 : ℝ) * x = x / 2 := by ring
      rw [heq]
      linarith [Real.exp_pos ((-1 / 2) * x)]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      have heq : (-1 / 2 : ℝ) * x = -x / 2 := by ring
      rw [heq]
      linarith [Real.exp_pos ((1 / 2) * x)]
  calc
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (|x| / 2))
        ∂((ρ 0 0 ∗ ρ 1 1) + (ρ 0 1 ∗ ρ 1 0)) :=
      lintegral_mono' (slopeDeterminantMeasure_totalVariation_le ρ) (fun _ => le_rfl)
    _ ≤ ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.exp ((-1 / 2) * x)) +
          ENNReal.ofReal (Real.exp ((1 / 2) * x))
        ∂((ρ 0 0 ∗ ρ 1 1) + (ρ 0 1 ∗ ρ 1 0)) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact ENNReal.ofReal_mono (habs x)
    _ = (slopeExponentialMoment (ρ 0 0 ∗ ρ 1 1) (-1 / 2) +
          slopeExponentialMoment (ρ 0 0 ∗ ρ 1 1) (1 / 2)) +
        (slopeExponentialMoment (ρ 0 1 ∗ ρ 1 0) (-1 / 2) +
          slopeExponentialMoment (ρ 0 1 ∗ ρ 1 0) (1 / 2)) := by
      rw [lintegral_add_measure]
      have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((-1 / 2) * x))) :=
        by fun_prop
      simp only [lintegral_add_left hm, slopeExponentialMoment]
    _ ≤ (1 + 1) + (1 + 1) := add_le_add
      (add_le_add (hconv 0 0 1 1).1 (hconv 0 0 1 1).2)
      (add_le_add (hconv 0 1 1 0).1 (hconv 0 1 1 0).2)
    _ = 4 := by norm_num

end VolumePolynomials

end SlopeMeasureMoments

@[expose] public section KernelFourier

/-!
# The Fourier representation of the actual signed corner energy

This file connects the iterated signed-measure energy to the Cauchy spectral
integral. Fubini is applied to bounded characters on products of finite measures.
The determinant transform is then the actual signed convolution difference.
-/

open MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate MeasureTheory

namespace VolumePolynomials

theorem integrable_character (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((ξ : ℂ) * x * Complex.I)) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp]

theorem character_product (ξ x y : ℝ) :
    conj (Complex.exp ((ξ : ℂ) * x * Complex.I)) *
      Complex.exp ((ξ : ℂ) * y * Complex.I) =
        Complex.exp (((y - x : ℝ) : ℂ) * ξ * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

/-- The exact complex bilinear Fourier/kernel identity for two finite positive measures. -/
theorem corner_spectral_pairing (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ ξ : ℝ, conj (charFun μ ξ) * charFun ν ξ ∂cornerSpectralMeasure) =
      Complex.ofReal (∫ x : ℝ, ∫ y : ℝ, cornerKernel x y ∂ν ∂μ) := by
  have hproduct (ξ : ℝ) : conj (charFun μ ξ) * charFun ν ξ =
      ∫ p : ℝ × ℝ, Complex.exp (((p.2 - p.1 : ℝ) : ℂ) * ξ * Complex.I) ∂μ.prod ν := by
    rw [charFun_apply_real, charFun_apply_real, ← integral_conj, ← integral_prod_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => character_product ξ p.1 p.2
  have hint : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      Complex.exp (((p.2.2 - p.2.1 : ℝ) : ℂ) * p.1 * Complex.I))
        (cornerSpectralMeasure.prod (μ.prod ν)) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun p => by simp [Complex.norm_exp]
  simp_rw [hproduct]
  rw [integral_integral_swap hint]
  have hinner (p : ℝ × ℝ) :
      (∫ ξ : ℝ, Complex.exp (((p.2 - p.1 : ℝ) : ℂ) * ξ * Complex.I)
        ∂cornerSpectralMeasure) = (cornerKernel p.1 p.2 : ℂ) := by
    simpa only [charFun_apply_real, cornerKernel, abs_sub_comm] using
      charFun_cornerSpectralMeasure (p.2 - p.1)
  simp_rw [hinner]
  have hK : Integrable (fun p : ℝ × ℝ => cornerKernel p.1 p.2) (μ.prod ν) := by
    apply (integrable_const (1 : ℝ)).mono' (by unfold cornerKernel; fun_prop)
    exact Filter.Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_of_pos (cornerKernel_pos _ _)] using
        cornerKernel_le_one p.1 p.2
  simpa only [integral_complex_ofReal] using
    congrArg Complex.ofReal (integral_prod (fun p : ℝ × ℝ => cornerKernel p.1 p.2) hK)

theorem integrable_spectral_pairing (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun ξ : ℝ => conj (charFun μ ξ) * charFun ν ξ) cornerSpectralMeasure := by
  apply (integrable_const (μ.real univ * ν.real univ)).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro ξ
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _)
    measureReal_nonneg

theorem integrable_real_spectral_pairing (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun ξ : ℝ => (conj (charFun μ ξ) * charFun ν ξ).re)
      cornerSpectralMeasure := by
  exact Complex.reCLM.integrable_comp (integrable_spectral_pairing μ ν)

theorem real_corner_spectral_pairing (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ ξ : ℝ, (conj (charFun μ ξ) * charFun ν ξ).re ∂cornerSpectralMeasure) =
      ∫ x : ℝ, ∫ y : ℝ, cornerKernel x y ∂ν ∂μ := by
  have h := Complex.reCLM.integral_comp_comm (integrable_spectral_pairing μ ν)
  change (∫ ξ : ℝ, (conj (charFun μ ξ) * charFun ν ξ).re ∂cornerSpectralMeasure) =
    (∫ ξ : ℝ, conj (charFun μ ξ) * charFun ν ξ ∂cornerSpectralMeasure).re at h
  rw [h, corner_spectral_pairing]
  rfl

theorem integrable_spectral_normSq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun ξ : ℝ => Complex.normSq (charFun μ ξ)) cornerSpectralMeasure := by
  have h := integrable_real_spectral_pairing μ μ
  simpa only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using h

theorem corner_spectral_energy (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ ξ : ℝ, Complex.normSq (charFun μ ξ) ∂cornerSpectralMeasure) =
      ‖cornerMean μ‖ ^ 2 := by
  rw [norm_cornerMean_sq]
  simpa only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using
    real_corner_spectral_pairing μ μ

theorem inner_cornerMean_mean (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ⟪cornerMean μ, cornerMean ν⟫_ℝ = ∫ x : ℝ, ∫ y : ℝ, cornerKernel x y ∂ν ∂μ := by
  rw [real_inner_comm]
  change ⟪cornerMean ν, ∫ x : ℝ, cornerFeature x ∂μ⟫_ℝ = _
  rw [← integral_inner (integrable_cornerFeature μ)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [real_inner_comm, inner_cornerFeature_mean]

theorem complex_normSq_sub_eq (z w : ℂ) :
    Complex.normSq (z - w) = Complex.normSq z - 2 * (conj z * w).re + Complex.normSq w := by
  rw [Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The energy of a difference uses the actual two positive measures, with no
assumption that they are mutually singular. -/
theorem corner_spectral_difference_energy (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ ξ : ℝ, Complex.normSq (charFun μ ξ - charFun ν ξ) ∂cornerSpectralMeasure) =
      ‖cornerMean μ - cornerMean ν‖ ^ 2 := by
  simp_rw [complex_normSq_sub_eq]
  erw [integral_add ((integrable_spectral_normSq μ).sub
      ((integrable_real_spectral_pairing μ ν).const_mul 2)) (integrable_spectral_normSq ν),
    integral_sub (integrable_spectral_normSq μ)
      ((integrable_real_spectral_pairing μ ν).const_mul 2), integral_const_mul,
    corner_spectral_energy, corner_spectral_energy, real_corner_spectral_pairing,
    norm_sub_sq_real, inner_cornerMean_mean]

/-- Characteristic transform of an actual finite real signed measure. -/
noncomputable def signedSlopeFourier (ν : SignedMeasure ℝ) (ξ : ℝ) : ℂ :=
  ∫ᵛ x : ℝ, Complex.exp ((ξ : ℂ) * x * Complex.I) ∂<•ν

theorem signedSlopeFourier_sub (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : ℝ) :
    signedSlopeFourier (μ.toSignedMeasure - ν.toSignedMeasure) ξ =
      charFun μ ξ - charFun ν ξ := by
  have hp : μ.toSignedMeasure.Integrable
      (fun x : ℝ => Complex.exp ((ξ : ℂ) * x * Complex.I)) := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      integrable_character μ ξ
  have hn : ν.toSignedMeasure.Integrable
      (fun x : ℝ => Complex.exp ((ξ : ℂ) * x * Complex.I)) := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      integrable_character ν ξ
  rw [signedSlopeFourier, VectorMeasure.integral_sub_vectorMeasure hp hn,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    charFun_apply_real, charFun_apply_real]

theorem signedSlopeFourier_jordan (ν : SignedMeasure ℝ) (ξ : ℝ) :
    signedSlopeFourier ν ξ = charFun ν.toJordanDecomposition.posPart ξ -
      charFun ν.toJordanDecomposition.negPart ξ := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, signedSlopeFourier_sub]

/-- Fourier representation for every finite real signed measure. -/
theorem cornerSignedEnergy_eq_spectral (ν : SignedMeasure ℝ) :
    cornerSignedEnergy ν =
      ∫ ξ : ℝ, Complex.normSq (signedSlopeFourier ν ξ) ∂cornerSpectralMeasure := by
  simp_rw [signedSlopeFourier_jordan]
  rw [corner_spectral_difference_energy, cornerSignedEnergy_eq_norm_sq, cornerSignedMean]

/-- Convolution makes the determinant transform an identity, not an assumption. -/
theorem signedSlopeFourier_determinant
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] (ξ : ℝ) :
    signedSlopeFourier (slopeDeterminantMeasure ρ) ξ = (slopeFourierMatrix ρ ξ).det := by
  rw [slopeDeterminantMeasure, signedSlopeFourier_sub, charFun_conv, charFun_conv,
    Matrix.det_fin_two]
  rfl

theorem determinant_measure_energy
    (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] :
    cornerSignedEnergy (slopeDeterminantMeasure ρ) =
      ∫ ξ : ℝ, matrixDeterminantEnergy (slopeFourierMatrix ρ ξ) ∂cornerSpectralMeasure := by
  rw [cornerSignedEnergy_eq_spectral]
  simp only [signedSlopeFourier_determinant, matrixDeterminantEnergy]

end VolumePolynomials

end KernelFourier

end Papers.HeineShephard
