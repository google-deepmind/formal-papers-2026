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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel
public import TauCeti.Probability.Distributions.Cauchy.Basic

namespace Papers.HeineShephard

@[expose] public section KernelTestMeasure

/-! # The test potential and its energy -/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

theorem integral_exp_half_sub (a b x : ℝ) :
    (∫ t in a..b, Real.exp ((t - x) / 2)) =
      2 * (Real.exp ((b - x) / 2) - Real.exp ((a - x) / 2)) := by
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub Real.exp (by norm_num : (2 : ℝ) ≠ 0),
    integral_exp]
  rfl

theorem integral_exp_sub_half (a b x : ℝ) :
    (∫ t in a..b, Real.exp ((x - t) / 2)) =
      2 * (Real.exp ((x - a) / 2) - Real.exp ((x - b) / 2)) := by
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_sub_div Real.exp (by norm_num : (2 : ℝ) ≠ 0),
    integral_exp]
  rfl

theorem integral_cornerKernel_left {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    (∫ t in a..b, cornerKernel x t) =
      2 * (Real.exp ((b - x) / 2) - Real.exp ((a - x) / 2)) := by
  rw [← integral_exp_half_sub a b x]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact cornerKernel_of_ge (ht.2.trans hbx)

theorem integral_cornerKernel_right {a b x : ℝ} (hab : a ≤ b) (hxa : x ≤ a) :
    (∫ t in a..b, cornerKernel x t) =
      2 * (Real.exp ((x - a) / 2) - Real.exp ((x - b) / 2)) := by
  rw [← integral_exp_sub_half a b x]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact cornerKernel_of_le (hxa.trans ht.1)

/-- Potential of the interval test measure with additional masses at both endpoints. -/
noncomputable def cornerTestPotential (R x : ℝ) : ℝ :=
  (1 / 4) * (∫ t in -R..R, cornerKernel x t) +
    (1 / 2) * (cornerKernel x (-R) + cornerKernel x R)

theorem cornerTestPotential_inside {R x : ℝ} (hRx : -R ≤ x) (hxR : x ≤ R) :
    cornerTestPotential R x = 1 := by
  have hleft : IntervalIntegrable (cornerKernel x) volume (-R) x :=
    (continuous_cornerKernel x).intervalIntegrable (-R) x
  have hright : IntervalIntegrable (cornerKernel x) volume x R :=
    (continuous_cornerKernel x).intervalIntegrable x R
  unfold cornerTestPotential
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
    integral_cornerKernel_left hRx le_rfl,
    integral_cornerKernel_right hxR le_rfl,
    cornerKernel_of_ge hRx, cornerKernel_of_le hxR]
  simp only [sub_self, zero_div, Real.exp_zero]
  ring

theorem cornerTestPotential_right {R x : ℝ} (hR : 0 ≤ R) (hx : R ≤ x) :
    cornerTestPotential R x = Real.exp (-(|x| - R) / 2) := by
  have hnegR : -R ≤ R := by linarith
  unfold cornerTestPotential
  rw [integral_cornerKernel_left hnegR hx,
    cornerKernel_of_ge (hnegR.trans hx), cornerKernel_of_ge hx,
    abs_of_nonneg (hR.trans hx)]
  have heq : -(x - R) / 2 = (R - x) / 2 := by ring
  rw [heq]
  ring

theorem cornerTestPotential_left {R x : ℝ} (hR : 0 ≤ R) (hx : x ≤ -R) :
    cornerTestPotential R x = Real.exp (-(|x| - R) / 2) := by
  have hnegR : -R ≤ R := by linarith
  unfold cornerTestPotential
  rw [integral_cornerKernel_right hnegR hx,
    cornerKernel_of_le hx, cornerKernel_of_le (hx.trans hnegR),
    abs_of_nonpos (hx.trans (by linarith : -R ≤ 0))]
  have heq : -(-x - R) / 2 = (x - -R) / 2 := by ring
  rw [heq]
  ring

theorem cornerTestPotential_eq {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    cornerTestPotential R x =
      if |x| ≤ R then 1 else Real.exp (-(|x| - R) / 2) := by
  by_cases hx : |x| ≤ R
  · rw [ite_eq_left hx]
    exact cornerTestPotential_inside (abs_le.mp hx).1 (abs_le.mp hx).2
  · rw [ite_eq_right hx]
    by_cases hxr : R ≤ x
    · exact cornerTestPotential_right hR hxr
    · apply cornerTestPotential_left hR
      by_contra hn
      exact hx (abs_lt.mpr ⟨lt_of_not_ge hn, lt_of_not_ge hxr⟩).le

theorem cornerTestPotential_eq_exp_max {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    cornerTestPotential R x = Real.exp (-max (|x| - R) 0 / 2) := by
  rw [cornerTestPotential_eq hR]
  split_ifs with hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]
    simp
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hx))]

theorem continuous_cornerTestPotential {R : ℝ} (hR : 0 ≤ R) :
    Continuous (cornerTestPotential R) := by
  have heq := funext (cornerTestPotential_eq_exp_max hR)
  rw [heq]
  fun_prop

theorem cornerTestPotential_pos {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    0 < cornerTestPotential R x := by
  rw [cornerTestPotential_eq_exp_max hR]
  exact Real.exp_pos _

theorem cornerTestPotential_le_one {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    cornerTestPotential R x ≤ 1 := by
  rw [cornerTestPotential_eq_exp_max hR]
  apply Real.exp_le_one_iff.mpr
  linarith [le_max_right (|x| - R) 0]

theorem integrable_cornerTestPotential {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (cornerTestPotential R) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_cornerTestPotential hR).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  simpa only [Real.norm_eq_abs, abs_of_pos (cornerTestPotential_pos hR x)] using
    cornerTestPotential_le_one hR x

/-- The test measure for the energy calculation. -/
noncomputable def cornerTestMeasure (R : ℝ) : Measure ℝ :=
  (1 / 4 : ℝ≥0) • volume.restrict (Icc (-R) R) +
    (1 / 2 : ℝ≥0) • Measure.dirac (-R) +
    (1 / 2 : ℝ≥0) • Measure.dirac R

instance cornerTestMeasure_finite (R : ℝ) : IsFiniteMeasure (cornerTestMeasure R) := by
  unfold cornerTestMeasure
  infer_instance

theorem integral_cornerTestMeasure {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    (∫ y, cornerKernel x y ∂cornerTestMeasure R) = cornerTestPotential R x := by
  unfold cornerTestMeasure
  rw [integral_add_measure, integral_add_measure]
  · rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    norm_num [cornerTestPotential, NNReal.smul_def, smul_eq_mul]
    ring
  all_goals exact integrable_cornerKernel _ x

theorem integral_cornerTestPotential {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, cornerTestPotential R x ∂cornerTestMeasure R) = 1 + R / 2 := by
  have hinterval : (∫ x in Icc (-R) R, cornerTestPotential R x) = 2 * R := by
    calc
      _ = ∫ _x in Icc (-R) R, (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact cornerTestPotential_inside hx.1 hx.2
      _ = 2 * R := by
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
  unfold cornerTestMeasure
  rw [integral_add_measure, integral_add_measure]
  · rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, hinterval,
      cornerTestPotential_inside le_rfl (by linarith : -R ≤ R),
      cornerTestPotential_inside (by linarith : -R ≤ R) le_rfl]
    norm_num [NNReal.smul_def, smul_eq_mul]
    ring
  all_goals exact integrable_cornerTestPotential hR _

/-- The exact energy of the actual positive test measure. -/
theorem norm_cornerMean_test_sq {R : ℝ} (hR : 0 ≤ R) :
    ‖cornerMean (cornerTestMeasure R)‖ ^ 2 = 1 + R / 2 := by
  rw [norm_cornerMean_sq]
  simp_rw [integral_cornerTestMeasure hR]
  exact integral_cornerTestPotential hR

end VolumePolynomials

end KernelTestMeasure

@[expose] public section SignedKernelEnergy

/-!
# Kernel energy for every finite real signed measure

Integration is the difference of the integrals against the two actual Jordan
parts. The energy is the corresponding double integral of the exponential
kernel, and is proved equal to a squared Hilbert norm. No positive-definiteness
or energy Cauchy–Schwarz assertion is assumed.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

/-- Integral against a signed measure by subtracting the two Jordan-part integrals. -/
noncomputable def signedRealIntegral (ν : SignedMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x, f x ∂ν.toJordanDecomposition.posPart) -
    ∫ x, f x ∂ν.toJordanDecomposition.negPart

/-- Agreement with Mathlib's signed-measure integral on its full integrable domain. -/
theorem signedRealIntegral_eq_vectorIntegral (ν : SignedMeasure ℝ) (f : ℝ → ℝ)
    (hp : Integrable f ν.toJordanDecomposition.posPart)
    (hn : Integrable f ν.toJordanDecomposition.negPart) :
    signedRealIntegral ν f = ∫ᵛ x, f x ∂<•ν := by
  have hp' : ν.toJordanDecomposition.posPart.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hp
  have hn' : ν.toJordanDecomposition.negPart.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hn
  conv_rhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure hp' hn',
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  rfl

/-- Difference of the corner means of the positive and negative Jordan parts. -/
noncomputable def cornerSignedMean (ν : SignedMeasure ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  cornerMean ν.toJordanDecomposition.posPart - cornerMean ν.toJordanDecomposition.negPart

/-- The genuine double kernel integral against the signed measure. -/
noncomputable def cornerSignedEnergy (ν : SignedMeasure ℝ) : ℝ :=
  signedRealIntegral ν (fun x => signedRealIntegral ν (cornerKernel x))

theorem signedRealIntegral_const_one (ν : SignedMeasure ℝ) :
    signedRealIntegral ν (fun _ => 1) = ν univ := by
  rw [ν.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  simp only [signedRealIntegral, integral_const, smul_eq_mul, mul_one]

theorem inner_cornerFeature_signedMean (ν : SignedMeasure ℝ) (x : ℝ) :
    ⟪cornerFeature x, cornerSignedMean ν⟫_ℝ = signedRealIntegral ν (cornerKernel x) := by
  simp only [cornerSignedMean, inner_sub_right, inner_cornerFeature_mean, signedRealIntegral]

theorem signedRealIntegral_inner_cornerFeature (ν : SignedMeasure ℝ)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    signedRealIntegral ν (fun x => ⟪cornerFeature x, u⟫_ℝ) =
      ⟪cornerSignedMean ν, u⟫_ℝ := by
  have hf : (fun x => ⟪cornerFeature x, u⟫_ℝ) =
      (fun x => ⟪u, cornerFeature x⟫_ℝ) :=
    funext (fun x => (real_inner_comm (cornerFeature x) u).symm)
  rw [hf, signedRealIntegral, integral_inner (integrable_cornerFeature _),
    integral_inner (integrable_cornerFeature _)]
  change ⟪u, cornerMean ν.toJordanDecomposition.posPart⟫_ℝ -
      ⟪u, cornerMean ν.toJordanDecomposition.negPart⟫_ℝ =
    ⟪cornerMean ν.toJordanDecomposition.posPart - cornerMean ν.toJordanDecomposition.negPart, u⟫_ℝ
  rw [inner_sub_left, real_inner_comm u (cornerMean ν.toJordanDecomposition.posPart),
    real_inner_comm u (cornerMean ν.toJordanDecomposition.negPart)]

theorem cornerSignedEnergy_eq_norm_sq (ν : SignedMeasure ℝ) :
    cornerSignedEnergy ν = ‖cornerSignedMean ν‖ ^ 2 := by
  unfold cornerSignedEnergy
  simp_rw [← inner_cornerFeature_signedMean]
  rw [signedRealIntegral_inner_cornerFeature, real_inner_self_eq_norm_sq]

/-- The energy agrees with the iterated signed-measure integral. -/
theorem cornerSignedEnergy_eq_double_vectorIntegral (ν : SignedMeasure ℝ) :
    cornerSignedEnergy ν = ∫ᵛ x, (∫ᵛ y, cornerKernel x y ∂<•ν) ∂<•ν := by
  have hint (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun x => signedRealIntegral ν (cornerKernel x)) μ := by
    simp_rw [← inner_cornerFeature_signedMean]
    exact (integrable_cornerFeature μ).inner_const (cornerSignedMean ν)
  rw [cornerSignedEnergy,
    signedRealIntegral_eq_vectorIntegral ν _ (hint _) (hint _)]
  apply VectorMeasure.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact signedRealIntegral_eq_vectorIntegral ν (cornerKernel x)
    (integrable_cornerKernel _ x) (integrable_cornerKernel _ x)

theorem cornerSignedEnergy_nonneg (ν : SignedMeasure ℝ) : 0 ≤ cornerSignedEnergy ν := by
  rw [cornerSignedEnergy_eq_norm_sq]
  exact sq_nonneg _

theorem inner_cornerSignedMean_test {R : ℝ} (hR : 0 ≤ R) (ν : SignedMeasure ℝ) :
    ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ =
      signedRealIntegral ν (cornerTestPotential R) := by
  rw [← signedRealIntegral_inner_cornerFeature]
  simp_rw [inner_cornerFeature_mean, integral_cornerTestMeasure hR]

theorem cornerTestPotential_error_nonneg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    0 ≤ 1 - cornerTestPotential R x := sub_nonneg.mpr (cornerTestPotential_le_one hR x)

theorem cornerTestPotential_error_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    1 - cornerTestPotential R x ≤ Real.exp (-R / 2) * Real.exp (|x| / 2) := by
  rw [← Real.exp_add]
  have hexponent : -R / 2 + |x| / 2 = (|x| - R) / 2 := by ring
  rw [hexponent, cornerTestPotential_eq hR]
  split_ifs with hx
  · simpa using (Real.exp_pos ((|x| - R) / 2)).le
  · have hnonneg : 0 ≤ (|x| - R) / 2 := by linarith [le_of_not_ge hx]
    have hle : 1 ≤ Real.exp ((|x| - R) / 2) := Real.one_le_exp_iff.mpr hnonneg
    linarith [Real.exp_pos (-(|x| - R) / 2)]

theorem integrable_cornerTestPotential_error {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => 1 - cornerTestPotential R x) μ :=
  (integrable_const 1).sub (integrable_cornerTestPotential hR μ)

theorem signedRealIntegral_test_error {R : ℝ} (hR : 0 ≤ R) (ν : SignedMeasure ℝ) :
    ν univ - ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ =
      signedRealIntegral ν (fun x => 1 - cornerTestPotential R x) := by
  rw [inner_cornerSignedMean_test hR, ← signedRealIntegral_const_one ν]
  simp only [signedRealIntegral,
    integral_sub (integrable_const 1) (integrable_cornerTestPotential hR _)]
  ring

/-- The signed testing error is controlled by the actual exponential moment of
the total variation. Integrability is stated explicitly to avoid Bochner's
zero value on nonintegrable functions. -/
theorem signed_test_error_bound {R : ℝ} (hR : 0 ≤ R) (ν : SignedMeasure ℝ)
    (hInt : Integrable (fun x : ℝ => Real.exp (|x| / 2)) ν.totalVariation)
    (hMoment : (∫ x : ℝ, Real.exp (|x| / 2) ∂ν.totalVariation) ≤ 4) :
    |ν univ - ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ| ≤
      4 * Real.exp (-R / 2) := by
  rw [signedRealIntegral_test_error hR]
  have hp : 0 ≤ ∫ x, (1 - cornerTestPotential R x) ∂ν.toJordanDecomposition.posPart :=
    integral_nonneg (cornerTestPotential_error_nonneg hR)
  have hn : 0 ≤ ∫ x, (1 - cornerTestPotential R x) ∂ν.toJordanDecomposition.negPart :=
    integral_nonneg (cornerTestPotential_error_nonneg hR)
  calc
    |signedRealIntegral ν (fun x => 1 - cornerTestPotential R x)|
        ≤ (∫ x, (1 - cornerTestPotential R x) ∂ν.toJordanDecomposition.posPart) +
          ∫ x, (1 - cornerTestPotential R x) ∂ν.toJordanDecomposition.negPart := by
      unfold signedRealIntegral
      apply abs_le.mpr
      constructor <;> linarith
    _ = ∫ x, (1 - cornerTestPotential R x) ∂ν.totalVariation := by
      rw [SignedMeasure.totalVariation,
        integral_add_measure (integrable_cornerTestPotential_error hR _)
          (integrable_cornerTestPotential_error hR _)]
    _ ≤ Real.exp (-R / 2) * ∫ x : ℝ, Real.exp (|x| / 2) ∂ν.totalVariation := by
      rw [← integral_const_mul]
      apply integral_mono (integrable_cornerTestPotential_error hR _)
        (hInt.const_mul _)
      exact cornerTestPotential_error_le hR
    _ ≤ 4 * Real.exp (-R / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hMoment (Real.exp_pos (-R / 2)).le]

/-- The complete testing estimate in the first line of the proof of Lemma5.1. -/
theorem signed_mass_test_bound {R : ℝ} (hR : 0 ≤ R) (ν : SignedMeasure ℝ)
    (hInt : Integrable (fun x : ℝ => Real.exp (|x| / 2)) ν.totalVariation)
    (hMoment : (∫ x : ℝ, Real.exp (|x| / 2) ∂ν.totalVariation) ≤ 4) :
    |ν univ| ≤ ‖cornerSignedMean ν‖ * ‖cornerMean (cornerTestMeasure R)‖ +
      4 * Real.exp (-R / 2) := by
  have herror := signed_test_error_bound hR ν hInt hMoment
  have hCS := abs_real_inner_le_norm (cornerSignedMean ν) (cornerMean (cornerTestMeasure R))
  have htriangle := abs_add_le
    ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ
    (ν univ - ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ)
  have hsum : ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ +
      (ν univ - ⟪cornerSignedMean ν, cornerMean (cornerTestMeasure R)⟫_ℝ) = ν univ := by
    ring
  rw [hsum] at htriangle
  linarith

end VolumePolynomials

end SignedKernelEnergy

@[expose] public section CauchySpectralMeasure

/-!
# The actual probability measure in the corner Fourier representation

The spectral measure is Mathlib's Cauchy probability measure with location zero
and scale one half. Tau Ceti's characteristic function formula gives the kernel
with the same normalization.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal NNReal

namespace VolumePolynomials

/-- The Cauchy probability measure used in the spectral representation. -/
noncomputable def cornerSpectralMeasure : Measure ℝ := cauchyMeasure 0 (1 / 2)

instance : IsProbabilityMeasure cornerSpectralMeasure := by
  unfold cornerSpectralMeasure
  infer_instance

theorem cornerSpectralMeasure_density :
    cornerSpectralMeasure = volume.withDensity
      (fun ξ : ℝ => ENNReal.ofReal (1 / (2 * Real.pi * (ξ ^ 2 + 1 / 4)))) := by
  rw [cornerSpectralMeasure, cauchyMeasure_of_scale_ne_zero 0 (by norm_num)]
  congr 1
  funext ξ
  unfold cauchyPDF cauchyPDFReal
  congr 1
  norm_num
  field_simp [Real.pi_ne_zero, ne_of_gt (by positivity : 0 < ξ ^ 2 + (1 / 4 : ℝ))]

theorem charFun_cornerSpectralMeasure (t : ℝ) :
    charFun cornerSpectralMeasure t = (Real.exp (-|t| / 2) : ℂ) := by
  rw [cornerSpectralMeasure, TauCeti.Probability.charFun_cauchyMeasure, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end VolumePolynomials

end CauchySpectralMeasure

end Papers.HeineShephard
