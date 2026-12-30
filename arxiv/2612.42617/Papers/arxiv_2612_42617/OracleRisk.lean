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

public import Papers.arxiv_2612_42617.NoiselessMeasurement
import Mathlib.Probability.ConditionalExpectation

/-! # Conditional mean predictors and oracle prediction risk -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

theorem cleanOracleVariance (p : ℕ) : CleanOracleVarianceStatement p := by
  intro μ σ hμ _ he
  let _ := hμ
  have hm : latentTestSigma p ≤ (inferInstance : MeasurableSpace (LatentTest p)) :=
    measurable_fst.comap_le
  have h := integral_condExp (μ := μ) (f := fun s : LatentTest p => s.2 ^ 2) hm
  unfold cleanOracleLoss
  rw [← ofReal_integral_eq_lintegral_ofReal he.1.integrable_sq (ae_of_all μ fun s =>
    sq_nonneg s.2), ← h]
  constructor
  · intro hh
    rw [integral_congr_ae hh]
    simp
  · intro hh
    apply ENNReal.ofReal_le_ofReal
    simpa using integral_mono_ae integrable_condExp (integrable_const σ) hh

theorem conditionalPredictors (p : ℕ) : ConditionalPredictorsStatement p := by
  intro μ D c θ hμ hD hc hdesign he
  let _ := hμ
  let z : LatentTest p → Feature p := fun s => s.1.1
  let x : LatentTest p → Feature p := testCovariate
  let β := predictiveCoefficient D c θ
  let a := fun s => predict (z s) θ
  let b := fun s => predict (x s) β
  let v := a - b
  let e : LatentTest p → ℝ := Prod.snd
  let mx := MeasurableSpace.comap x inferInstance
  let mz := MeasurableSpace.comap z inferInstance
  let _ : MeasurableSpace (LatentTest p) := Prod.instMeasurableSpace
  have hm : latentTestSigma p ≤ (inferInstance : MeasurableSpace (LatentTest p)) :=
    measurable_fst.comap_le
  have hpair : Measurable[latentTestSigma p] (Prod.fst : LatentTest p → Feature p × Feature p) :=
    comap_measurable Prod.fst
  have hzl : Measurable[latentTestSigma p] z := measurable_fst.comp hpair
  have hxl : Measurable[latentTestSigma p] x := hzl.add (measurable_snd.comp hpair)
  have haz : StronglyMeasurable[mz] a := ((measurable_predict_fixed θ).comp
    (comap_measurable z)).stronglyMeasurable
  have hbx : StronglyMeasurable[mx] b := ((measurable_predict_fixed β).comp
    (comap_measurable x)).stronglyMeasurable
  have hz : HasLaw z (multivariateGaussian 0 D) μ := measurePreserving_fst.hasLaw.fun_comp hdesign
  have ha₂ := (gaussianReal_zero_moments (gaussianPredictionScore hz hD θ)
    (quadraticLoss_nonneg hD θ)).1
  obtain ⟨hΔ, hvLaw, hi⟩ := gaussianProjectedRemainder hD hc hdesign θ
  obtain ⟨hv₂, hmean, _⟩ := gaussianReal_zero_moments hvLaw hΔ
  have hva : MemLp v 2 μ := hv₂
  have haa : MemLp a 2 μ := ha₂
  have hba : MemLp b 2 μ := by
    simpa [v] using haa.sub hva
  have hea := he.1.integrable (by norm_num)
  have hmx := hxl.comap_le.trans hm
  have hmz := hzl.comap_le.trans hm
  have hei (m : MeasurableSpace (LatentTest p)) (hl : m ≤ latentTestSigma p) :
      μ[e | m] =ᵐ[μ] 0 := condExp_zero_of_tower hl hm he.2
  have hresp (m : MeasurableSpace (LatentTest p)) (hl : m ≤ latentTestSigma p) :
      μ[testResponse θ | m] =ᵐ[μ] μ[a | m] := by
    change μ[a + e | m] =ᵐ[μ] _
    exact (condExp_add (haa.integrable (by norm_num)) hea m).trans
      (by simpa using (Filter.EventuallyEq.rfl (f := μ[a | m])).add (hei m hl))
  refine ⟨(hresp mx hxl.comap_le).trans ?_, (hresp mz hzl.comap_le).trans ?_⟩
  · have hvm : Measurable v := (((measurable_predict_fixed θ).comp (hzl.mono hm le_rfl)).sub
      ((measurable_predict_fixed β).comp (hxl.mono hm le_rfl)))
    have hvce : μ[v | mx] =ᵐ[μ] 0 := by
      have hv' := condExp_indep_eq hvm.comap_le hmx (comap_measurable v).stronglyMeasurable hi
      simpa only [Pi.zero_def, show ∫ s, v s ∂μ = 0 from hmean] using hv'
    calc
      μ[a | mx] =ᵐ[μ] μ[b + v | mx] := by rw [show b + v = a by dsimp [v]; abel]
      _ =ᵐ[μ] μ[b | mx] + μ[v | mx] :=
        condExp_add (hba.integrable (by norm_num)) (hva.integrable (by norm_num)) mx
      _ =ᵐ[μ] b := by
        rw [condExp_of_stronglyMeasurable hmx hbx (hba.integrable (by norm_num))]
        simpa using (Filter.EventuallyEq.rfl (f := b)).add hvce
  · exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmz haz
      (haa.integrable (by norm_num)))

/-- Oracle squared prediction loss among all measurable functions of the observed feature. -/
noncomputable def oracleRisk {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (Y : Ω → ℝ) (x : Ω → E) : ℝ≥0∞ :=
  ⨅ f : {g : E → ℝ // Measurable g}, ∫⁻ s, ENNReal.ofReal ((Y s - f.val (x s)) ^ 2) ∂μ

/-- A measurable version of the conditional mean attains the infimum, including
when some competing predictors have infinite expected loss. -/
theorem oracleRisk_eq_of_conditionalMean {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {x : Ω → E} (hx : Measurable x) {a : E → ℝ} (ha : Measurable a)
    (ha₂ : MemLp (a ∘ x) 2 μ)
    (hmean : μ[Y | MeasurableSpace.comap x inferInstance] =ᵐ[μ] a ∘ x) :
    oracleRisk μ Y x = ∫⁻ s, ENNReal.ofReal ((Y s - a (x s)) ^ 2) ∂μ := by
  unfold oracleRisk
  apply le_antisymm
  · exact iInf_le (fun f : {g : E → ℝ // Measurable g} =>
      ∫⁻ s, ENNReal.ofReal ((Y s - f.val (x s)) ^ 2) ∂μ) ⟨a, ha⟩
  refine le_iInf fun ⟨f, hf⟩ => ?_
  let e := Y - a ∘ x
  let r := Y - f ∘ x
  let g := a ∘ x - f ∘ x
  have he₂ : MemLp e 2 μ := hY.sub ha₂
  have hrm : AEStronglyMeasurable r μ := hY.aestronglyMeasurable.sub
    (hf.comp hx).aestronglyMeasurable
  change (∫⁻ s, ENNReal.ofReal (e s ^ 2) ∂μ) ≤ (∫⁻ s, ENNReal.ofReal (r s ^ 2) ∂μ)
  by_cases htop : (∫⁻ s, ENNReal.ofReal (r s ^ 2) ∂μ) = ⊤
  · rw [htop]; exact le_top
  have hr₂ : MemLp r 2 μ := (memLp_two_iff_integrable_sq hrm).mpr
    ((lintegral_ofReal_ne_top_iff_integrable (hrm.pow _) (ae_of_all μ fun _ =>
      sq_nonneg _)).mp htop)
  have hg₂ : MemLp g 2 μ := by
    convert hr₂.sub he₂ using 1
    dsimp [r, e, g]; abel
  have ham := (ha.comp (comap_measurable x)).stronglyMeasurable
  have hem : μ[e | MeasurableSpace.comap x inferInstance] =ᵐ[μ] 0 := by
    refine (condExp_sub (hY.integrable (by norm_num)) (ha₂.integrable (by norm_num)) _).trans ?_
    rw [condExp_of_stronglyMeasurable hx.comap_le ham (ha₂.integrable (by norm_num))]
    filter_upwards [hmean] with s hs
    simp [hs]
  have hgm := (ha.sub hf).comp (comap_measurable x)
  have hge : (∫ s, g s * e s ∂μ) = 0 :=
    integral_mul_condCentered hx.comap_le hgm.stronglyMeasurable hg₂ he₂ hem
  have hpoint (s : Ω) : r s ^ 2 = e s ^ 2 + g s ^ 2 + 2 * (g s * e s) := by
    simp only [r, g, e, Pi.sub_apply, Function.comp_apply]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal he₂.integrable_sq (ae_of_all μ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hr₂.integrable_sq (ae_of_all μ fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hpoint]
  rw [integral_add (f := fun s => e s ^ 2 + g s ^ 2) (g := fun s => 2 * (g s * e s))
      (he₂.integrable_sq.add hg₂.integrable_sq) ((hg₂.integrable_mul he₂).const_mul 2),
    integral_add he₂.integrable_sq hg₂.integrable_sq, integral_const_mul, hge]
  linarith [integral_nonneg (μ := μ) (fun s => sq_nonneg (g s))]

/-- With any measurement variance, observing the latent feature gives the oracle
loss equal to the actual second moment of the response error. -/
theorem cleanFeatureOracleRisk {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hdesign : HasTestDesign μ D c)
    (herr : HasCenteredTestError μ) (θ : Feature p) :
    oracleRisk μ (testResponse θ) (fun s => s.1.1) = cleanOracleLoss μ := by
  let z : LatentTest p → Feature p := fun s => s.1.1
  let a := fun s => predict (z s) θ
  have hz : HasLaw z (multivariateGaussian 0 D) μ := measurePreserving_fst.hasLaw.fun_comp hdesign
  have ha₂ : MemLp a 2 μ := (gaussianReal_zero_moments (gaussianPredictionScore hz hD θ)
    (quadraticLoss_nonneg hD θ)).1
  have hzmeas : Measurable z := measurable_fst.comp measurable_fst
  have hzl : Measurable[latentTestSigma p] z := measurable_fst.comp (comap_measurable Prod.fst)
  have hm : latentTestSigma p ≤ (inferInstance : MeasurableSpace (LatentTest p)) :=
    measurable_fst.comap_le
  have hmz := hzmeas.comap_le
  have hmean : μ[testResponse θ | MeasurableSpace.comap z inferInstance] =ᵐ[μ] a := by
    change μ[a + Prod.snd | _] =ᵐ[μ] a
    refine (condExp_add (ha₂.integrable (by norm_num)) (herr.1.integrable (by norm_num)) _).trans ?_
    have ham : StronglyMeasurable[MeasurableSpace.comap z inferInstance] a :=
      ((measurable_predict_fixed θ).comp (comap_measurable z)).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable hmz ham (ha₂.integrable (by norm_num))]
    simpa using (Filter.EventuallyEq.rfl (f :=
      a)).add (condExp_zero_of_tower hzl.comap_le hm herr.2)
  have hY : MemLp (testResponse θ) 2 μ := ha₂.add herr.1
  rw [oracleRisk_eq_of_conditionalMean hY hzmeas (measurable_predict_fixed θ) ha₂ hmean]
  simp [testResponse, cleanOracleLoss, z]

/-- The infimum over all predictors based on the measured feature exceeds the clean
oracle by exactly the measurement loss, including at zero measurement variance. -/
theorem measuredFeatureOracleRisk {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hdesign : HasTestDesign μ D c)
    (herr : HasCenteredTestError μ) (θ : Feature p) :
    oracleRisk μ (testResponse θ) testCovariate = cleanOracleLoss μ +
      ENNReal.ofReal (measurementLoss D c θ) := by
  rcases eq_or_lt_of_le (show 0 ≤ c from bot_le) with h | hc
  · subst c
    rw [measurementLoss_zero, ENNReal.ofReal_zero, add_zero,
      ← cleanFeatureOracleRisk hD hdesign herr θ]
    apply iInf_congr
    intro f
    apply lintegral_congr_ae
    filter_upwards [testCovariate_eq_clean_noiseless hdesign] with s hs
    simp only [hs]
  let β := predictiveCoefficient D c θ
  have hz : HasLaw (fun s : LatentTest p => s.1.1) (multivariateGaussian 0 D) μ :=
    measurePreserving_fst.hasLaw.fun_comp hdesign
  have hY : MemLp (testResponse θ) 2 μ := ((gaussianReal_zero_moments
    (gaussianPredictionScore hz hD θ)
    (quadraticLoss_nonneg hD θ)).1).add herr.1
  have hsig := (observedCovariance_posDef hD hc).posSemidef
  obtain ⟨_, _, hx, _⟩ := gaussianMeasurementReduction hD hc hdesign
  have hβ₂ := (gaussianReal_zero_moments (gaussianPredictionScore hx hsig β)
    (quadraticLoss_nonneg hsig β)).1
  have hxmeas : Measurable (testCovariate : LatentTest p → Feature p) :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
  rw [oracleRisk_eq_of_conditionalMean hY hxmeas (measurable_predict_fixed β) hβ₂
    (conditionalPredictors p μ D c θ inferInstance hD hc hdesign herr).1]
  change fixedCoefficientRisk μ θ β = _
  rw [fixedCoefficientRiskDecomposition p μ D c θ β inferInstance hD hc hdesign herr]
  simp [β, quadraticLoss]

end Papers.arxiv_2612_42617
