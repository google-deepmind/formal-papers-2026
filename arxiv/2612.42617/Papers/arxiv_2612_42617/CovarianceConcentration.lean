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

public import Papers.arxiv_2612_42617.WhitenedCovariance
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Effective-rank covariance tails and their consequences

The probability estimates here take an explicit upper-tail hypothesis. The fourth
moment and its integrability follow by integrating that tail, without a moment
hypothesis. For the manuscript application `Z` is the Euclidean operator norm
of the regularized sample covariance error and `d` is the whitened trace.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2612_42617

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}

/-- Threshold in Lemma `concentration_koltchinskii` (i), including the linear regime. -/
noncomputable def covarianceThreshold (C d : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  C * max (Real.sqrt ((d + u) / n)) ((d + u) / n)

/-- Explicit tail input at all confidence parameters `u ≥ 1`. -/
def CovarianceTailBound (μ : Measure Ω) (Z : Ω → ℝ) (C d : ℝ) (n : ℕ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → μ {ω | covarianceThreshold C d n u < Z ω} ≤ ENNReal.ofReal (Real.exp (-u))

/-- The threshold at `u = 1` controls the full profile after linear rescaling in `u`. -/
private theorem covarianceThreshold_le_mul {C d u : ℝ} {n : ℕ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hn : 0 < n) (hu : 1 ≤ u) : covarianceThreshold C d n u ≤ u * covarianceThreshold C d n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let x := (d + 1) / (n : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hu' : 0 ≤ u := by linarith
  have hlinear : (d + u) / n ≤ u * x := by
    dsimp [x]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn'.le
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]
  have hroot : Real.sqrt ((d + u) / n) ≤ u * Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hlinear.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt hx]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hu' (sub_nonneg.mpr hu)]) hx
  unfold covarianceThreshold
  change C * _ ≤ u * (C * max (Real.sqrt x) x)
  rw [mul_left_comm u C, mul_max_of_nonneg _ _ hu']
  exact mul_le_mul_of_nonneg_left (max_le_max hroot hlinear) hC

/-- At the manuscript's confidence level, small normalized effective dimension gives
an exponentially small probability for `Z > 1/2`. -/
theorem covariance_badEvent_le {C d : ℝ} {n : ℕ} (htail : CovarianceTailBound μ Z C d n)
    (hC : 1 ≤ C) (hn : 0 < n) (hd : d / n ≤ 1 / (32 * C ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * C ^ 2)) :
    μ {ω | 1 / 2 < Z ω} ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * C ^ 2)))) := by
  let u := (n : ℝ) / (32 * C ^ 2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC' : 0 < C := by linarith
  have hxu : (d + u) / n ≤ 1 / (16 * C ^ 2) := by
    dsimp [u]; rw [add_div]
    have heq : ((n : ℝ) / (32 * C ^ 2)) / n = 1 / (32 * C ^ 2) := by field_simp
    rw [heq]; linarith [show (1 : ℝ) / (16 * C ^ 2) = 2 * (1 / (32 * C ^ 2)) by ring]
  have hs : Real.sqrt ((d + u) / n) ≤ 1 / (2 * C) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hxu.trans ?_⟩
    field_simp
    nlinarith [sq_nonneg C]
  have hl : (d + u) / n ≤ 1 / (2 * C) := by
    refine hxu.trans ?_; apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg hC'.le (sub_nonneg.mpr hC)]
  have hthreshold : covarianceThreshold C d n u ≤ 1 / 2 := by
    unfold covarianceThreshold
    calc C * _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (max_le hs hl) hC'.le
      _ = _ := by field_simp
  exact (measure_mono fun ω hω => hthreshold.trans_lt hω).trans (htail u hu)

/-- A tail dominated by `exp(1 - t)` has a finite fourth moment at most `24 e`.
The proof applies layer cake with derivative `4 t³` and evaluates the gamma integral. -/
private theorem fourthMoment_of_exponentialTail {W : Ω → ℝ} (hW : AEMeasurable W μ)
    (hW₀ : 0 ≤ᵐ[μ] W) (htail : ∀ t > (0 : ℝ), μ {ω | t < W ω} ≤ ENNReal.ofReal (Real.exp (1 - t))) :
    Integrable (fun ω => W ω ^ 4) μ ∧ (∫ ω, W ω ^ 4 ∂μ) ≤ 24 * Real.exp 1 := by
  let g : ℝ → ℝ := fun t => 4 * t ^ 3
  have hg (t : ℝ) : (∫ s in 0..t, g s) = t ^ 4 := by
    simp [g, intervalIntegral.integral_const_mul, integral_pow]; ring
  have hg₀ : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp [g]; positivity
  have hΓ : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ 3) (Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := 4) (by norm_num) using 1
    norm_num
  have hΓval : (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ 3) = 6 := by
    have h := Real.Gamma_eq_integral (s := 4) (by norm_num)
    norm_num [Nat.factorial] at h
    exact h.symm
  let F : ℝ → ℝ := fun t => (4 * Real.exp 1) * (Real.exp (-t) * t ^ 3)
  have hF : IntegrableOn F (Ioi 0) := hΓ.const_mul _
  have hF₀ : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ F t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp [F]; positivity
  have heq (t : ℝ) : Real.exp (1 - t) * g t = F t := by
    rw [sub_eq_add_neg, Real.exp_add]; dsimp [g, F]; ring
  have hval : (∫ t in Ioi 0, F t) = 24 * Real.exp 1 := by
    dsimp [F]; rw [integral_const_mul, hΓval]; ring
  have hbound : (∫⁻ ω, ENNReal.ofReal (W ω ^ 4) ∂μ) ≤ ENNReal.ofReal (24 * Real.exp 1) := by
    simp_rw [← hg]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul μ hW₀ hW
      (fun t _ => (by fun_prop : Continuous g).intervalIntegrable ..) hg₀]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hF hF₀]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [← heq, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (htail t ht) _
  have hpow₀ : ∀ᵐ ω ∂μ, 0 ≤ W ω ^ 4 := ae_of_all _ fun ω => by positivity
  have hint : Integrable (fun ω => W ω ^ 4) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hW.pow_const 4).aestronglyMeasurable hpow₀).mp
      (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpow₀] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff
    (by positivity)).mp hbound
/-- Integrability and a fourth-moment estimate, including the large-dimension regime. -/
theorem CovarianceTailBound.fourthMoment [IsProbabilityMeasure μ] {C d : ℝ} {n : ℕ}
    (htail : CovarianceTailBound μ Z C d n) (hZ : AEMeasurable Z μ) (hZ₀ : 0 ≤ᵐ[μ] Z)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hn : 0 < n) :
    Integrable (fun ω => Z ω ^ 4) μ ∧
    (∫ ω, Z ω ^ 4 ∂μ) ≤ 24 * Real.exp 1 * covarianceThreshold C d n 1 ^ 4 := by
  obtain rfl | hC := hC.eq_or_lt
  · have hz : μ {ω | 0 < Z ω} = 0 := by
      refine le_antisymm ?_ bot_le
      apply ge_of_tendsto (f := fun u : ℝ => ENNReal.ofReal (Real.exp (-u)))
        (by
          simpa only [ENNReal.ofReal_zero, Function.comp_def] using
            (ENNReal.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero)
      exact Filter.eventually_atTop.mpr ⟨1, fun u hu => by
        simpa [covarianceThreshold] using htail u hu⟩
    have hZle : ∀ᵐ ω ∂μ, Z ω ≤ 0 := by simpa only [ae_iff, not_le] using hz
    have heq : (fun ω => Z ω ^ 4) =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [hZle, hZ₀] with ω hle hge
      simp [le_antisymm hle hge]
    exact ⟨integrable_zero _ _ _ |>.congr heq.symm, by
      simp [integral_congr_ae heq, covarianceThreshold]⟩
  let a := covarianceThreshold C d n 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := mul_pos hC (lt_max_of_lt_right (by positivity : (0 : ℝ) < (d + 1) / n))
  let W : Ω → ℝ := fun ω => Z ω / a
  have hw (t : ℝ) (_ht : 0 < t) : μ {ω | t < W ω} ≤ ENNReal.ofReal (Real.exp (1 - t)) := by
    by_cases hu : 1 ≤ t
    · have hle := covarianceThreshold_le_mul hC.le hd hn hu
      calc μ {ω | t < W ω} ≤ μ {ω | covarianceThreshold C d n t < Z ω} :=
             measure_mono fun ω hω => hle.trans_lt ((lt_div_iff₀ ha).mp hω)
           _ ≤ ENNReal.ofReal (Real.exp (-t)) := htail t hu
           _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · calc μ _ ≤ 1 := prob_le_one
           _ ≤ _ := by rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
                       exact Real.one_le_exp (by linarith)
  have hW₀ : 0 ≤ᵐ[μ] W := hZ₀.mono fun ω hω => div_nonneg hω ha.le
  obtain ⟨hWi, hWm⟩ := fourthMoment_of_exponentialTail (hZ.div_const a) hW₀ hw
  have hZE : (fun ω => Z ω ^ 4) = fun ω => a ^ 4 * W ω ^ 4 := by
    funext ω; rw [← mul_pow]; dsimp [W]; field_simp
  rw [hZE, integral_const_mul]
  exact ⟨hWi.const_mul _, (mul_le_mul_of_nonneg_left hWm
    (by positivity)).trans_eq (mul_comm ..)⟩
/-- The fourth moment is quadratic in `(d+1)/n` whenever this ratio is at most one. -/
theorem CovarianceTailBound.fourthMoment_smallDimension [IsProbabilityMeasure μ] {C d : ℝ} {n : ℕ}
    (htail : CovarianceTailBound μ Z C d n) (hZ : AEMeasurable Z μ) (hZ₀ : 0 ≤ᵐ[μ] Z)
    (hC : 0 < C) (hd : 0 ≤ d) (hn : 0 < n) (hsmall : (d + 1) / n ≤ 1) :
    (∫ ω, Z ω ^ 4 ∂μ) ≤ 24 * Real.exp 1 * C ^ 4 * ((d + 1) / n) ^ 2 := by
  refine (htail.fourthMoment hZ hZ₀ hC.le hd hn).2.trans_eq ?_
  let x := (d + 1) / (n : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs : x ≤ Real.sqrt x := Real.le_sqrt_of_sq_le
    (by nlinarith [mul_nonneg hx (sub_nonneg.mpr hsmall)])
  change _ * (C * max (Real.sqrt x) x) ^ 4 = _ * x ^ 2
  rw [max_eq_left hs, mul_pow, show (Real.sqrt x) ^ 4 =
    ((Real.sqrt x) ^ 2) ^ 2 by ring, Real.sq_sqrt hx]
  ring

/-- For a covariance contraction of norm `b` and trace `d`, the factor `b`
outside the effective-rank tail absorbs the denominator in `d/b`. No lower
bound on the leading eigenvalue is needed for this one-sided estimate. -/
theorem CovarianceTailBound.of_effectiveRank {C b d : ℝ} {n : ℕ}
    (htail : CovarianceTailBound μ Z (C * b) (d / b) n) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hn : 0 < n) : CovarianceTailBound μ Z C d n := by
  intro u hu
  have hu₀ : 0 ≤ u := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : covarianceThreshold (C * b) (d / b) n u ≤ covarianceThreshold C d n u := by
    unfold covarianceThreshold
    by_cases hzero : b = 0
    · subst b; simp only [mul_zero, zero_mul]; positivity
    have hbpos := lt_of_le_of_ne hb (Ne.symm hzero)
    let x := (d / b + u) / n
    let y := (d + u) / n
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hlinear : b * x ≤ y := by
      dsimp [x, y]; rw [← mul_div_assoc, mul_add, mul_div_cancel₀ _ hzero]
      exact div_le_div_of_nonneg_right (add_le_add_right
        (by simpa using mul_le_mul_of_nonneg_right hb₁ hu₀) _) hn'.le
    have hs : b * Real.sqrt x ≤ Real.sqrt y := by
      apply Real.le_sqrt_of_sq_le
      calc (b * Real.sqrt x) ^ 2 = b * (b * x) := by rw [mul_pow, Real.sq_sqrt hx]; ring
           _ ≤ 1 * (b * x) := mul_le_mul_of_nonneg_right hb₁ (by positivity)
           _ ≤ y := by simpa using hlinear
    rw [mul_assoc, mul_max_of_nonneg _ _ hb]
    exact mul_le_mul_of_nonneg_left (max_le_max hs hlinear) hC
  exact (measure_mono fun ω hω => hle.trans_lt hω).trans (htail u hu)

/-- The Gaussian sample-covariance inequality, in finite-dimensional
trace-effective-rank form. Here every matrix norm is the Euclidean operator norm.
Koltchinskii–Lounici, Corollary 2, equation (2.8), implies this statement.
The module `GaussianEffectiveRank` proves it with the explicit constant 7200. -/
def GaussianEffectiveRankTail (C : ℝ) : Prop :=
  ∀ {n p : ℕ} (B : Covariance p), 0 < n → B.PosSemidef →
    CovarianceTailBound (gaussianRows n B) (fun X => ‖sampleCovariance X - B‖)
      (C * ‖B‖) (B.trace / ‖B‖) n

private theorem regularizedDeviation_rawTail {C : ℝ} (hKL : GaussianEffectiveRankTail C)
    {n p : ℕ} (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef) (r : ℝ) :
    CovarianceTailBound (gaussianRows n K) (fun X => ‖regularizedDeviation K r X‖)
      (C * ‖whitenedPopulation K r‖) ((whitenedPopulation K r).trace /
        ‖whitenedPopulation K r‖) n := by
  let B := whitenedPopulation K r
  have ht := hKL B hn (whitenedPopulation_posSemidef hK r)
  intro u hu
  let E := {A : Covariance p | covarianceThreshold (C * ‖B‖) (B.trace / ‖B‖) n u < ‖A‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_norm
  have hl := congrArg (fun ν : Measure (Covariance p) =>
    ν E) (regularizedDeviation_map_gaussianRows n hK r)
  have hm : Measurable (fun X : Design n p => sampleCovariance X -
    whitenedPopulation K r) := by fun_prop
  rw [Measure.map_apply (continuous_regularizedDeviation K r).measurable hE,
    Measure.map_apply hm hE] at hl
  exact hl.le.trans (ht u hu)

/-- Transfer the effective-rank tail from the centered Wishart law to the original
Gaussian design, then use the contraction of the whitened covariance. -/
theorem regularizedDeviation_tail_of_effectiveRank {C : ℝ} (hKL : GaussianEffectiveRankTail C)
    (hC : 0 ≤ C) {n p : ℕ} (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef) {r : ℝ}
    (hr : 0 < r) : CovarianceTailBound (gaussianRows n K) (fun X => ‖regularizedDeviation K r X‖)
      C (K * (regularizedPopulation K r)⁻¹).trace n := by
  rw [← trace_whitenedPopulation hK hr]
  exact (regularizedDeviation_rawTail hKL hn hK r).of_effectiveRank hC
    (whitenedPopulation_posSemidef hK r).trace_nonneg (norm_nonneg _)
      (whitenedPopulation_norm_le_one hK hr) hn

/-- A high-probability two-sided Loewner sandwich at `δ = 1/(32C²)`.
The deterministic dimension condition covers both regularizations in parts (ii) and (iii-a). -/
theorem regularizedSample_sandwich_highProbability {C : ℝ} (hKL : GaussianEffectiveRankTail C)
    (hC : 1 ≤ C) {n p : ℕ} (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef) {r : ℝ}
    (hr : 0 < r) (hd : (K * (regularizedPopulation K r)⁻¹).trace / n ≤ 1 / (32 * C ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * C ^ 2)) :
    1 - ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * C ^ 2)))) ≤
      gaussianRows n K {X | (1 / 2 : ℝ) • regularizedPopulation K r ≤
        regularizedPopulation (sampleCovariance X) r ∧
        regularizedPopulation (sampleCovariance X) r ≤ (3 / 2 :
          ℝ) • regularizedPopulation K r} := by
  let G := {X : Design n p | ‖regularizedDeviation K r X‖ ≤ 1 / 2}
  have hG : MeasurableSet G := measurableSet_le (continuous_regularizedDeviation
    K r).norm.measurable measurable_const
  have hcompl : Gᶜ = {X | 1 / 2 < ‖regularizedDeviation K r X‖} := by ext; simp [G]
  have hb := covariance_badEvent_le (regularizedDeviation_tail_of_effectiveRank hKL
    (by linarith) hn hK hr) hC hn hd hu
  rw [← hcompl] at hb
  calc 1 - _ ≤ 1 - gaussianRows n K Gᶜ := tsub_le_tsub_left hb _
       _ = gaussianRows n K G := by rw [← prob_compl_eq_one_sub hG.compl, compl_compl]
       _ ≤ _ := measure_mono fun X hX => regularizedSample_sandwich_half X hK hr hX

theorem covariance_norm_le_trace {p : ℕ} {B : Covariance p} (hB :
    B.PosSemidef) : ‖B‖ ≤ B.trace := by
  calc ‖B‖ = ‖cfc (id : ℝ → ℝ) B‖ := by rw [cfc_id ℝ B hB.isHermitian.isSelfAdjoint]
       _ ≤ B.trace := by
         apply norm_cfc_le hB.trace_nonneg
         rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues,
           hB.isHermitian.trace_eq_sum_eigenvalues]
         rintro _ ⟨i, rfl⟩
         rw [id_eq, Real.norm_of_nonneg (hB.eigenvalues_nonneg i)]
         exact Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- For `tr B / n ≤ 1`, integrating the raw effective-rank tail yields the quadratic
rate in `tr B / n`, including singular covariance and arbitrarily small leading eigenvalue. -/
theorem regularizedDeviation_fourthMoment_of_effectiveRank {C :
    ℝ} (hKL : GaussianEffectiveRankTail C)
    (hC : 0 ≤ C) {n p : ℕ} (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef) {r : ℝ}
    (hr : 0 < r) (hsmall : (K * (regularizedPopulation K r)⁻¹).trace / n ≤ 1) :
    Integrable (fun X : Design n p => ‖regularizedDeviation K r X‖ ^ 4) (gaussianRows n K) ∧
    (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤
      384 * Real.exp 1 * C ^ 4 * ((K * (regularizedPopulation K r)⁻¹).trace / n) ^ 2 := by
  rw [← trace_whitenedPopulation hK hr] at hsmall ⊢
  let B := whitenedPopulation K r
  let b := ‖B‖
  let d := B.trace
  let y := d / (n : ℝ)
  let x := (d / b + 1) / (n : ℝ)
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := (whitenedPopulation_posSemidef hK r).trace_nonneg
  have hb₁ : b ≤ 1 := whitenedPopulation_norm_le_one hK hr
  have hbd : b ≤ d := covariance_norm_le_trace (whitenedPopulation_posSemidef hK r)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxy : b * x ≤ 2 * y := by
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul]; positivity
    dsimp only [x, y]; rw [← mul_div_assoc, ← mul_div_assoc, mul_add,
      mul_div_cancel₀ _ hb0, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hs : b * Real.sqrt x ≤ 2 * Real.sqrt y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    calc b ^ 2 * x = b * (b * x) := by ring
         _ ≤ 1 * (b * x) := mul_le_mul_of_nonneg_right hb₁ (by positivity)
         _ ≤ _ := by nlinarith
  have hl : b * x ≤ 2 * Real.sqrt y := hxy.trans (by
    gcongr; apply Real.le_sqrt_of_sq_le; nlinarith [mul_nonneg hy (sub_nonneg.mpr hsmall)])
  have hscale : covarianceThreshold (C * b) (d / b) n 1 ≤ C * (2 * Real.sqrt y) := by
    change (C * b) * max (Real.sqrt x) x ≤ _
    rw [mul_assoc, mul_max_of_nonneg _ _ hb]
    exact mul_le_mul_of_nonneg_left (max_le hs hl) hC
  obtain ⟨hi, hm⟩ := (regularizedDeviation_rawTail hKL hn hK r).fourthMoment
    (continuous_regularizedDeviation K r).norm.measurable.aemeasurable
    (ae_of_all _ fun _ => norm_nonneg _) (mul_nonneg hC hb) (div_nonneg hd hb) hn
  refine ⟨hi, hm.trans ?_⟩
  have hscale₀ : 0 ≤ covarianceThreshold (C * b) (d / b) n 1 := by
    change 0 ≤ (C * b) * max (Real.sqrt x) x; positivity
  calc 24 * Real.exp 1 * _ ≤ 24 * Real.exp 1 * (C * (2 * Real.sqrt y)) ^ 4 := by
         gcongr
       _ = 384 * Real.exp 1 * C ^ 4 * y ^ 2 := by
         rw [mul_pow, mul_pow, show (Real.sqrt y) ^ 4 =
           ((Real.sqrt y) ^ 2) ^ 2 by ring, Real.sq_sqrt hy]; ring

/-- The last inequality of part (iv) when the class supplies `d/n ≤ L*(η+c/λ)`.
The proof uses `η ≤ 1` and applies to all nonnegative measurement variances `c`. -/
theorem regularizedDeviation_fourthMoment_of_dimensionControl {C :
    ℝ} (hKL : GaussianEffectiveRankTail C)
    (hC : 0 ≤ C) {n p : ℕ} (hn : 0 < n) {K : Covariance p} (hK : K.PosSemidef) {r : ℝ}
    (hr : 0 < r) {η c L : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hsmall : (K * (regularizedPopulation K r)⁻¹).trace / n ≤ 1)
    (hdim : (K * (regularizedPopulation K r)⁻¹).trace / n ≤ L * (η + c / r)) :
    (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤
      (768 * Real.exp 1 * C ^ 4 * L ^ 2) * (η + (c / r) ^ 2) := by
  let y := (K * (regularizedPopulation K r)⁻¹).trace / n
  have hy : 0 ≤ y := by
    dsimp only [y]; rw [← trace_whitenedPopulation hK hr]
    exact div_nonneg (whitenedPopulation_posSemidef hK r).trace_nonneg (by positivity)
  have hs : y ^ 2 ≤ (L * (η + c / r)) ^ 2 := pow_le_pow_left₀ hy hdim 2
  have hsep : (η + c / r) ^ 2 ≤ 2 * (η + (c / r) ^ 2) := by
    nlinarith [sq_nonneg (η - c / r), mul_nonneg hη (sub_nonneg.mpr hη₁)]
  calc (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤
    384 * Real.exp 1 * C ^ 4 * y ^ 2 :=
         (regularizedDeviation_fourthMoment_of_effectiveRank hKL hC hn hK hr hsmall).2
       _ ≤ 384 * Real.exp 1 * C ^ 4 * (L * (η + c / r)) ^ 2 :=
         mul_le_mul_of_nonneg_left hs (by positivity)
       _ = (384 * Real.exp 1 * C ^ 4 * L ^ 2) * (η + c / r) ^ 2 := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hsep
         (by positivity : 0 ≤ 384 * Real.exp 1 * C ^ 4 * L ^ 2)).trans_eq (by ring)

end Papers.arxiv_2612_42617
