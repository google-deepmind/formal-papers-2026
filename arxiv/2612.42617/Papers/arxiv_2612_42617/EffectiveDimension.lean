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

public import Papers.arxiv_2612_42617.CovarianceConcentration

/-!
# Effective dimension after isotropic measurement noise

This file proves equation `eff_dim_lambda_n` for every orthogonal
orientation of a spectrum satisfying the clean effective-dimension assumption.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- The threshold count `F_D(t)`, with the closed cutoff used by `structuredRateAt`. -/
noncomputable def eigenvalueCountAt (d : Fin p → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => t ≤ d i).card

theorem eigenvalueCountAt_antitone (d : Fin p → ℝ) : Antitone (eigenvalueCountAt d) := by
  intro s t hst
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.trans (Finset.mem_filter.mp hi).2⟩

/-- The class count `F_𝒟(t)`, the supremum over admissible spectra. -/
noncomputable def classEigenvalueCount (spectra : Set (Fin p → ℝ)) (t : ℝ) : ℕ :=
  sSup ((fun d => eigenvalueCountAt d t) '' spectra)

theorem eigenvalueCountAt_le_class {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hd : d ∈ spectra) (t : ℝ) : eigenvalueCountAt d t ≤ classEigenvalueCount spectra t := by
  unfold classEigenvalueCount
  refine le_csSup ?_ ⟨d, hd, rfl⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  simpa [eigenvalueCountAt] using
    (Finset.card_le_card (Finset.filter_subset (fun i => t ≤ a i) Finset.univ))

/-- The effective dimension `tr(D(D+rI)⁻¹)` used in both the assumption and the tail. -/
noncomputable def effectiveDimension (D : Covariance p) (r : ℝ) : ℝ :=
  (D * (regularizedPopulation D r)⁻¹).trace

theorem effectiveDimension_eq_trace_whitened {D : Covariance p} (hD : D.PosSemidef)
    {r : ℝ} (hr : 0 < r) : effectiveDimension D r = (whitenedPopulation D r).trace :=
  (trace_whitenedPopulation hD hr).symm

theorem effectiveDimension_orthogonal (U D : Covariance p) (hU : U * Uᵀ = 1) (r : ℝ) :
    effectiveDimension (U * D * Uᵀ) r = effectiveDimension D r := by
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hP : regularizedPopulation (U * D * Uᵀ) r = U * regularizedPopulation D r * Uᵀ := by
    simp only [regularizedPopulation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU]
  let P := regularizedPopulation D r
  have hinv : (U * P * Uᵀ)⁻¹ = U * P⁻¹ * Uᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU,
      Matrix.inv_eq_right_inv hU,
      Matrix.mul_assoc]
  unfold effectiveDimension
  rw [hP, hinv]
  calc ((U * D * Uᵀ) * (U * P⁻¹ * Uᵀ)).trace = (U * (D * (Uᵀ * U) * P⁻¹) * Uᵀ).trace := by
         simp only [Matrix.mul_assoc]
       _ = (D * P⁻¹).trace := by
         rw [hUT, Matrix.mul_one, trace_mul_cycle, hUT, Matrix.one_mul]

/-- The observed covariance can be singular when the measurement variance is zero. -/
theorem observedCovariance_posSemidef_of_nonneg {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0) :
    (observedCovariance D c).PosSemidef :=
  hD.add ((PosSemidef.one : (1 : Covariance p).PosSemidef).smul c.val_nonneg)

theorem effectiveDimension_observed_oriented (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) r =
      ∑ i, ((c : ℝ) + d i) / ((c : ℝ) + d i + r) := by
  let s : Fin p → ℝ := fun i => (c : ℝ) + d i
  have hs (i : Fin p) : 0 ≤ s i := add_nonneg c.val_nonneg (hd i)
  have hsum : observedCovariance (diagonal d) c = diagonal s := by
    simp only [observedCovariance, isotropicCovariance, smul_one_eq_diagonal,
      diagonal_add, add_comm, s]
  have hrotate : observedCovariance (U * diagonal d * Uᵀ) c = U *
    observedCovariance (diagonal d) c * Uᵀ := by
    simp only [observedCovariance, isotropicCovariance, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU]
  rw [hrotate, effectiveDimension_orthogonal U _ hU, hsum,
    effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hs) hr,
      trace_whitenedPopulation_diagonal s hs hr]

theorem shifted_shrinkage_le {x r c : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hc : 0 ≤ c) :
    (c + x) / (c + x + r) ≤ x / (x + r) + c / r := by
  rw [add_div]
  have h₁ : c / (c + x + r) ≤ c / r := div_le_div_of_nonneg_left hc hr (by linarith)
  have h₂ : x / (c + x + r) ≤ x / (x + r) :=
    div_le_div_of_nonneg_left hx (by linarith) (by linarith)
  linarith

/-- Isotropic noise adds at most `p c/r` to the effective dimension at every positive r. -/
theorem effectiveDimension_observed_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) r ≤
      effectiveDimension (diagonal d) r + p * ((c : ℝ) / r) := by
  rw [effectiveDimension_observed_oriented d hd U hU c hr,
    effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hr,
      trace_whitenedPopulation_diagonal d hd hr]
  calc _ ≤ ∑ i, (d i / (d i + r) + (c : ℝ) / r) := Finset.sum_le_sum fun i _ =>
    shifted_shrinkage_le (hd i) hr c.val_nonneg
       _ = _ := by simp [Finset.sum_add_distrib]

/-- The clean effective-dimension assumption, uniform on the scale interval `(0,t₁]`. -/
def HasEffectiveDimensionBound (spectra : Set (Fin p → ℝ)) (Ceff t₁ : ℝ) : Prop :=
  ∀ d ∈ spectra, ∀ r : ℝ, 0 < r → r ≤ t₁ →
    effectiveDimension (diagonal d) r ≤ Ceff * eigenvalueCountAt d r

/-- For `r ≥ 2t`, the class count at `2t` controls the observed normalized trace. -/
theorem effectiveDimension_div_le_count {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0)
    {Ceff t₁ t r : ℝ} (hEff : HasEffectiveDimensionBound spectra Ceff t₁) (hC : 0 ≤ Ceff)
    (ht : 0 < t) (hscale : 2 * t ≤ r) (hr₁ : r ≤ t₁) :
    effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) r / n ≤
      Ceff * ((classEigenvalueCount spectra (2*t) : ℝ) / n) + (p / (n : ℝ)) * (c / r) := by
  have hr : 0 < r := by linarith
  have hcount := (eigenvalueCountAt_antitone d hscale).trans (eigenvalueCountAt_le_class hmem (2*t))
  have hcR : (eigenvalueCountAt d r : ℝ) ≤ (classEigenvalueCount spectra (2*t) :
    ℝ) := by exact_mod_cast hcount
  have heff := (hEff d hmem r hr hr₁).trans (mul_le_mul_of_nonneg_left hcR hC)
  calc effectiveDimension _ r / n ≤ (effectiveDimension (diagonal d) r + p * ((c : ℝ) / r)) / n :=
         div_le_div_of_nonneg_right (effectiveDimension_observed_le d hd U hU c hr) (by positivity)
       _ ≤ (Ceff * classEigenvalueCount spectra (2*t) + p * ((c : ℝ) / r)) / n := by gcongr
       _ = _ := by ring

/-- The class tuning `r = A max(t,c)` gives the second bound in the paper `eff_dim_lambda_n`. -/
theorem effectiveDimension_div_le_tuned {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0)
    {Ceff t₁ t A φ : ℝ} (hEff : HasEffectiveDimensionBound spectra Ceff t₁) (hC : 0 ≤ Ceff)
    (ht : 0 < t) (hA : 2 ≤ A) (hr₁ : A * max t c ≤ t₁) (hφ : p / (n : ℝ) ≤ φ) :
    effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) (A * max t c) / n ≤
      Ceff * ((classEigenvalueCount spectra (2*t) : ℝ) / n) + φ / A := by
  have hA₀ : 0 < A := by linarith
  have hm : 0 < max t (c : ℝ) := lt_max_of_lt_left ht
  have hscale : 2 * t ≤ A * max t c := mul_le_mul hA (le_max_left ..) ht.le hA₀.le
  have hc : (c : ℝ) / (A * max t c) ≤ 1 / A := by
    apply (div_le_iff₀ (mul_pos hA₀ hm)).mpr
    rw [← mul_assoc, one_div_mul_cancel hA₀.ne', one_mul]; exact le_max_right ..
  have hφ₀ : 0 ≤ φ := (by positivity : 0 ≤ p / (n : ℝ)).trans hφ
  refine (effectiveDimension_div_le_count hmem hd U hU c hEff hC ht hscale hr₁).trans ?_
  gcongr
  calc p / (n : ℝ) * ((c : ℝ) / (A * max t c)) ≤ φ * (1 / A) := mul_le_mul hφ hc (by positivity) hφ₀
       _ = _ := by ring

/-- At the class tuning, the same count bound gives both the Loewner event and the paper's
fourth-moment rate. `hbudget` is the numerical smallness requirement on the
class count and aspect ratio; the Gaussian effective-rank tail is the probabilistic input. -/
theorem tunedCovariance_consequences {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0)
    {Ceff t₁ t A φ C : ℝ} (hEff : HasEffectiveDimensionBound spectra Ceff t₁) (hCeff : 0 ≤ Ceff)
    (ht : 0 < t) (hA : 2 ≤ A) (hr₁ : A * max t c ≤ t₁) (hφ : p / (n : ℝ) ≤ φ)
    (hKL : GaussianEffectiveRankTail C) (hC : 1 ≤ C) (hn : 0 < n)
    (hu : 1 ≤ (n : ℝ) / (32 * C ^ 2)) (hη : (classEigenvalueCount spectra (2 * t) : ℝ) / n ≤ 1)
    (hbudget : Ceff * ((classEigenvalueCount spectra (2 * t) : ℝ) / n) + φ / A ≤ 1 / (32 * C ^ 2)) :
    let K := observedCovariance (U * diagonal d * Uᵀ) c
    let r := A * max t c
    let η := (classEigenvalueCount spectra (2*t) : ℝ) / n
    (1 - ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * C ^ 2)))) ≤
      gaussianRows n K {X | (1 / 2 : ℝ) • regularizedPopulation K r ≤
        regularizedPopulation (sampleCovariance X) r ∧
        regularizedPopulation (sampleCovariance X) r ≤ (3 / 2 : ℝ) • regularizedPopulation K r}) ∧
    (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤
      (768 * Real.exp 1 * C ^ 4 * (max Ceff φ) ^ 2) * (η + ((c : ℝ) / r) ^ 2) := by
  intro K r η
  have hD : (U * diagonal d * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same U
  have hK := observedCovariance_posSemidef_of_nonneg hD c
  have hA₀ : 0 < A := by linarith
  have hm : 0 < max t (c : ℝ) := lt_max_of_lt_left ht
  have hr : 0 < r := mul_pos hA₀ hm
  have hscale : 2 * t ≤ r := mul_le_mul hA (le_max_left ..) ht.le hA₀.le
  have hbudget' : effectiveDimension K r / n ≤ 1 / (32 * C ^ 2) :=
    (effectiveDimension_div_le_tuned hmem hd U hU c hEff hCeff ht hA hr₁ hφ).trans hbudget
  have hsmall : effectiveDimension K r / n ≤ 1 := hbudget'.trans (by
    apply (div_le_iff₀ (by positivity : 0 < 32 * C ^ 2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ C + 1 by linarith)])
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hc : 0 ≤ (c : ℝ) / r := div_nonneg c.val_nonneg hr.le
  have hdim : effectiveDimension K r / n ≤ max Ceff φ * (η + (c : ℝ) / r) := by
    refine (effectiveDimension_div_le_count hmem hd U hU c hEff hCeff ht hscale hr₁).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hη₀)
      (mul_le_mul_of_nonneg_right (hφ.trans (le_max_right ..)) hc)
  exact ⟨regularizedSample_sandwich_highProbability hKL hC hn hK hr hbudget' hu,
    regularizedDeviation_fourthMoment_of_dimensionControl hKL
      (by linarith) hn hK hr hη₀ hη hsmall hdim⟩

/-- The positive clean crossover in the paper, defined by a supremum rather than by
an equality of the bias and variance terms. `σsq` denotes the response variance. -/
noncomputable def cleanCrossoverScale (n : ℕ) (spectra : Set (Fin p → ℝ)) (R ν σsq : ℝ) : ℝ :=
  sSup {s : ℝ | 0 < s ∧ R ^ 2 * s ^ ν ≤ σsq * classEigenvalueCount spectra s / n}

/-- At twice the positive crossover, the normalized class count is strictly less
than `(R² 2^ν/σsq) t^ν`, even if the defining supremum is not attained. -/
theorem cleanCrossover_countRatio_lt {spectra : Set (Fin p → ℝ)} {R ν σsq t : ℝ}
    (htdef : t = cleanCrossoverScale n spectra R ν σsq) (ht : 0 < t) (hσ : 0 < σsq) :
    (classEigenvalueCount spectra (2 * t) : ℝ) / n < (R ^ 2 * (2 : ℝ) ^ ν / σsq) * t ^ ν := by
  let S := {s : ℝ | 0 < s ∧ R ^ 2 * s ^ ν ≤ σsq * classEigenvalueCount spectra s / n}
  change t = sSup S at htdef
  have hS : BddAbove S := by
    by_contra h
    have : t = 0 := by simpa [csSup_of_not_bddAbove h] using htdef
    linarith
  have hv : σsq * classEigenvalueCount spectra (2 * t) / n < R ^ 2 * (2 * t) ^ ν := by
    by_contra! hm
    have hmem : 2 * t ∈ S := ⟨by positivity, hm⟩
    have hle := le_csSup hS hmem
    rw [← htdef] at hle
    linarith
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le] at hv
  rw [div_mul_eq_mul_div, lt_div_iff₀ hσ]
  calc (classEigenvalueCount spectra (2 * t) : ℝ) / n * σsq = σsq *
    classEigenvalueCount spectra (2 * t) / n := by ring
       _ < R ^ 2 * ((2 : ℝ) ^ ν * t ^ ν) := hv
       _ = _ := by ring

/-- Under the manuscript's `tₙ → 0` assumption, the normalized count `ηₙ` tends
to zero for fixed positive `ν` and response variance, with dimension allowed to vary. -/
theorem cleanCrossover_countRatio_tendsto_zero {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {R ν σsq : ℝ} {t : ℕ → ℝ}
    (htdef : ∀ᶠ n in Filter.atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
    (ht : ∀ᶠ n in Filter.atTop, 0 < t n) (hlim : Filter.Tendsto t Filter.atTop (nhds 0))
    (hν : 0 < ν) (hσ : 0 < σsq) :
    Filter.Tendsto (fun n => (classEigenvalueCount (spectra n) (2 * t n) : ℝ) / n)
      Filter.atTop (nhds 0) := by
  apply squeeze_zero' (g := fun n => (R ^ 2 * (2 : ℝ) ^ ν / σsq) * t n ^ ν)
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [htdef, ht] with n hdef hpos using (cleanCrossover_countRatio_lt hdef hpos hσ).le
  · simpa using (hlim.rpow_const_nhds_zero hν).const_mul (R ^ 2 * (2 : ℝ) ^ ν / σsq)

end Papers.arxiv_2612_42617
