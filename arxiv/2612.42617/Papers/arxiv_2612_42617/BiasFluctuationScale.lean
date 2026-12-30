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

public import Papers.arxiv_2612_42617.GaussianBiasBound
public import Papers.arxiv_2612_42617.DiagonalBias

/-! # The size of the random bias terms at the class tuning -/

@[expose] public section

open Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The two terms are the effective dimension of the clean spectrum and the
squared measurement contribution from at most p coordinates. -/
theorem trace_sq_whitened_observed_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    let B := whitenedPopulation (observedCovariance (diagonal d) c) r
    (B * B).trace ≤ 2 * effectiveDimension (diagonal d) r + 2 * p * ((c : ℝ)/r)^2 := by
  dsimp only
  let s (i : Fin p) : ℝ := c + d i
  have hK : observedCovariance (diagonal d) c = diagonal s := observedCovariance_diagonal d c
  rw [hK, whitenedPopulation_diagonal_eq s (fun i => add_nonneg c.val_nonneg (hd i)) hr,
    diagonal_mul_diagonal, trace_diagonal, effectiveDimension_eq_trace_whitened
      (posSemidef_diagonal_iff.mpr hd) hr,
    trace_whitenedPopulation_diagonal d hd hr]
  let a (i : Fin p) := d i / (d i + r)
  let z := (c : ℝ)/r
  have hscale (i : Fin p) : ((c : ℝ) + d i) / (c + d i + r) ≤ a i + z :=
    shifted_shrinkage_le (hd i) hr c.val_nonneg
  have hbound (i : Fin p) : (((c : ℝ) + d i)/(c + d i + r))^2 ≤ 2*a i + 2*z^2 := by
    have hi : 0 ≤ a i := div_nonneg (hd i) (by linarith [hd i])
    have hj : a i ≤ 1 := (div_le_one (by linarith [hd i])).2 (by linarith)
    have hsh := pow_le_pow_left₀ (div_nonneg (add_nonneg c.val_nonneg (hd i)) (add_nonneg
      (add_nonneg c.val_nonneg (hd i)) hr.le)) (hscale i) 2
    exact hsh.trans (by nlinarith only [sq_nonneg (a i - z), mul_nonneg hi (sub_nonneg.mpr hj)])
  calc _ ≤ ∑ i, (2*a i + 2*z^2) := Finset.sum_le_sum (fun i _ => by simpa only [sq] using hbound i)
       _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                               Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a, z]; ring

/-- A dimension-free multiplier in front of the localized source norm. -/
noncomputable def classBiasFluctuationConstant (k : ℕ) (E φ : ℝ) : ℝ :=
  16 * (k+1:ℝ)^2 * (E+φ) +
  8 * (resolventRemainderConstant k)^2 * (384 * Real.exp 1 * 7200^4) * (E^2+φ^2)

/-- Finite-sample conversion of the two Gaussian moments to the spectral count
at scale 2t and the squared ratio of measurement variance to regularization. -/
theorem gaussianBiasFluctuation_le_count (k : ℕ) {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0) {E φ t₁ t r : ℝ}
    (hEff : HasEffectiveDimensionBound spectra E t₁) (hE : 0 ≤ E)
    (ht : 0 < t) (hscale : 2 * t ≤ r) (hr₁ : r ≤ t₁) (hp : (p : ℝ) / n ≤ φ)
    (hη : (classEigenvalueCount spectra (2 * t) : ℝ) / n ≤ 1) :
    let η := (classEigenvalueCount spectra (2*t) : ℝ)/n
    gaussianBiasFluctuation n k (observedCovariance (diagonal d) c) r ≤
      classBiasFluctuationConstant k E φ * (η + ((c : ℝ)/r)^2) := by
  intro η
  let z := (c : ℝ)/r
  let K := observedCovariance (diagonal d) c
  let B := whitenedPopulation K r
  let H := (resolventRemainderConstant k)^2 * (384 * Real.exp 1 * 7200^4)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hφ : 0 ≤ φ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hp
  have hr : 0 < r := by linarith
  have hz : 0 ≤ z := div_nonneg c.val_nonneg hr.le
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hclean : effectiveDimension (diagonal d) r / n ≤ E*η := by
    have hh := (eigenvalueCountAt_antitone d hscale).trans (eigenvalueCountAt_le_class hmem (2*t))
    have hh' : (eigenvalueCountAt d r : ℝ) ≤
      classEigenvalueCount spectra (2*t) := by exact_mod_cast hh
    calc _ ≤ (E * (classEigenvalueCount spectra (2*t) : ℝ)) / n :=
              div_le_div_of_nonneg_right ((hEff d hmem r hr hr₁).trans
                (mul_le_mul_of_nonneg_left hh' hE)) (by positivity)
         _ = _ := by dsimp [η]; ring
  have htrace : (B*B).trace/n ≤ 2*(E+φ)*(η+z^2) := by
    have h := div_le_div_of_nonneg_right (trace_sq_whitened_observed_le d hd c hr)
      (Nat.cast_nonneg n (α := ℝ))
    change (B*B).trace/n ≤ _ at h
    calc _ ≤ 2*(effectiveDimension (diagonal d) r / n) + 2*((p:ℝ)/n)*z^2 := h.trans_eq (by ring)
         _ ≤ 2*(E*η) + 2*φ*z^2 := by gcongr
         _ ≤ _ := by nlinarith [mul_nonneg hE (sq_nonneg z), mul_nonneg hφ hη₀]
  have hdim : effectiveDimension K r / n ≤ E*η + φ*z := by
    have h := effectiveDimension_div_le_count hmem hd (1 :
      Covariance p) (by simp) c hEff hE ht hscale hr₁ (n := n)
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp hz))
  have hdim₀ : 0 ≤ effectiveDimension K r / n := by
    have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) c
    rw [effectiveDimension_eq_trace_whitened hK hr]
    exact div_nonneg (whitenedPopulation_posSemidef hK r).trace_nonneg (by positivity)
  have hdim₂ : (effectiveDimension K r / n)^2 ≤ 2*(E^2+φ^2)*(η+z^2) := by
    have h₁ := pow_le_pow_left₀ hdim₀ hdim 2
    have h₂ : η^2 ≤ η := by nlinarith [mul_nonneg hη₀ (sub_nonneg.mpr hη)]
    nlinarith [sq_nonneg (E*η - φ*z), mul_nonneg (sq_nonneg E) (sub_nonneg.mpr h₂),
      mul_nonneg (sq_nonneg φ) hη₀, mul_nonneg (sq_nonneg E) (sq_nonneg z)]
  change 4 * (((k+1:ℝ)^2 / n) * (2*(B*B).trace) + H * (effectiveDimension K r/n)^2) ≤ _
  calc _ = 4 * (2*(k+1:ℝ)^2 * ((B*B).trace / n) + H * (effectiveDimension K r/n)^2) := by ring
       _ ≤ 4 * (2*(k+1:ℝ)^2 * (2*(E+φ)*(η+z^2)) + H * (2*(E^2+φ^2)*(η+z^2))) := by gcongr
       _ = _ := by unfold classBiasFluctuationConstant; dsimp only [H, z]; ring

end Papers.arxiv_2612_42617
