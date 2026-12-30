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

public import Papers.arxiv_2612_42617.SpectralCutoffCount
public import Papers.arxiv_2612_42617.RegularizedOrder
public import Papers.arxiv_2612_42617.SpectralEstimator

/-! # Conditional variance of thresholded iterated Tikhonov -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- Scalar variance multiplier, including the sample null space. -/
noncomputable def tikhonovVariance (q : ℕ) (r cutoff t : ℝ) : ℝ :=
  t * thresholdTikhonov q r cutoff t ^ 2

theorem tikhonovVariance_nonneg (q : ℕ) (r cutoff : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tikhonovVariance q r cutoff t := mul_nonneg ht (sq_nonneg _)

theorem tikhonovVariance_le_resolvent (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : tikhonovVariance q r cutoff t ≤ (q : ℝ) * (t + r)⁻¹ := by
  have hden := add_pos_of_nonneg_of_pos ht hr
  by_cases hcut : cutoff ≤ t
  · by_cases ht0 : t = 0
    · subst t; rw [tikhonovVariance, zero_mul]; positivity
    have htpos := lt_of_le_of_ne ht (Ne.symm ht0)
    let a := r / (t + r)
    have ha : 0 ≤ a := div_nonneg hr.le hden.le
    have ha1 : a ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hpow (k : ℕ) : a ^ k ≤ 1 := pow_le_one₀ ha ha1
    have hbern (k : ℕ) : 1 - a ^ k ≤ k * (1 - a) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hpow k)) (sub_nonneg.mpr ha1)]
    have hrat : 1 - a = t / (t + r) := by dsimp [a]; field_simp; ring
    have hH : (1 - a ^ q) ^ 2 ≤ q * (t / (t + r)) := by
      rw [← hrat]
      exact (show (1 - a ^ q) ^ 2 ≤ 1 - a ^ q by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hpow q)) (pow_nonneg ha q)]).trans (hbern q)
    unfold tikhonovVariance thresholdTikhonov iteratedTikhonovResponse
    simp only [hcut, ↓reduceIte]
    change t * ((1 - a ^ q) / t) ^ 2 ≤ _
    calc t * ((1 - a ^ q) / t) ^ 2 = (1 - a ^ q) ^ 2 / t := by field_simp
         _ ≤ (q * (t / (t+r))) / t := div_le_div_of_nonneg_right hH ht
         _ = q * (t+r)⁻¹ := by field_simp
  · simp only [tikhonovVariance, thresholdTikhonov, hcut, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- Matrix multiplier bound in the eigenbasis of the sample covariance. -/
theorem tikhonovVariance_matrix_le (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {S : Covariance p} (hS : S.PosSemidef) :
    cfc (tikhonovVariance q r cutoff) S ≤ (q : ℝ) • (regularizedPopulation S r)⁻¹ := by
  rw [← regularizedPopulation_inv_cfc S hS hr,
    ← cfc_const_mul _ _ _ (continuousOn_matrixSpectrum _ _)]
  apply (cfc_le_iff _ _ S (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)
    hS.isHermitian.isSelfAdjoint).mpr
  intro t ht
  exact tikhonovVariance_le_resolvent q hr cutoff (spectrum_nonneg_of_nonneg hS.nonneg ht)

/-- Clean variance on the comparison event, without commuting sample and population matrices. -/
theorem tikhonovVariance_clean_trace (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {D K S : Covariance p} (hD : D.PosSemidef) (hK : K.PosSemidef) (hS : S.PosSemidef)
    (hDK : D ≤ K) (hgood : (1 / 2 : ℝ) • regularizedPopulation K r ≤ regularizedPopulation S r) :
    (D * cfc (tikhonovVariance q r cutoff) S).trace ≤ (2 * q : ℝ) * effectiveDimension D r := by
  have hreg : regularizedPopulation D r ≤ regularizedPopulation K r := add_le_add_left hDK _
  have hinv := (inv_le_two_smul_inv (regularizedPopulation_posDef hK hr)
    (regularizedPopulation_posDef hS hr) hgood).trans
    (smul_le_smul_of_nonneg_left (matrix_inv_antitone_posDef
      (regularizedPopulation_posDef hD hr) (regularizedPopulation_posDef hK hr) hreg) (by norm_num))
  have hM := (tikhonovVariance_matrix_le q hr cutoff hS).trans
    (smul_le_smul_of_nonneg_left hinv (Nat.cast_nonneg q))
  simpa only [smul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    effectiveDimension, mul_comm (q : ℝ) 2] using trace_mul_mono_psd hD hM

theorem trace_matrixCFC {S : Covariance p} (hS : S.IsHermitian) (f : ℝ → ℝ) :
    (cfc f S).trace = ∑ i, f (hS.eigenvalues i) := by
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

/-- Every retained eigenvalue contributes at most q/r to the isotropic trace. -/
theorem tikhonovVariance_trace_le_count (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {S : Covariance p} (hS : S.PosSemidef) :
    (cfc (tikhonovVariance q r cutoff) S).trace ≤
      eigenvalueCountAt hS.isHermitian.eigenvalues cutoff * ((q : ℝ) / r) := by
  classical
  rw [trace_matrixCFC hS.isHermitian]
  let d := hS.isHermitian.eigenvalues
  have hb (i : Fin p) : tikhonovVariance q r cutoff (d i) ≤
      if cutoff ≤ d i then (q : ℝ) / r else 0 := by
    by_cases hi : cutoff ≤ d i
    · simpa only [hi, ↓reduceIte, div_eq_mul_inv] using
        (tikhonovVariance_le_resolvent q hr cutoff (hS.eigenvalues_nonneg i)).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ hr
            (by linarith [hS.eigenvalues_nonneg i] : r ≤ d i + r)) (Nat.cast_nonneg q))
    · simp [tikhonovVariance, thresholdTikhonov, hi]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans_eq ?_
  rw [← Finset.sum_filter]
  simp [eigenvalueCountAt, d]

/-- The trace of the full conditional variance multiplier on both comparison events.
The contribution from isotropic noise counts only the retained eigendirections. -/
theorem tikhonovVariance_observed_trace (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {D S : Covariance p} (hD : D.PosSemidef) (hS : S.PosSemidef) (c : ℝ≥0) (H : Finset (Fin p))
    (hgood : (1 / 2 : ℝ) • regularizedPopulation (observedCovariance D c) r ≤
      regularizedPopulation S r)
    (hweak : ‖tailMask H * S * tailMask H‖ < cutoff) :
    (observedCovariance D c * cfc (tikhonovVariance q r cutoff) S).trace ≤
      (2 * q : ℝ) * effectiveDimension D r + c * (H.card * ((q : ℝ) / r)) := by
  have hDK : D ≤ observedCovariance D c := by
    exact le_add_of_nonneg_right (Matrix.PosSemidef.one.smul c.val_nonneg).nonneg
  have hclean := tikhonovVariance_clean_trace q hr cutoff hD
    (observedCovariance_posSemidef_of_nonneg hD c) hS hDK hgood
  have hcount := eigenvalueCountAt_le_headCard_of_norm hS.isHermitian H hweak
  have ht := (tikhonovVariance_trace_le_count q hr cutoff hS).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (div_nonneg (Nat.cast_nonneg q) hr.le))
  simpa only [observedCovariance, isotropicCovariance, Matrix.add_mul, Matrix.trace_add,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] using
      (show (D * cfc (tikhonovVariance q r cutoff) S).trace +
          (c : ℝ) * (cfc (tikhonovVariance q r cutoff) S).trace ≤ _ from
        add_le_add hclean (mul_le_mul_of_nonneg_left ht c.val_nonneg))

/-- A uniform envelope for the complement of either comparison event. -/
theorem tikhonovVariance_trace_envelope (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {K S : Covariance p} (hK : K.PosSemidef) (hS : S.PosSemidef) :
    (K * cfc (tikhonovVariance q r cutoff) S).trace ≤ ((q : ℝ) / r) * K.trace := by
  have hM : cfc (tikhonovVariance q r cutoff) S ≤ ((q : ℝ) / r) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const ((q : ℝ)/r) S hS.isHermitian.isSelfAdjoint]
    apply (cfc_le_iff _ _ S (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)
      hS.isHermitian.isSelfAdjoint).mpr
    intro t ht
    have ht' := spectrum_nonneg_of_nonneg hS.nonneg ht
    simpa only [div_eq_mul_inv] using (tikhonovVariance_le_resolvent q hr cutoff ht').trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ hr (by linarith : r ≤ t + r)) (Nat.cast_nonneg q))
  simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] using
    trace_mul_mono_psd hK hM

/-- The coordinates with clean eigenvalues strictly greater than c.
Ties belong to the weak block. -/
noncomputable def strongCoordinates (d : Fin p → ℝ) (c : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun i => c < d i

theorem strongCoordinates_card_le (d : Fin p → ℝ) (c : ℝ) :
    (strongCoordinates d c).card ≤ eigenvalueCountAt d c := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩

/-- The variance trace is of the order of the clean eigenvalue count on the
intersection of the two good events. At zero noise only the regularized
comparison is needed. The scale comparison is the paper's scale regularity at c,r. -/
theorem tikhonovVariance_good_count (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (b : ℝ) {S : Covariance p} (hS : S.PosSemidef) {E L : ℝ}
    (hL : 0 ≤ L) (hEff : effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r)
    (hscale : 0 < c → c * (eigenvalueCountAt d c : ℝ) ≤ L * r * eigenvalueCountAt d r)
    (hgood : (1 / 2 : ℝ) • regularizedPopulation (observedCovariance (diagonal d) c) r ≤
      regularizedPopulation S r)
    (hweak : 0 < c → ‖tailMask (strongCoordinates d c) * S *
      tailMask (strongCoordinates d c)‖ < b * c) :
    (observedCovariance (diagonal d) c * cfc (tikhonovVariance q r (b*c)) S).trace ≤
      q * (2 * E + L) * eigenvalueCountAt d r := by
  have hD := posSemidef_diagonal_iff.mpr hd
  have hstr := mul_le_mul_of_nonneg_left hEff (by positivity : 0 ≤ (2 * q : ℝ))
  by_cases hc : c = 0
  · subst c
    simp only [observedCovariance, isotropicCovariance, NNReal.coe_zero,
      zero_smul, add_zero] at hgood ⊢
    have ht := tikhonovVariance_clean_trace q hr (b * 0) hD hD hS le_rfl hgood
    have hpos : 0 ≤ (q : ℝ) * L * (eigenvalueCountAt d r : ℝ) := by positivity
    exact (ht.trans hstr).trans (by linarith only [hpos])
  · have hcpos := (lt_of_le_of_ne (show 0 ≤ c by exact bot_le) (Ne.symm hc))
    have ht := tikhonovVariance_observed_trace q hr (b*c) hD hS c _ hgood (hweak hcpos)
    have hh := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (strongCoordinates_card_le
      d c)) c.val_nonneg).trans (hscale hcpos)
    have htail := mul_le_mul_of_nonneg_right hh (div_nonneg (Nat.cast_nonneg q) hr.le)
    have htail' : (c : ℝ) * ((strongCoordinates d c).card * ((q : ℝ)/r)) ≤
        L * r * eigenvalueCountAt d r * (q/r) := by
      rw [← mul_assoc]
      exact htail
    refine (ht.trans (add_le_add hstr htail')).trans_eq ?_
    field_simp

/-- The good-event count bound with a finite-sample remainder for exceptional
designs. The two bad-event probabilities enter additively. -/
theorem tikhonovVariance_expected_trace (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (b : ℝ) {E L : ℝ} (hL : 0 ≤ L)
    (hEff : effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r)
    (hscale : 0 < c → c * (eigenvalueCountAt d c : ℝ) ≤ L * r * eigenvalueCountAt d r)
    (ρ : Measure (Design n p)) [IsProbabilityMeasure ρ] :
    let K := observedCovariance (diagonal d) c
    let M := tailMask (strongCoordinates d c)
    (∫⁻ X, ENNReal.ofReal (K * cfc (tikhonovVariance q r (b*c)) (sampleCovariance X)).trace ∂ρ) ≤
      ENNReal.ofReal (q * (2*E + L) * eigenvalueCountAt d r) +
      ENNReal.ofReal ((q / r) * K.trace) *
        (ρ {X | 1/2 < ‖regularizedDeviation K r X‖} +
         ρ {X | 0 < c ∧ b*c ≤ ‖M * sampleCovariance X * M‖}) := by
  intro K M
  let bad₁ := {X : Design n p | 1/2 < ‖regularizedDeviation K r X‖}
  let bad₂ := {X : Design n p | 0 < c ∧ b*c ≤ ‖M * sampleCovariance X * M‖}
  let B := bad₁ ∪ bad₂
  let A := ENNReal.ofReal (q * (2*E + L) * eigenvalueCountAt d r)
  let U := ENNReal.ofReal ((q/r) * K.trace)
  have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) c
  have hB : MeasurableSet B := by
    apply MeasurableSet.union (measurableSet_lt measurable_const
      (continuous_regularizedDeviation K r).norm.measurable)
    by_cases hc : 0 < c
    · simp only [bad₂, hc, true_and]
      exact measurableSet_le measurable_const
        (((continuous_const.matrix_mul continuous_sampleCovariance).matrix_mul
          continuous_const).norm.measurable)
    · simp [bad₂, hc]
  calc
    _ ≤ ∫⁻ X, A + B.indicator (fun _ => U) X ∂ρ := by
      apply lintegral_mono
      intro X
      dsimp only
      by_cases hx : X ∈ B
      · rw [Set.indicator_of_mem hx]
        exact (ENNReal.ofReal_le_ofReal (tikhonovVariance_trace_envelope q hr _ hK
          (sampleCovariance_posSemidef X))).trans (le_add_self)
      · rw [Set.indicator_of_notMem hx, add_zero]
        have h₁ : ¬ (1 / 2 < ‖regularizedDeviation K r X‖) := fun h => hx (Or.inl h)
        have h₂ (hc : 0 < c) : ‖M * sampleCovariance X * M‖ < b*c :=
          lt_of_not_ge fun h => hx (Or.inr ⟨hc,h⟩)
        exact ENNReal.ofReal_le_ofReal (tikhonovVariance_good_count q d hd c hr b
          (sampleCovariance_posSemidef X) hL hEff hscale
          (regularizedSample_sandwich_half X hK hr (le_of_not_gt h₁)).1 h₂)
    _ = A + U * ρ B := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const hB]
    _ ≤ _ := by
      gcongr
      exact measure_union_le bad₁ bad₂

end Papers.arxiv_2612_42617
