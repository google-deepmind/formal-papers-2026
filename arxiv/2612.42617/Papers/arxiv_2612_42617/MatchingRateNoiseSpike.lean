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

public import Papers.arxiv_2612_42617.FiniteRankConditions
public import Papers.arxiv_2612_42617.InstanceWindowVariance

/-! # A measurement variance spike in the flat Gaussian model -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped Topology ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

private theorem flat_matchingRate_le (n : ℕ) {B : ℝ≥0} (hB : 0 < B) :
    classMatchingRate n ({fun _ : Fin n => (1 : ℝ)}) B 1 1 1 ≤ ENNReal.ofReal (2 / B) := by
  let d := fun _ : Fin n => (1 : ℝ)
  have hb : 0 < (B : ℝ) := hB
  have hs : classStructuredRate n {d} B 1 1 1 ≤ 1 / B := by
    unfold classStructuredRate
    apply csSup_le
    · exact ⟨_, d, rfl, 1, zero_lt_one, rfl⟩
    rintro v ⟨e, he, t, ht, rfl⟩
    obtain rfl : e = d := he
    by_cases ht' : t ≤ 1
    · apply (min_le_left _ _).trans
      simp only [one_pow, one_mul, show (1:ℝ)+1 = (2:ℕ) by norm_num, Real.rpow_natCast]
      apply (div_le_div_iff₀ (by positivity) hb).2
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht' (n := 2)) hb.le]
    · apply (min_le_right _ _).trans
      simp [d, ht', hb.le]
  have hp : sourcePerturbationRate d B 1 1 ≤ 1 / B := by
    simp only [sourcePerturbationRate, one_pow, one_mul]
    rw [← Real.coe_toNNReal (1 / (B : ℝ)) (div_nonneg zero_le_one hb.le)]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i _
    apply Real.toNNReal_mono
    simp only [d, Real.one_rpow, mul_one]
    apply (div_le_div_iff₀ (by positivity) hb).2
    nlinarith [sq_nonneg (B:ℝ)]
  apply iSup_le
  intro e
  apply iSup_le
  intro he
  obtain rfl : e = d := he
  exact ENNReal.ofReal_le_ofReal ((add_le_add hs hp).trans_eq
    (by ring))
private theorem unitRows_openPos (n p : ℕ) :
    (gaussianRows n (1 : Covariance p)).IsOpenPosMeasure := by
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    ⟨fun U hU he hzero => hU.measure_ne_zero volume he
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)⟩
  have hstd : (stdGaussian (EuclideanSpace ℝ (Fin p))).IsOpenPosMeasure := by
    rw [← map_pi_eq_stdGaussian]
    exact (show Continuous (WithLp.toLp 2 (V := Fin p → ℝ)) by fun_prop).isOpenPosMeasure_map
      (fun x => ⟨x.ofLp, rfl⟩)
  simp only [gaussianRows, multivariateGaussian_zero_one]
  let _ (i : Fin n) : (stdGaussian (EuclideanSpace ℝ (Fin p))).IsOpenPosMeasure := hstd
  exact Measure.pi.isOpenPosMeasure _

private noncomputable def windowCount {n : ℕ} (a h : ℝ) (X : Design n n) : ℝ :=
  (cfc ((Icc a h).indicator (fun _ => (1 : ℝ))) (sampleCovariance X)).trace

/-- At any fixed positive sample size, every sufficiently high finite threshold
has a bounded window with a strictly positive expected standard Wishart count. -/
private theorem flat_window_pos {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∃ h > a, 0 < ∫ X : Design n n, windowCount a h X ∂gaussianRows n 1 := by
  classical
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let scale := Real.sqrt ((n : ℝ) * (a+1))
  let Z : Design n n := fun i => WithLp.toLp 2 ((scale • (1 : Covariance n)) i)
  have hS : sampleCovariance Z = (a+1) • (1 : Covariance n) := by
    have hz : designMatrix Z = scale • (1 : Covariance n) := rfl
    rw [sampleCovariance, hz, transpose_smul, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul]
    congr 1
    dsimp [scale]
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * (a+1))]
    field_simp
  let h := (n : ℝ) * (a+1) + 1
  have hna : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨h, by dsimp [h]; nlinarith [mul_le_mul_of_nonneg_right hna ha.le], ?_⟩
  let U := {X : Design n n | (sampleCovariance X).trace ∈ Ioo ((n : ℝ)*a) h}
  have hU : IsOpen U := isOpen_Ioo.preimage (by
    unfold Matrix.trace
    fun_prop)
  have hZU : Z ∈ U := by
    change _ < (sampleCovariance Z).trace ∧ (sampleCovariance Z).trace < _
    rw [hS, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    dsimp [h]; constructor <;> nlinarith
  let := unitRows_openPos n n
  have hnneg (X : Design n n) : 0 ≤ windowCount a h X := by
    rw [windowCount, trace_matrixCFC (sampleCovariance_posSemidef X).isHermitian]
    exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hInt : Integrable (windowCount (n := n) a h) (gaussianRows n 1) :=
    integrable_finsetSum Finset.univ (fun i _ => integrable_coordinateWindowMass
      continuous_sampleCovariance.measurable (fun X =>
        (sampleCovariance_posSemidef X).isHermitian) i
      (show MeasurableSet (Icc a h) from measurableSet_Icc))
  apply (integral_pos_iff_support_of_nonneg hnneg hInt).2
  apply lt_of_lt_of_le (hU.measure_pos _ ⟨Z, hZU⟩) (measure_mono ?_)
  intro X hX
  have hx : (n : ℝ)*a < (sampleCovariance X).trace ∧ (sampleCovariance X).trace < h := hX
  let d := (sampleCovariance_posSemidef X).isHermitian.eigenvalues
  have hd (i) : 0 ≤ d i := (sampleCovariance_posSemidef X).eigenvalues_nonneg i
  rw [(sampleCovariance_posSemidef X).isHermitian.trace_eq_sum_eigenvalues] at hx
  change (n : ℝ)*a < ∑ i, d i ∧ ∑ i, d i < h at hx
  obtain ⟨i, hi⟩ : ∃ i, a < d i := by
    by_contra! hf
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    linarith [hx.1]
  have hi' : d i ≤ h := (Finset.single_le_sum (f := d) (fun j _ =>
    hd j) (Finset.mem_univ i)).trans hx.2.le
  change windowCount a h X ≠ 0
  rw [windowCount, trace_matrixCFC (sampleCovariance_posSemidef X).isHermitian]
  apply ne_of_gt
  apply Finset.sum_pos' (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  exact ⟨i, Finset.mem_univ _, by
    rw [indicator_of_mem (show d i ∈ Icc a h from ⟨hi.le, hi'⟩)]; norm_num⟩

private theorem flat_diagonal (n : ℕ) (s : ℝ) :
    diagonal (fun _ : Fin n => s) = s • (1 : Covariance n) := by
  rw [← diagonal_one, ← diagonal_smul]
  congr 1
  funext i
  simp

private theorem flat_window_rescale {n : ℕ} {s : ℝ} (hs : 0 < s) (a h : ℝ) :
    (∫ X : Design n n, (cfc ((Icc a h).indicator (fun _ => (1 : ℝ)))
      (s⁻¹ • sampleCovariance X)).trace ∂gaussianRows n (diagonal fun _ => s)) =
      ∫ X : Design n n, windowCount a h X ∂gaussianRows n 1 := by
  let T : Covariance n := Real.sqrt s • 1
  have hT (S : Covariance n) : T * S * Tᵀ = s • S := by
    simp [T, smul_smul, ← sq, Real.sq_sqrt hs.le]
  have hdiag := flat_diagonal n s
  have hmap := gaussianRows_map_transformRows n T (Matrix.PosSemidef.one (n := Fin n) (R := ℝ))
  rw [hT, ← hdiag] at hmap
  have hmeas : Measurable (fun X : Design n n => (cfc ((Icc a h).indicator (fun _ => (1 : ℝ)))
      (s⁻¹ • sampleCovariance X)).trace) := by
    have hF := measurable_matrixSpectralFilter
      (continuous_sampleCovariance.measurable.const_smul s⁻¹)
      (fun X : Design n n => ((sampleCovariance_posSemidef X).smul
        (inv_nonneg.mpr hs.le)).isHermitian)
      (measurable_const.indicator measurableSet_Icc :
        Measurable ((Icc a h).indicator (fun _ => (1 : ℝ))))
    unfold Matrix.trace Matrix.diag
    fun_prop
  rw [← hmap, integral_map (continuous_transformRows T).measurable.aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [sampleCovariance_transformRows, hT, inv_smul_smul₀ hs.ne', windowCount]

/-- Even at zero signal, the order-one estimator retains positive variance
uniformly over arbitrarily high measurement variance, at each fixed sample size. -/
theorem flat_noiseSpike_risk_floor {n : ℕ} (hn : 0 < n) {A b : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ≥0, 1 ≤ B →
      ENNReal.ofReal K ≤ worstLearningRisk (n := n) {fun _ : Fin n => (1 : ℝ)} 1 1 B 1
        (spectralEstimator (thresholdTikhonov 1 (A*B) (b*B))) := by
  let a := max A b
  have ha : 0 < a := hA.trans_le (le_max_left ..)
  obtain ⟨h, hh, hmass⟩ := flat_window_pos hn ha
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos := ha.trans hh
  refine ⟨1 / (16 * n * h) * _, mul_pos (by positivity) hmass, ?_⟩
  intro B hB
  have hB' : 0 < (B : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hB)
  let s := 1 + (B : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let f := thresholdTikhonov 1 (A*B) (b*B)
  have hresp (u : ℝ) (hu : u ∈ Icc a h) : 1/4 ≤ |filterResponse f (s*u)| := by
    have hu' := ha.trans_le hu.1
    have hAu := (le_max_left A b).trans hu.1
    have hbu := (le_max_right A b).trans hu.1
    have hreg : A*B ≤ s*u := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hAu hB'.le]
    have hcut : b*B ≤ s*u := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hbu hB'.le]
    rw [filterResponse, thresholdTikhonov_response _ (mul_pos hA hB') _ _, ite_eq_left hcut,
      iteratedTikhonovResponse, pow_one]
    apply le_trans _ (le_abs_self _)
    have hden : 0 < s*u+A*B := by positivity
    have hfrac : A*B/(s*u+A*B) ≤ 1/2 := (div_le_iff₀ hden).2 (by linarith)
    linarith
  have hv := gaussian_window_variance_lower (p := n) hn hs (s := fun _ => s)
    (fun _ => le_rfl) ha hh (v := 1) zero_le_one hresp
  rw [flat_window_rescale hs] at hv
  let D := (1 : Covariance n)
  have hD : D.PosSemidef := Matrix.PosSemidef.one
  have hQ : observedCovariance D B = diagonal fun _ => s := by
    rw [observedCovariance, isotropicCovariance, ← one_smul ℝ D, ← add_smul]
    exact (flat_diagonal n s).symm
  have hsrc : InOrientedSourceBall {fun _ : Fin n => (1:ℝ)} 1 1 D 0 := by
    simpa [D] using diagonal_inOrientedSourceBall (Set.mem_singleton (fun _ : Fin n => (1:ℝ)))
      (fun _ => zero_le_one) 1 (R := 1) 0 (by simp)
  have hadm := gaussianLatentLaw_admissible n D B 1
  apply le_trans _ (modelLearningRisk_le_worstLearningRisk hsrc hadm (spectralEstimator f))
  rw [modelLearningRisk_of_pos _ _ (show 0 < B from hB'), spectralLearningRisk hD
    (show 0 < B from hB') hadm _ (measurable_thresholdTikhonov ..)]
  simpa [hQ, spectralRiskAtDesign, spectralBias, predictiveCoefficient, measurementLoss,
    quadraticLoss, f] using hv

private theorem flat_crossover {n : ℕ} (hn : 0 < n) :
    cleanCrossoverScale n {fun _ : Fin n => (1 : ℝ)} 1 1 1 = 1 := by
  let d := fun _ : Fin n => (1 : ℝ)
  have hcount : classEigenvalueCount {d} 1 = n := by
    simp [classEigenvalueCount, eigenvalueCountAt, d]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hscale : ((1:ℝ) / 1^2 * classEigenvalueCount {d} 1 / n)^((1:ℝ)⁻¹) = 1 := by
    simp [hcount, hn']
  exact (finiteRank_cleanCrossoverScale (D := 1) zero_lt_one zero_lt_one zero_lt_one zero_lt_one hn
    (Set.singleton_nonempty d)
      (by intro e he i; obtain rfl : e = d := he; exact Or.inr ⟨le_rfl, le_rfl⟩)
    (hcount.symm ▸ hn) hscale.le).trans hscale

/-- For each proposed common starting index and rate constant there is an
admissible sequence, with p = n and fixed model constants, on which the printed
estimator inequality fails at a later index. The crossover is its actual
definition at every index. The iteration order is one and smoothness is one. -/
theorem no_uniform_start_thresholdTikhonov_matching_rate {A b : ℝ} (hA : 0 < A)
    (M : ℝ) (hM : 0 < M) (n₀ : ℕ) :
    ∃ (spectra : (n : ℕ) → Set (Fin n → ℝ)) (c : ℕ → ℝ≥0) (N : ℕ), n₀ ≤ N ∧
      MatchingRateConditions spectra c (fun n => cleanCrossoverScale n (spectra n) 1 1 1)
        1 1 1 1 1 1 1 (1/2) ∧
      Antitone c ∧
      (∀ n, HasEffectiveDimensionBound (spectra n) 1 1 ∧ HasScaleRegularity (spectra n) 1 1 ∧
        HasWeakDirectionBound n (spectra n) (c n) 1 1 1 (1/2)) ∧
      let t := cleanCrossoverScale N (spectra N) 1 1 1
      let fit := spectralEstimator (thresholdTikhonov 1 (A * max t (c N : ℝ)) (b*c N))
      ENNReal.ofReal M * classMatchingRate N (spectra N) (c N) 1 1 1 <
        worstLearningRisk (n := N) (spectra N) 1 1 (c N) 1 fit := by
  classical
  let N := n₀ + 1
  have hN : 0 < N := Nat.succ_pos _
  obtain ⟨K, hK, hfloor⟩ := flat_noiseSpike_risk_floor (b := b) hN hA
  let B : ℝ≥0 := ⟨1 + 2*M/K, by positivity⟩
  have hB : 1 ≤ B := by change (1 : ℝ) ≤ 1+2*M/K; exact le_add_of_nonneg_right (by positivity)
  let c (n : ℕ) : ℝ≥0 := if n ≤ N then B else 0
  let d (n : ℕ) (i : Fin n) : ℝ := if i.val = 0 then 1 else 0
  let spectra (n : ℕ) : Set (Fin n → ℝ) := {if n = N then fun _ => 1 else d n}
  have hgap (n) (e) (he : e ∈ spectra n) (i) : e i = 0 ∨ 1 ≤ e i ∧ e i ≤ 1 := by
    have heq : e = (if n = N then fun _ => 1 else d n) := he
    rw [heq]
    by_cases hn : n = N <;> by_cases hi : i.val = 0 <;> simp [hn, d, hi]
  refine ⟨spectra, c, N, Nat.le_succ _, ?_, ?_, ?_, ?_⟩
  · apply finiteRank_matchingRateConditions (a := 1) (K := 1) zero_lt_one zero_le_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [(Nat.cast_pos.mpr hn : (0:ℝ) < n).ne']
    · apply Tendsto.congr' _ (tendsto_const_nhds (x := (0:ℝ)))
      filter_upwards [eventually_gt_atTop N] with n hn
      simp [c, hn.not_ge]
    · exact .of_forall fun n => Set.singleton_nonempty _
    · filter_upwards [eventually_gt_atTop N] with n hn e he
      have heq : e = d n := by simpa [spectra, hn.ne'] using he
      rw [heq]
      let i₀ : Fin n := ⟨0, hN.trans hn⟩
      refine ⟨fun i => ?_, ⟨i₀, by simp [d, i₀]⟩, ?_⟩
      · by_cases h : i.val = 0 <;> simp [d, h]
      · apply (Finset.card_le_card (t := {i₀}) ?_).trans (by simp)
        intro i hi
        have hi' : 0 < d n i := (Finset.mem_filter.mp hi).2
        by_cases h : i.val = 0
        · exact Finset.mem_singleton.mpr (Fin.ext h)
        · simp [d, h] at hi'
  · intro m n hmn
    by_cases hn : n ≤ N
    · simp [c, hn, hmn.trans hn]
    · simp [c, hn]
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro e he r hr hr'
      simpa only [one_mul] using finiteRank_effectiveDimension zero_lt_one (hgap n e he) hr hr'
    · intro e he s r hs hsr hr
      rw [finiteRank_eigenvalueCountAt (hgap n e he) hs (hsr.trans hr),
        finiteRank_eigenvalueCountAt (hgap n e he) (hs.trans_le hsr) hr, one_mul]
      exact mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg _)
    · intro e he _
      by_cases hn : n ≤ N
      · have hall (i : Fin n) : e i ≤ (c n : ℝ) := by
          simp only [c, ite_eq_left hn]
          exact ((hgap n e he i).elim (fun h => h.le.trans zero_le_one) And.right).trans hB
        simp only [Finset.filter_true_of_mem (fun i _ => hall i),
          Finset.card_univ, Fintype.card_fin]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · have hn' : N < n := Nat.lt_of_not_ge hn
        let i₀ : Fin n := ⟨0, hN.trans hn'⟩
        have heq : e = d n := by simpa [spectra, hn'.ne'] using he
        have hset : (Finset.univ.filter fun i => e i ≤ (c n : ℝ)) = Finset.univ.erase i₀ := by
          ext i
          by_cases hi : i = i₀
          · subst i; simp [heq, c, hn, d, i₀]
          · have hi' : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
            simp [heq, c, hn, d, hi', hi]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
  · dsimp only
    simp only [spectra, c, ite_true, le_refl, flat_crossover hN,
      max_eq_right (show (1:ℝ) ≤ B from hB)]
    apply lt_of_lt_of_le _ (hfloor B hB)
    apply lt_of_le_of_lt (mul_le_mul_right (flat_matchingRate_le N (zero_lt_one.trans_le hB)) _)
    rw [← ENNReal.ofReal_mul hM.le]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hbpos : 0 < (B : ℝ) := zero_lt_one.trans_le (show (1:ℝ) ≤ B from hB)
    rw [← mul_div_assoc, div_lt_iff₀ hbpos]
    change M*2 < K*(1+2*M/K)
    field_simp
    nlinarith

end Papers.arxiv_2612_42617
