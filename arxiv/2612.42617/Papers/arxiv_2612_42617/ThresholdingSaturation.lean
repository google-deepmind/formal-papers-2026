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

public import Papers.arxiv_2612_42617.PolynomialPrecisionPhase
public import Papers.arxiv_2612_42617.UnthresholdedPolynomial
public import Papers.arxiv_2612_42617.GoodEventVariance
public import Papers.arxiv_2612_42617.PolynomialInstanceProfile
public import Papers.arxiv_2612_42617.ExponentialInstanceProfile

/-! # Thresholding and saturation of the measurement contribution -/

@[expose] public section

open Filter Matrix Asymptotics
open scoped NNReal ENNReal Topology MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- The first unthresholded iteration has exactly the ridge response, including at zero. -/
theorem iteratedTikhonov_ridge {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    iteratedTikhonovResponse 1 r t = t/(t+r) := by
  have htr := add_pos_of_nonneg_of_pos ht hr
  rw [iteratedTikhonovResponse, pow_one]
  field_simp
  ring

/-- In the absence of measurement noise, all nonnegative modes are retained. -/
theorem noiseless_tikhonov_response (q : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (b : ℝ) :
    t * thresholdTikhonov q r (b*0) t = iteratedTikhonovResponse q r t := by
  rw [mul_zero, thresholdTikhonov_response q hr, ite_eq_left ht]

/-- Cutting off an empirical eigenvalue eliminates its variance contribution.
The multiplier at the threshold is unchanged. -/
theorem tikhonovVariance_cutoff (q : ℕ) (r cutoff : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tikhonovVariance q r cutoff t =
      if cutoff ≤ t then tikhonovVariance q r 0 t else 0 := by
  by_cases h : cutoff ≤ t <;> simp [tikhonovVariance, thresholdTikhonov, h, ht]

/-- Holding the sample covariance and tuning fixed, increasing the cutoff
can only reduce the variance trace, even when K and S do not commute. -/
theorem tikhonovVariance_trace_antitone {p : ℕ} (q : ℕ) (r : ℝ)
    {K S : Covariance p} (hK : K.PosSemidef) (hS : S.PosSemidef) :
    Antitone (fun b : ℝ => (K * cfc (tikhonovVariance q r b) S).trace) := by
  intro a b hab
  apply trace_mul_mono_psd hK
  apply (cfc_le_iff _ _ S (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)
    hS.isHermitian.isSelfAdjoint).mpr
  intro t ht
  have ht₀ := spectrum_nonneg_of_nonneg hS.nonneg ht
  rw [tikhonovVariance_cutoff q r b ht₀]
  split
  · rename_i h
    rw [tikhonovVariance_cutoff q r a ht₀, ite_eq_left (hab.trans h)]
  · exact tikhonovVariance_nonneg _ _ _ ht₀

/-- Removing the cutoff produces a smaller power of the measurement variance
in the lower bound of Proposition 5.2, even at the saturation point. -/
theorem unthresholded_exponent_gap {ν : ℝ} (hν : 0 < ν) :
    0 < 2*ν/(ν+2) ∧ 2*ν/(ν+2) < min ν 2 := by
  have hden : 0 < ν+2 := by positivity
  refine ⟨by positivity, lt_min ((div_lt_iff₀ hden).mpr ?_) ((div_lt_iff₀ hden).mpr ?_)⟩
  · nlinarith [sq_pos_of_pos hν]
  · linarith

/-- For a vanishing nonnegative variance, increasing a positive exponent
strictly reduces its contribution in the little o sense. -/
theorem noise_power_littleO {c : ℕ → ℝ≥0} (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    {s r : ℝ} (hr : 0 < r) (hrs : r < s) :
    (fun n => (c n : ℝ)^s) =o[atTop] (fun n => (c n : ℝ)^r) := by
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [(hc.rpow_const_nhds_zero (sub_pos.mpr hrs)).eventually_le_const hε] with n hn
  have hn₀ : 0 ≤ (c n : ℝ) := (c n).val_nonneg
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn₀ _), Real.norm_of_nonneg (Real.rpow_nonneg hn₀ _)]
  rcases hn₀.eq_or_lt with he | he
  · rw [← he, Real.zero_rpow (hr.trans hrs).ne', Real.zero_rpow hr.ne', mul_zero]
  · rw [show s = (s-r)+r by ring, Real.rpow_add he]
    exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn₀ _)

/-- When the clean term is little o of the penalty in Proposition 5.2,
even the best deterministic positive tuning for each fixed covariance has
worst risk exceeding every fixed multiple of the minimax risk, eventually.
The sample size threshold is uniform over the allowed spectra and orientations. -/
theorem polynomial_unthresholded_rate_gap (k : ℕ) (σsq : ℝ≥0)
    {a L U R ν φlo φhi : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hlo : 0 < φlo) (hhi : 0 ≤ φhi)
    {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)} {c : ℕ → ℝ≥0}
    (hm : PolynomialModel S c a L U φlo φhi)
    (hgap : (fun n : ℕ => (n : ℝ)^(-(a*ν/(a*ν+1)))) =o[atTop]
      (fun n => (c n : ℝ)^(2*ν/(ν+2)))) :
    ∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, ∀ d : Fin (p n) → ℝ, HasPolynomialSpectrum d a L U →
      ∀ V : Covariance (p n), V * Vᵀ = 1 →
      ENNReal.ofReal C * minimaxLearningRisk n (S n) ν R (c n) σsq <
        ⨅ (r : ℝ) (_ : 0 < r), fixedCovarianceWorstRisk (n := n) d V ν R (c n) σsq
          (spectralEstimator (thresholdTikhonov (k+1) r 0)) := by
  obtain ⟨m,hpos,hlo'⟩ :=
    polynomial_unthresholded_tikhonov_lower k σsq ha hL hLU hR hν hσ hlo hhi
  obtain ⟨_,M,_,hM,hup⟩ := polynomial_minimax_rate σsq ha hL hLU hR hν hσ hlo hhi
  obtain ⟨hr,hrs⟩ := unthresholded_exponent_gap (zero_lt_one.trans_le hν)
  have hsmall := hgap.add (noise_power_littleO hm.vanishing hr hrs)
  intro C hC
  filter_upwards [hlo' c hm.aspect hm.vanishing, hup S c hm,
    hsmall.bound (show 0 < m/(C*M) by positivity), eventually_gt_atTop (0 : ℕ)]
    with n hb hu he hn d hd V hV
  refine lt_of_lt_of_le ?_ (hb d hd V hV)
  refine lt_of_le_of_lt (mul_le_mul_right hu.2 (ENNReal.ofReal C)) ?_
  have hn₀ : 0 < (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at he
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*M)) ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : C*M ≠ 0)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (by positivity)) hpos

/-- All three measurement profiles agree above the critical smoothness.
The minimax profile also has this value at the critical smoothness itself. -/
theorem measurement_saturation {ν : ℝ} (hν : 2 < ν) (c : ℝ) :
    c ^ min ν 2 = c^2 ∧ c ^ min (2 : ℝ) 2 = c^2 ∧
    polynomialInstanceNoiseProfile ν c = c^2 ∧
    exponentialInstanceNoiseProfile ν c = c^2 := by
  simp [min_eq_right hν.le, polynomialInstanceNoiseProfile,
    exponentialInstanceNoiseProfile, not_lt_of_ge hν.le, hν.ne']

/-- At smoothness two the spectral instance penalties have different
logarithmic corrections. Both exceed the quadratic term by diverging factors
as the variance tends to zero from above. -/
theorem critical_instance_factors :
    Tendsto (fun c : ℝ => polynomialInstanceNoiseProfile 2 c / c^2) (𝓝[>] 0) atTop ∧
    Tendsto (fun c : ℝ => exponentialInstanceNoiseProfile 2 c / c^2) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun c : ℝ => Real.log (1/c)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  constructor
  · apply (tendsto_atTop_add_const_left _ 1 hlog).congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : 0 < c := hc
    simp only [polynomialInstanceNoiseProfile, lt_self_iff_false, ↓reduceIte]
    field_simp
  · apply (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ (Real.exp 1+1) hlog)).congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : 0 < c := hc
    simp only [Function.comp_def, exponentialInstanceNoiseProfile, lt_self_iff_false, ↓reduceIte]
    field_simp

/-- Below two, the quadratic term is of strictly smaller order for all three
profiles, including the exponential instance penalty divided by a logarithm. -/
theorem below_saturation_limits {ν : ℝ} (_hν : 1 < ν) (hν₂ : ν < 2) :
    Tendsto (fun c : ℝ => c^2 / c ^ min ν 2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun c : ℝ => c^2 / polynomialInstanceNoiseProfile ν c) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun c : ℝ => c^2 / exponentialInstanceNoiseProfile ν c) (𝓝[>] 0) (𝓝 0) := by
  have hr := sub_pos.mpr hν₂
  have hp : Tendsto (fun c : ℝ => c^(2-ν)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hr
  have hratio : Tendsto (fun c : ℝ => c^2 / c^ν) (𝓝[>] 0) (𝓝 0) := by
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [Real.rpow_sub (show 0 < c from hc), Real.rpow_two]
  refine ⟨by simpa only [min_eq_left hν₂.le] using hratio, ?_, ?_⟩
  · simpa only [polynomialInstanceNoiseProfile, ite_eq_left hν₂] using hratio
  · have h := hratio.sub (tendsto_log_mul_rpow_nhdsGT_zero hr)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [exponentialInstanceNoiseProfile, ite_eq_left hν₂,
      Real.rpow_sub (show 0 < c from hc), Real.rpow_two, one_div, Real.log_inv, div_div_eq_mul_div]
    ring

/-- Power law variances for which the clean rate is attainable and the bound
in Proposition 5.2 already rules out unthresholded iterated Tikhonov. -/
theorem polynomial_thresholding_interval {a ν : ℝ} (ha : 1 < a) (hν : 1 ≤ ν) :
    let α := a*ν/(a*ν+1)
    let r := 2*ν/(ν+2)
    0 < α/min ν 2 ∧ α/min ν 2 < α/r := by
  intro α r
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans_le hν
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨hr,hrs⟩ := unthresholded_exponent_gap hν₀
  exact ⟨by positivity, div_lt_div_of_pos_left hα hr hrs⟩

/-- A strict inequality at the upper end is essential to this inference.
The lower end includes equality. -/
theorem polynomial_thresholding_separation (k : ℕ) (σsq : ℝ≥0)
    {a L U R ν φlo φhi γ : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hlo : 0 < φlo) (hhi : 0 ≤ φhi)
    {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)} {c : ℕ → ℝ≥0}
    (hm : PolynomialModel S c a L U φlo φhi)
    (hc : (fun n => (c n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)^(-γ)))
    (hl : (a*ν/(a*ν+1))/min ν 2 ≤ γ)
    (hu : γ < (a*ν/(a*ν+1))/(2*ν/(ν+2))) :
    RetainsPowerRate (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) (a*ν/(a*ν+1)) ∧
    ∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, ∀ d : Fin (p n) → ℝ, HasPolynomialSpectrum d a L U →
      ∀ V : Covariance (p n), V * Vᵀ = 1 →
      ENNReal.ofReal C * minimaxLearningRisk n (S n) ν R (c n) σsq <
        ⨅ (r : ℝ) (_ : 0 < r), fixedCovarianceWorstRisk (n := n) d V ν R (c n) σsq
          (spectralEstimator (thresholdTikhonov (k+1) r 0)) := by
  let α := a*ν/(a*ν+1)
  let r := 2*ν/(ν+2)
  have hγ := (polynomial_thresholding_interval ha hν).1.trans_le hl
  have hr := (unthresholded_exponent_gap (zero_lt_one.trans_le hν)).1
  have hgap : 0 < α - γ*r := sub_pos.mpr ((lt_div_iff₀ hr).mp hu)
  refine ⟨(polynomial_precision_phase ha hL hLU hν hR hσ hlo hhi
    hm.aspect hm.nonempty hm.spectra hγ.le hc).1.mpr hl, ?_⟩
  apply polynomial_unthresholded_rate_gap k σsq ha hL hLU hR hν hσ hlo hhi hm
  have hpow := Asymptotics.IsTheta.rpow (r := r)
    (Eventually.of_forall fun n => show 0 ≤ (c n : ℝ) from (c n).val_nonneg)
    (Eventually.of_forall fun n : ℕ => Real.rpow_nonneg (Nat.cast_nonneg n) (-γ)) hc
  apply IsLittleO.trans_isBigO _ hpow.isBigO_symm
  have ht := (tendsto_rpow_neg_atTop hgap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [ht.eventually_le_const hε, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  change (n : ℝ)^(-(α - γ*r)) ≤ ε at h
  rw [show -(α - γ*r) = -α-(-γ*r) by ring, Real.rpow_sub hn₀,
    div_le_iff₀ (by positivity)] at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul hn₀.le]
  exact h

/-- The boundary logarithms cost less than any positive power of inverse
variance. Thus the critical polynomial exponent is two in both families. -/
theorem critical_instance_subpower {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun c : ℝ => polynomialInstanceNoiseProfile 2 c / c^(2-ε)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun c : ℝ => exponentialInstanceNoiseProfile 2 c / c^(2-ε)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun c : ℝ => c^ε) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hε
  have hx (c : ℝ) (hc : 0 < c) (z : ℝ) : c^2*z / c^(2-ε) = z*c^ε := by
    rw [Real.rpow_sub hc, Real.rpow_two]
    field_simp
  have hlim (A : ℝ) : Tendsto (fun c : ℝ => (A + Real.log (1/c))*c^ε) (𝓝[>] 0) (𝓝 0) := by
    have h := (hp.const_mul A).sub (tendsto_log_mul_rpow_nhdsGT_zero hε)
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards with c
    simp only [one_div, Real.log_inv]
    ring
  constructor
  · apply (hlim 1).congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    simp only [polynomialInstanceNoiseProfile, lt_self_iff_false, ↓reduceIte]
    exact (hx c hc _).symm
  · have haux : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with c h₁ h₂
      exact ⟨h₁,le_of_lt h₂⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim (Real.exp 1+1)) ?_ ?_
    · filter_upwards [haux] with c hc
      exact div_nonneg (exponentialInstanceNoiseProfile_bounds (by norm_num : (1:ℝ) < 2)
        hc.1.le hc.2).1 (Real.rpow_nonneg hc.1.le _)
    · filter_upwards [haux] with c hc
      simp only [exponentialInstanceNoiseProfile, lt_self_iff_false, ↓reduceIte]
      rw [hx c hc.1]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hc.1.le _)
      exact Real.log_le_self (by have := Real.log_nonneg ((one_le_div hc.1).mpr hc.2); positivity)

end Papers.arxiv_2612_42617
