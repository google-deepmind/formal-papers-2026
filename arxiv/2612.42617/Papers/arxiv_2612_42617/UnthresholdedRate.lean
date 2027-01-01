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

public import Papers.arxiv_2612_42617.PolynomialMinimax

/-! # Balancing the bias and variance of unthresholded iterated Tikhonov

The polynomial clean lower bound applies to every measurable fit. Above that
rate the critical tuning is `c ^ (2/(ν+2))`. Variance controls smaller tunings;
one source coordinate at the critical scale controls every larger tuning.
-/

@[expose] public section

open Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- The clean term in the polynomial minimax rate is a lower bound for every
measurable estimator, uniformly over individual polynomial spectra. -/
theorem polynomial_singleton_clean_lower (σsq : ℝ≥0) {a L U R ν φlo φhi : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hlo : 0 < φlo) (hhi : 0 ≤ φhi) :
    ∃ m : ℝ, 0 < m ∧ ∀ {p : ℕ → ℕ} (c : ℕ → ℝ≥0),
      (∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ d : Fin (p n) → ℝ, HasPolynomialSpectrum d a L U →
        ENNReal.ofReal (m*(n:ℝ)^(-(a*ν/(a*ν+1)))) ≤
          minimaxLearningRisk n {d} ν R (c n) σsq := by
  classical
  obtain ⟨m, M, hm, _, hbound⟩ := polynomial_minimax_rate σsq ha hL hLU hR hν hσ hlo hhi
  refine ⟨m, hm, ?_⟩
  intro p c hasp hc
  let good (n : ℕ) (d : Fin (p n) → ℝ) := ENNReal.ofReal (m*(n:ℝ)^(-(a*ν/(a*ν+1)))) ≤
    minimaxLearningRisk n {d} ν R (c n) σsq
  let bad (n : ℕ) := ∃ d : Fin (p n) → ℝ, HasPolynomialSpectrum d a L U ∧ ¬good n d
  let d (n : ℕ) : Fin (p n) → ℝ := if h : bad n then h.choose else
    fun i => L * ((i.val+1 : ℕ) : ℝ)^(-a)
  have hd (n : ℕ) : HasPolynomialSpectrum (d n) a L U := by
    dsimp only [d]
    split_ifs with h
    · exact h.choose_spec.1
    · intro i
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right hLU (by positivity)⟩
  have hmodel : PolynomialModel (fun n => {d n}) c a L U φlo φhi :=
    ⟨hasp, hc, .of_forall fun n => Set.singleton_nonempty _,
      .of_forall fun n => by simpa using hd n⟩
  filter_upwards [hbound _ c hmodel] with n hn
  have hgood : good n (d n) := by
    unfold good
    rw [ENNReal.ofReal_mul hm.le]
    exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (Real.rpow_nonneg (c n).val_nonneg _))) _).trans hn.1
  intro v hv
  by_contra h
  have hb : bad n := ⟨v,hv,h⟩
  exact hb.choose_spec.2 (by simpa only [d, dite_eq_left hb] using hgood)

/-- In the large-tuning case the coordinate bias at a resolved eigenvalue is
at least a constant times the critical scale raised to the source smoothness. -/
private theorem critical_bias_lower {ν x c r d B J K : ℝ} (q : ℕ)
    (hν : 0 < ν) (hx : 0 < x) (hc : 0 ≤ c) (hcx : c ≤ x) (hxr : x ≤ r)
    (hxd : x ≤ d) (hd : d ≤ K * x) (hB : 0 < B) (hJ : 0 < J) (hK : 0 < K) :
    (B/(1+K)*(1/(1+J*(1+K)))^(2*q))*x^ν ≤
      B*d^(ν+1)/(c+d)*(r/(r+J*(c+d)))^(2*q) := by
  have hr := hx.trans_le hxr
  have hdpos := hx.trans_le hxd
  have hsum : c+d ≤ (1+K)*x := by linarith only [hcx,hd]
  have hpow : x^ν*x ≤ d^(ν+1) := by
    rw [← Real.rpow_add_one hx.ne']
    exact Real.rpow_le_rpow hx.le hxd (by linarith)
  have hfirst : B/(1+K)*x^ν ≤ B*d^(ν+1)/(c+d) := by
    apply (le_div_iff₀ (add_pos_of_nonneg_of_pos hc hdpos)).2
    calc
      _ ≤ (B/(1+K)*x^ν)*((1+K)*x) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B*(x^ν*x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hB.le
  have hsecond : 1/(1+J*(1+K)) ≤ r/(r+J*(c+d)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hxr (by linarith))
    nlinarith only [mul_le_mul_of_nonneg_left hsum' hJ.le]
  calc
    _ = (B/(1+K)*x^ν)*(1/(1+J*(1+K)))^(2*q) := by ring
    _ ≤ _ := mul_le_mul hfirst (pow_le_pow_left₀ (by positivity) hsecond _)
      (by positivity) (by positivity)

/-- Real-power identities for the critical tuning. -/
private theorem critical_tuning_identities {c ν : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hν : 0 < ν) :
    let x := c^(2/(ν+2))
    c ≤ x ∧ (c/x)^2 = x^ν ∧ x^ν = c^(2*ν/(ν+2)) := by
  intro x
  have hden : 0 < ν+2 := by linarith
  have hpower : x^ν = c^(2*ν/(ν+2)) := by
    dsimp only [x]
    rw [← Real.rpow_mul hc.le]
    congr 1
    ring
  refine ⟨?_,?_,hpower⟩
  · dsimp only [x]
    nth_rw 1 [← Real.rpow_one c]
    exact Real.rpow_le_rpow_of_exponent_ge hc hc₁ ((div_le_one hden).2 (by linarith))
  · rw [hpower]
    have heq : c/x = c^(1-2/(ν+2)) := by simp [x,Real.rpow_sub hc]
    rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    norm_num
    field_simp
    ring

/-- Worst risk at a single prescribed spectrum for the unthresholded filter.
At cutoff zero every positive sample eigenvalue is retained. -/
noncomputable def unthresholdedSpectrumRisk (n : ℕ) {p : ℕ} (q : ℕ) (d : Fin p → ℝ)
    (ν R : ℝ) (c σsq : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  worstLearningRisk (n := n) {d} ν R c σsq (spectralEstimator (thresholdTikhonov q r 0))

/-- Balancing the finite-sample source-coordinate bias and bulk variance gives
the polynomial lower bound, uniformly over spectra and *all* deterministic
tunings. The positive coefficients in the two input inequalities are uniform.
The proof includes zero measurement variance through the clean branch. -/
theorem polynomial_unthresholded_rate_of_bounds (q : ℕ) (σsq : ℝ≥0)
    {a L U R ν φlo φhi V B J : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hlo : 0 < φlo) (hhi : 0 ≤ φhi) (hV : 0 < V) (hB : 0 < B) (hJ : 0 < J)
    (hvar : ∀ {n p : ℕ}, 0 < n → 0 < p → φlo ≤ (p : ℝ) / n → (p : ℝ) / n ≤ φhi →
      ∀ (d : Fin p → ℝ), HasPolynomialSpectrum d a L U → ∀ c : ℝ≥0, 0 < c → ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (V*((c:ℝ)/(c+r))^2) ≤ unthresholdedSpectrumRisk n q d ν R c σsq r)
    (hbias : ∀ {n p : ℕ}, 0 < n → 0 < p → φlo ≤ (p:ℝ)/n → (p:ℝ)/n ≤ φhi →
      ∀ (d : Fin p → ℝ), HasPolynomialSpectrum d a L U → ∀ c : ℝ≥0, 0 < c → ∀ r : ℝ, 0 < r →
      ∀ j, ENNReal.ofReal (B*(d j)^(ν+1)/((c:ℝ)+d j)*(r/(r+J*((c:ℝ)+d j)))^(2*q)) ≤
        unthresholdedSpectrumRisk n q d ν R c σsq r) :
    ∃ m : ℝ, 0 < m ∧ ∀ {p : ℕ → ℕ} (c : ℕ → ℝ≥0),
      (∀ᶠ n : ℕ in atTop, φlo ≤ (p n:ℝ)/n ∧ (p n:ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ d : Fin (p n) → ℝ, HasPolynomialSpectrum d a L U →
        ENNReal.ofReal (m*((n:ℝ)^(-(a*ν/(a*ν+1)))+(c n:ℝ)^(2*ν/(ν+2)))) ≤
          ⨅ (r : ℝ) (_ : 0 < r), unthresholdedSpectrumRisk n q d ν R (c n) σsq r := by
  obtain ⟨M,hM,hclean⟩ := polynomial_singleton_clean_lower σsq ha hL hLU hR hν hσ hlo hhi
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans_le hν
  have hU := hL.trans_le hLU
  let K := U * (2:ℝ)^a / L
  let β := B/(1+K)*(1/(1+J*(1+K)))^(2*q)
  have hK : 0 < K := by dsimp [K]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  let m := min M (min (V/4) β) / 2
  have hm : 0 < m := half_pos (lt_min hM (lt_min (by positivity) hβ))
  have hmM : m*2 ≤ M := by dsimp [m]; linarith [min_le_left M (min (V/4) β)]
  have hmV : m*2 ≤ V/4 := by
    dsimp [m]; linarith [min_le_right M (min (V/4) β), min_le_left (V/4) β]
  have hmB : m*2 ≤ β := by
    dsimp [m]; linarith [min_le_right M (min (V/4) β), min_le_right (V/4) β]
  refine ⟨m,hm,?_⟩
  intro p c hasp hc
  let e := a/(a*ν+1)
  have hsub : e*a⁻¹ < 1 := by
    dsimp [e]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ ha₀.ne']
    exact (div_lt_one (by positivity)).2 (by linarith [mul_pos ha₀ hν₀])
  have hcount := (polynomial_countScale_div_tendsto_zero zero_lt_one
    hL hsub).eventually_le_const hlo
  have hxL := (hc.rpow_const_nhds_zero (by positivity : 0 < 2/(ν+2))).eventually_le_const hL
  filter_upwards [hclean c hasp hc, hasp, hcount, hxL, hc.eventually_le_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hcleanN haspN hcountN hxLn hc₁ hn
  intro d hd
  apply le_iInf
  intro r
  apply le_iInf
  intro hr
  let Y := (n:ℝ)^(-(a*ν/(a*ν+1)))
  let N := (c n:ℝ)^(2*ν/(ν+2))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hY : 0 < Y := Real.rpow_pos_of_pos hn' _
  have hN : 0 ≤ N := Real.rpow_nonneg (c n).val_nonneg _
  have hcomp (Z k : ℝ) (hZ : 0 ≤ Z) (hk : m*2 ≤ k) (hy : Y ≤ Z) (hcZ : N ≤ Z) :
      m*(Y+N) ≤ k*Z := by
    calc
      _ ≤ m*(Z+Z) := mul_le_mul_of_nonneg_left (add_le_add hy hcZ) hm.le
      _ = m*2*Z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk hZ
  by_cases hsmall : N ≤ Y
  · exact ((ENNReal.ofReal_le_ofReal (hcomp Y M hY.le hmM le_rfl
      hsmall)).trans (hcleanN d hd)).trans
      (minimaxLearningRisk_le_worstLearningRisk _ _ _ (measurable_spectralEstimator
        (measurable_thresholdTikhonov q r 0)))
  have hlarge := lt_of_not_ge hsmall
  have hcn : 0 < c n := by
    by_contra! h
    have hz : c n = 0 := le_antisymm h bot_le
    have hNzero : N = 0 := by simp [N,hz,Real.zero_rpow (by positivity : 2*ν/(ν+2) ≠ 0)]
    linarith
  have hcn' : 0 < (c n:ℝ) := hcn
  let x := (c n:ℝ)^(2/(ν+2))
  have hx : 0 < x := Real.rpow_pos_of_pos hcn' _
  obtain ⟨hcx,hquot,hxp⟩ := critical_tuning_identities hcn' hc₁ hν₀
  change (c n:ℝ) ≤ x at hcx
  change ((c n:ℝ)/x)^2 = x^ν at hquot
  change x^ν = N at hxp
  have hp : 0 < p n := by
    by_contra! hz
    have := hlo.trans_le haspN.1
    simp [Nat.eq_zero_of_le_zero hz] at this
  by_cases hrx : r ≤ x
  · apply (ENNReal.ofReal_le_ofReal ?_).trans (hvar hn hp haspN.1 haspN.2 d hd (c n) hcn r hr)
    apply (hcomp N (V/4) hN hmV hlarge.le le_rfl).trans
    have hratio : ((c n:ℝ)/x)/2 ≤ (c n:ℝ)/((c n:ℝ)+r) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hcn'.le (by positivity) (by linarith)
    calc
      V/4*N = V*(((c n:ℝ)/x)/2)^2 := by rw [← hxp,← hquot]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hV.le
  · let y := (1/(n:ℝ))^e
    have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
    have hyν : y^ν = Y := by
      dsimp only [y,Y,e]
      rw [one_div, Real.inv_rpow hn'.le, ← Real.rpow_neg hn'.le, ← Real.rpow_mul hn'.le]
      congr 1
      ring
    have hyx : y ≤ x := (Real.rpow_le_rpow_iff hy.le hx.le hν₀).mp
      (by rw [hyν,hxp]; exact hlarge.le)
    have hcap₀ : (L/y)^a⁻¹ ≤ (p n:ℝ) :=
      (div_le_div_iff_of_pos_right hn').mp (hcountN.trans haspN.1)
    have hcap : (L/x)^a⁻¹ ≤ (p n:ℝ) :=
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hL.le hy hyx)
        (inv_nonneg.mpr ha₀.le)).trans hcap₀
    obtain ⟨j,hj,hj'⟩ := polynomial_noise_pivot (⟨x,hx.le⟩:ℝ≥0) hd ha₀ hL hU hx hxLn hcap
    apply (ENNReal.ofReal_le_ofReal ?_).trans (hbias hn hp haspN.1 haspN.2 d hd (c n) hcn r hr j)
    apply (hcomp N β hN hmB hlarge.le le_rfl).trans
    rw [← hxp]
    exact critical_bias_lower q hν₀ hx (c n).val_nonneg hcx (le_of_not_ge hrx) hj hj' hB hJ hK

end Papers.arxiv_2612_42617
