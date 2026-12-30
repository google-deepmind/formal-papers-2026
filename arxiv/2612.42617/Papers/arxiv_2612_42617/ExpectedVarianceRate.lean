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

public import Papers.arxiv_2612_42617.GaussianVarianceBound
public import Papers.arxiv_2612_42617.BiasExceptionalRate

/-! # The expected variance compared with the structured rate

At any threshold above the clean crossover, the variance term is below the
clean source budget. If the same threshold is at least the measurement scale,
the observed source budget retains at least half of the clean one.
-/

@[expose] public section

open Matrix MeasureTheory Filter Asymptotics
open scoped Topology NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Once r exceeds the crossover and r ≥ c, the single structured rate at r
pays for the retained dimension. No regularity is required of the count. -/
theorem eigenvalueCount_div_le_structuredRateAt {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) {t r ν R : ℝ} (c σsq : ℝ≥0) (hσ : 0 < σsq)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n spectra R ν σsq)
    (htr : t < r) (hcr : (c : ℝ) ≤ r) :
    (eigenvalueCountAt d r : ℝ)/n ≤ (2/(σsq:ℝ)) * structuredRateAt n d c σsq ν R r := by
  let T := {s : ℝ | 0 < s ∧ R^2*s^ν ≤ (σsq:ℝ)*classEigenvalueCount spectra s/n}
  change t = sSup T at htdef
  have hbounded : BddAbove T := by
    by_contra h
    rw [csSup_of_not_bddAbove h, Real.sSup_empty] at htdef
    linarith
  have hr := ht.trans htr
  have hbudget : (σsq:ℝ)*classEigenvalueCount spectra r/n ≤ R^2*r^ν := by
    by_contra! h
    have hmem' : r ∈ T := ⟨hr, h.le⟩
    exact htr.not_ge (htdef ▸ le_csSup hbounded hmem')
  let v := (σsq:ℝ) * eigenvalueCountAt d r / n
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hdc : (eigenvalueCountAt d r : ℝ) ≤ classEigenvalueCount spectra r := by
    exact_mod_cast eigenvalueCountAt_le_class hmem r
  have hbudget' : v ≤ R^2*r^ν := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdc σsq.val_nonneg)
      (Nat.cast_nonneg n)).trans hbudget
  have hden : 0 < r + (c:ℝ) := add_pos_of_pos_of_nonneg hr c.val_nonneg
  have ha : R^2*r^ν/2 ≤ R^2*r^(ν+1)/(r+c) := by
    rw [le_div_iff₀ hden, Real.rpow_add_one hr.ne']
    calc _ ≤ (R^2*r^ν/2)*(2*r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _ = _ := by ring
  have hmin : v/2 ≤ structuredRateAt n d c σsq ν R r :=
    le_min ((div_le_div_of_nonneg_right hbudget' (by norm_num)).trans ha) (show v/2 ≤ v by linarith)
  have hσ' : 0 < (σsq:ℝ) := hσ
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ']
  change v/2 ≤ _ at hmin
  dsimp [v] at hmin
  linarith [show (eigenvalueCountAt d r : ℝ)/n * (σsq:ℝ) =
    (σsq:ℝ)*eigenvalueCountAt d r/n by ring]

/-- The original, dimension-dependent variance bound at a single tuning is
converted to the structured class rate. The remainder is explicit and includes
the inverse regularization required on rare designs. -/
theorem gaussian_tikhonovVariance_classRate {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hD : ∀ i, d i ≤ D)
    (c σsq : ℝ≥0) (hσ : 0 < σsq) {t r ν R : ℝ} (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n spectra R ν σsq) (htr : t < r) (hcr : (c : ℝ) ≤ r)
    (q : ℕ) {v E L φ b : ℝ} (hv : 0 ≤ v) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hn : 0 < n) (hp : (p : ℝ) / n ≤ φ) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hEff : effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r)
    (hscale : 0 < c → c * (eigenvalueCountAt d c : ℝ) ≤ L * r * eigenvalueCountAt d r)
    (hsize : effectiveDimension (observedCovariance (diagonal d) c) r / n ≤ 1 / (32 * 7200 ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) :
    let K := observedCovariance (diagonal d) c
    (∫⁻ X, ENNReal.ofReal (v/n * (K * cfc (tikhonovVariance q r (b*c)) (sampleCovariance X)).trace)
        ∂gaussianRows n K) ≤
      ENNReal.ofReal (v * q * (2*E+L) * (2/(σsq:ℝ)) * classStructuredRate n spectra c σsq ν R) +
      ENNReal.ofReal (2*v*q*φ*(max 0 D+c)/r * Real.exp (-((n:ℝ)/(32*7200^2)))) := by
  intro K
  have hr := ht.trans htr
  have hφ : 0 ≤ φ := (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg n)).trans hp
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hsize' := eigenvalueCount_div_le_structuredRateAt hmem c σsq hσ ht htdef htr hcr
  have hrate : (eigenvalueCountAt d r:ℝ)/n ≤ (2/(σsq:ℝ))*classStructuredRate n spectra c σsq ν R :=
    hsize'.trans (mul_le_mul_of_nonneg_left
      (structuredRateAt_le_classStructuredRate hmem c σsq ν R hr)
      (by positivity))
  have hK : K.trace ≤ (p:ℝ)*(max 0 D + c) := by
    have hKD : K = diagonal (fun i => d i + (c:ℝ)) := by
      simp [K, observedCovariance, isotropicCovariance, ← diagonal_one,
        ← diagonal_smul, diagonal_add]
    rw [hKD, trace_diagonal]
    calc
      _ ≤ ∑ _i : Fin p, (max 0 D + (c:ℝ)) := Finset.sum_le_sum fun i _ =>
        add_le_add ((hD i).trans (le_max_right ..)) le_rfl
      _ = _ := by simp; ring
  have hK₀ : 0 ≤ K.trace := (observedCovariance_posSemidef_of_nonneg
    (posSemidef_diagonal_iff.mpr hd) c).trace_nonneg
  let ε := Real.exp (-((n:ℝ)/(32*7200^2)))
  have hvar := gaussian_tikhonovVariance_bound_paper q d hd c hr hn hp hb hL hEff hscale hsize hu hv
  apply hvar.trans
  rw [mul_add]
  apply add_le_add
  · rw [← ENNReal.ofReal_mul (div_nonneg hv hn'.le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (v * q * (2*E+L)) * ((eigenvalueCountAt d r:ℝ)/n) := by ring
      _ ≤ (v*q*(2*E+L)) * ((2/(σsq:ℝ))*classStructuredRate n spectra c σsq ν R) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = _ := by ring
  · rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (Nat.cast_nonneg q) hr.le) hK₀),
      ← ENNReal.ofReal_mul (div_nonneg hv hn'.le)]
    apply ENNReal.ofReal_le_ofReal
    have htrace : K.trace/(n:ℝ) ≤ φ*(max 0 D+c) := by
      calc _ ≤ ((p:ℝ)*(max 0 D+c))/n := div_le_div_of_nonneg_right hK hn'.le
           _ = ((p:ℝ)/n)*(max 0 D+c) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hp (add_nonneg (le_max_left ..) c.val_nonneg)
    change v/n * ((q/r*K.trace) * (ε+ε)) ≤ _
    calc
      _ = v*(q/r) * (K.trace/n) * (ε+ε) := by ring
      _ ≤ v*(q/r) * (φ*(max 0 D+c)) * (ε+ε) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htrace (by positivity))
          (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = _ := by dsimp [ε]; ring

/-- Uniform eventual variance rate for every admissible spectrum, residual
variance and regularization in the finite-sample theorem. The inverse tuning
factor on the exceptional event is absorbed at the perturbed structured rate. -/
theorem gaussian_tikhonovVariance_eventually_classRate {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {t : ℕ → ℝ}
    (cMax σsq : ℝ≥0) (hσ : 0 < σsq) {R ν : ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty) (hc : ∀ᶠ n in atTop, c n ≤ cMax)
    (htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
    (q : ℕ) (D : ℝ) {V E L φ b : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hφ : 0 ≤ φ) (hb : 2 * (2 + Real.sqrt φ)^2 < b) :
    let C := V*q*(2*E+L)*(2/(σsq:ℝ)) + 2*V*q*φ*(max 0 D+cMax)
    ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
      ∀ r : ℝ, t n < r → (c n : ℝ) ≤ r → (dim n : ℝ)/n ≤ φ →
        effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r →
        (0 < c n → c n * (eigenvalueCountAt d (c n) : ℝ) ≤ L*r*eigenvalueCountAt d r) →
        effectiveDimension (observedCovariance (diagonal d) (c n)) r/n ≤ 1/(32*7200^2) →
        ∀ v : ℝ, 0 ≤ v → v ≤ V →
          let K := observedCovariance (diagonal d) (c n)
          (∫⁻ X, ENNReal.ofReal (v/n * (K * cfc (tikhonovVariance q r (b*c n))
            (sampleCovariance X)).trace)
            ∂gaussianRows n K) ≤ ENNReal.ofReal (C *
              classStructuredRate n (spectra n) (c n) σsq ν R) := by
  intro C
  have htail := (exceptional_isLittleO_classStructuredRate cMax σsq hR hν
    (show 0 < (1:ℝ)/(32*7200^2) by norm_num) hne hc htdef ht hlim hlog 0 1).bound one_pos
  have hnlarge : ∀ᶠ n : ℕ in atTop, (32 * 7200 ^ 2 : ℕ) ≤ n := eventually_ge_atTop _
  filter_upwards [hne, hc, htdef, ht, htail, hnlarge] with n hne' hc' hdef ht' htail' hbig
  intro d hmem hd hD r htr hcr hp heff hscale hsize v hv hv₁ K
  let S := classStructuredRate n (spectra n) (c n) σsq ν R
  let eps := Real.exp (-((n:ℝ)/(32*7200^2)))
  let F := 2*V*q*φ*(max 0 D+cMax)
  have hS : 0 ≤ S := classStructuredRate_nonneg hne' (c n) σsq ν R
  have heps : 0 ≤ eps := Real.exp_nonneg _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hβ : eps/t n ≤ S := by
    simp only [Real.rpow_zero, Real.rpow_one, one_mul,
      show -((1:ℝ)/(32*7200^2))*n = -((n:ℝ)/(32*7200^2)) by ring] at htail'
    change ‖eps/t n‖ ≤ ‖S‖ at htail'
    simpa only [Real.norm_of_nonneg hS, Real.norm_of_nonneg (div_nonneg heps ht'.le)] using htail'
  have hu : 1 ≤ (n:ℝ)/(32*7200^2) := by
    have hn' : ((32 * 7200 ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hbig
    push_cast at hn'
    exact (le_div_iff₀ (by norm_num)).2 (by linarith)
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 32 * 7200 ^ 2) hbig
  have hmain := gaussian_tikhonovVariance_classRate hmem hd hD (c n) σsq hσ ht' hdef
    htr hcr q hv hE hL hn hp hb heff hscale hsize hu
  apply hmain.trans
  have hlead : v*q*(2*E+L)*(2/(σsq:ℝ))*S ≤ V*q*(2*E+L)*(2/(σsq:ℝ))*S := by gcongr
  have hnum : 2*v*q*φ*(max 0 D+(c n:ℝ)) ≤ F := by
    dsimp [F]
    gcongr
  have hrem : 2*v*q*φ*(max 0 D+(c n:ℝ))/r * eps ≤ F*S := by
    calc
      _ ≤ F/(t n)*eps := mul_le_mul_of_nonneg_right (div_le_div₀ hF hnum ht' htr.le) heps
      _ = F*(eps/t n) := by ring
      _ ≤ F*S := mul_le_mul_of_nonneg_left hβ hF
  calc
    _ ≤ ENNReal.ofReal (V*q*(2*E+L)*(2/(σsq:ℝ))*S) + ENNReal.ofReal (F*S) :=
      add_le_add (ENNReal.ofReal_le_ofReal hlead) (ENNReal.ofReal_le_ofReal hrem)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hF hS)]
      congr 1
      dsimp only [C, F, S]
      ring


/-- The paper's scale regularity assumption on the clean spectral count. -/
def HasScaleRegularity (spectra : Set (Fin p → ℝ)) (L t₂ : ℝ) : Prop :=
  ∀ d ∈ spectra, ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ t₂ →
    s * (eigenvalueCountAt d s : ℝ) ≤ L*r*eigenvalueCountAt d r

/-- With positive source radius, a positive crossover rules out the empty class. -/
theorem nonempty_of_cleanCrossover_pos {spectra : Set (Fin p → ℝ)} {ν R t σsq : ℝ}
    (hR : 0 < R) (htdef : t = cleanCrossoverScale n spectra R ν σsq) (ht : 0 < t) :
    spectra.Nonempty := by
  by_contra h
  let T := {s : ℝ | 0 < s ∧ R^2*s^ν ≤ σsq * classEigenvalueCount spectra s/n}
  change t = sSup T at htdef
  have hs : spectra = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hT : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s hmem => by
    obtain ⟨hpos, hle⟩ := hmem
    have hcount : classEigenvalueCount spectra s = 0 := by simp [hs, classEigenvalueCount]
    rw [hcount, Nat.cast_zero, mul_zero, zero_div] at hle
    exact (mul_pos (sq_pos_of_pos hR) (Real.rpow_pos_of_pos hpos ν)).not_ge hle
  rw [hT, Real.sSup_empty] at htdef
  linarith

/-- At rₙ = αₙ max(tₙ,cₙ), the Gaussian variance is bounded by the structured
rate uniformly over multipliers in a fixed interval, under the clean
effective dimension and scale regularity assumptions. -/
theorem gaussian_thresholdVariance_band (q : ℕ) {A Ahi b E L V φ D ν R : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A) (_hAhi : A ≤ Ahi) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hV : 0 ≤ V) (hφ : 0 ≤ φ) (hν : 0 < ν)
    (hAφ : φ / A < 1 / (32 * 7200 ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t α : ℕ → ℝ) {t₁ t₂ : ℝ} (_ht₁ : 0 < t₁) (_ht₂ : 0 < t₂)
      (_htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ht : ∀ᶠ n in atTop, 0 < t n) (_hlim : Tendsto t atTop (𝓝 0))
      (_hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
      (_hDim : ∀ᶠ n in atTop, (dim n:ℝ)/n ≤ φ)
      (_hEff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
      (_hScale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂) (_hband :
        ∀ᶠ n in atTop, A ≤ α n ∧ α n ≤ Ahi),
      ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
        ∀ v : ℝ, 0 ≤ v → v ≤ V →
          let K := observedCovariance (diagonal d) (c n)
          let r := α n * max (t n) (c n : ℝ)
          (∫⁻ X, ENNReal.ofReal (v/n * (K * cfc (tikhonovVariance q r (b*c n))
            (sampleCovariance X)).trace)
            ∂gaussianRows n K) ≤ ENNReal.ofReal (C *
              classStructuredRate n (spectra n) (c n) σsq ν R) := by
  let C := V*q*(2*E+L)*(2/(σsq:ℝ)) + 2*V*q*φ*(max 0 D + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C+1, by linarith, ?_⟩
  intro dim spectra c t α t₁ t₂ ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale hband
  have hne : ∀ᶠ n in atTop, (spectra n).Nonempty := by
    filter_upwards [htdef, ht] with n hdef hp using nonempty_of_cleanCrossover_pos hR hdef hp
  have hc₁ : ∀ᶠ n in atTop, c n ≤ 1 := by
    filter_upwards [hc.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hc'
    exact_mod_cast hc'
  have hvbound := gaussian_tikhonovVariance_eventually_classRate 1 σsq hσ hR hν.le hne hc₁
    htdef ht hlim hlog q D hV hE hL hφ hb
  let η (n : ℕ) := (classEigenvalueCount (spectra n) (2*t n) : ℝ)/n
  have hη : Tendsto η atTop (𝓝 0) := cleanCrossover_countRatio_tendsto_zero htdef ht hlim hν hσ
  have hscaled : Tendsto (fun n => E*η n) atTop (𝓝 0) := by simpa using hη.const_mul E
  have hreg : Tendsto (fun n => Ahi*max (t n) (c n:ℝ)) atTop (𝓝 0) := by
    simpa only [max_self, mul_zero] using (hlim.max hc).const_mul Ahi
  filter_upwards [hvbound, ht, hEff, hScale, hDim,
    hreg.eventually_le_const ht₁, hreg.eventually_le_const ht₂,
    hscaled.eventually_le_const (sub_pos.mpr hAφ),
      hband] with n hbound ht' heff hsc hp hbig₁ hbig₂ hbudget hα
  intro d hmem hd hD v hv hv₁ K r
  have hα₂ := hA.trans hα.1
  have hrsize := mul_le_mul_of_nonneg_right hα.2 (show 0 ≤
    max (t n) (c n:ℝ) from (c n).val_nonneg.trans (le_max_right ..))
  have hr₁ := hrsize.trans hbig₁
  have hr₂ := hrsize.trans hbig₂
  have hdiv : φ/α n ≤ φ/A := div_le_div_of_nonneg_left hφ (by linarith) hα.1
  have hcr : (c n:ℝ) ≤ r := by
    apply (le_max_right _ _).trans
    exact le_mul_of_one_le_left (le_of_lt (lt_max_of_lt_left ht')) (by linarith)
  have htr : t n < r := by
    apply (le_max_left _ _).trans_lt
    exact lt_mul_of_one_lt_left (lt_max_of_lt_left ht') (by linarith)
  have hr := ht'.trans htr
  have hsize : effectiveDimension K r / n ≤ 1/(32*7200^2) := by
    have hdim := effectiveDimension_div_le_tuned hmem hd 1 (by simp) (c n) heff hE ht' hα₂ hr₁ hp
    simp only [one_mul, transpose_one, Matrix.mul_one] at hdim
    exact hdim.trans (by change E*η n+φ/α n ≤ _; linarith)
  have hgeom := hbound d hmem hd hD r htr hcr hp (heff d hmem r hr hr₁)
    (fun hc' => hsc d hmem (c n) r hc' hcr hr₂) hsize v hv hv₁
  apply hgeom.trans (ENNReal.ofReal_le_ofReal ?_)
  change C * _ ≤ (C+1) * _
  apply mul_le_mul_of_nonneg_right (by linarith) (classStructuredRate_nonneg ⟨d,hmem⟩ (c n) σsq ν R)

/-- Fixed tuning multiplier specialization of the uniform variance bound. -/
theorem gaussian_thresholdVariance_uniform (q : ℕ) {A b E L V φ D ν R : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hV : 0 ≤ V) (hφ : 0 ≤ φ) (hν : 0 < ν)
    (hAφ : φ / A < 1 / (32 * 7200 ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ) {t₁ t₂ : ℝ} (_ht₁ : 0 < t₁) (_ht₂ : 0 < t₂)
      (_htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ht : ∀ᶠ n in atTop, 0 < t n) (_hlim : Tendsto t atTop (𝓝 0))
      (_hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
      (_hDim : ∀ᶠ n in atTop, (dim n:ℝ)/n ≤ φ)
      (_hEff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
      (_hScale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂),
      ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
        ∀ v : ℝ, 0 ≤ v → v ≤ V →
          let K := observedCovariance (diagonal d) (c n)
          let r := A * max (t n) (c n : ℝ)
          (∫⁻ X, ENNReal.ofReal (v/n * (K * cfc (tikhonovVariance q r (b*c n))
            (sampleCovariance X)).trace)
            ∂gaussianRows n K) ≤ ENNReal.ofReal (C *
              classStructuredRate n (spectra n) (c n) σsq ν R) := by
  obtain ⟨C, hC, h⟩ := gaussian_thresholdVariance_band (D:=D) q σsq
    hσ hR hA le_rfl hb hE hL hV hφ hν hAφ
  refine ⟨C,hC,?_⟩
  intro dim spectra c t t₁ t₂ ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale
  exact h spectra c t (fun _ => A) ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

end Papers.arxiv_2612_42617
