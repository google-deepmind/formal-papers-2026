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

public import Papers.arxiv_2612_42617.AllSpectralOptimality
public import Papers.arxiv_2612_42617.PolynomialInstance
public import Papers.arxiv_2612_42617.PolynomialInstanceLiteral

/-! # The polynomial fixed-instance corollaries at the printed tuning -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Fixed-instance rates at the printed tuning for polynomial spectra,
uniform over all deterministic measurable spectral filters and bounded aspect ratios. -/
theorem polynomial_allSpectralInstance_printed_tuning (k : ℕ) (σsq : ℝ≥0)
    {a L U φlo φhi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb :
      2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)/n)^(a/(a*ν+1))) (c n : ℝ)) (b*c n)
          let rate := (n:ℝ)^(-(a*ν/(a*ν+1))) + polynomialInstanceNoiseProfile ν (c n)
          let oracle := allSpectralInstanceRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n)
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (V*diagonal (d n)*Vᵀ) (c n) θ')
          let total := (n:ℝ)^(-(a*ν/(a*ν+1))) + (c n:ℝ)
          ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (K₂*rate) ∧
            ENNReal.ofReal (K₁*total) ≤ Δ + oracle ∧ Δ + risk ≤ ENNReal.ofReal (K₂*total) := by
  obtain ⟨A₀, hA₀, hprinted⟩ :=
    polynomial_fixedInstance_printed_upper_of_aspect_bounds (B := B) (ℓ := ℓ)
    k σsq ha hL hLU hφ (hφ.trans_le hφs) hH hσ hν hq hb
  obtain ⟨E,hE,hregular⟩ := polynomial_spectralRegularity ha hL hLU
  obtain ⟨K,hK,horacle⟩ := allSpectralInstanceRisk_spectrum_lower (B := B) (D := U) (H := H)
    (ν := ν) hφ hℓ hσ hE.le hL
  obtain ⟨m, C, hm, hC, hfunc⟩ :=
    polynomial_instance_learning_functional_of_aspect_lower σsq ha hν hL hLU hφ hσ
  let l := K*m
  have hl : 0 < l := mul_pos hK hm
  let g := ℓ*L^ν/(U/L)^a⁻¹/(U+1)
  have hU := hL.trans_le hLU
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨J,hJ,hupp⟩ := hprinted A hA
  let u := J*C
  have hu := mul_pos hJ hC
  refine ⟨min l g,lt_min hl hg,u+B^2,add_pos_of_pos_of_nonneg hu (sq_nonneg _),?_⟩
  intro p d θ c hdim hc hd hs
  have hφn := hdim.mono fun _ h => h.1
  have heigen : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U := by
    filter_upwards [hd] with n hn i
    exact polynomial_spectrum_nonneg_le ha hL hLU hn i
  have hlow := horacle d θ c (heigen.mono fun _ h i => (h i).1) (heigen.mono fun _ h i => (h i).2)
    hs (hd.mono fun n hn => (hregular {d n} (by simpa using hn)).1) hc hφn
  filter_upwards [hlow,hupp d θ c hdim hc hd hs,hfunc d c hφn hc hd,
    hd,hs,hc.eventually_le_const zero_lt_one,hφn] with
    n hlow hhigh hrate hspec hsource hc₁ hpn
  have hp : 0 < p n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hpn
    linarith
  intro Q hQ μ hμ
  let x := (n:ℝ)^(-(a*ν/(a*ν+1)))
  let P := polynomialInstanceNoiseProfile ν (c n)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hP := polynomialInstanceNoiseProfile_bounds hν (c n).val_nonneg hc₁
  have hP₀ : 0 ≤ P := (Real.rpow_nonneg (c n).val_nonneg _).trans hP.1
  have hbnds := polynomial_instanceMeasurementLoss_bounds (c n) (zero_lt_one.trans ha) hL hLU
    hspec hp hsource hc₁ Q hQ
  let Δ := measurementLoss (Q*diagonal (d n)*Qᵀ) (c n) (rotateFeature Q (θ n))
  have hΔ : 0 ≤ Δ := (mul_nonneg hg.le (c n).val_nonneg).trans hbnds.1
  have h₁ := (ENNReal.ofReal_le_ofReal (show l*(x+P) ≤ _ by
    dsimp only [l]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      hrate.1 hK.le)).trans (hlow Q hQ μ hμ)
  have h₂ := (hhigh Q hQ μ hμ).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hrate.2 hJ.le).trans_eq (mul_assoc J C (x+P)).symm))
  dsimp only at h₁ h₂ ⊢
  refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans h₁, allSpectralInstanceRisk_le_filter _ _ _ _
    (measurable_thresholdTikhonov ..),
    h₂.trans (ENNReal.ofReal_le_ofReal ?_), le_trans ?_ (add_le_add le_rfl h₁),
    (add_le_add le_rfl h₂).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left ..) (add_nonneg hx hP₀)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B)) (add_nonneg hx hP₀)
  · rw [← ENNReal.ofReal_add hΔ (mul_nonneg hl.le (add_nonneg hx hP₀))]
    apply ENNReal.ofReal_le_ofReal
    calc min l g*(x+(c n:ℝ)) = min l g*(c n:ℝ)+min l g*x := by ring
         _ ≤ Δ+l*(x+P) := add_le_add
           ((mul_le_mul_of_nonneg_right (min_le_right ..) (c n).val_nonneg).trans hbnds.1)
           (mul_le_mul (min_le_left ..) (le_add_of_nonneg_right hP₀) hx hl.le)
  · rw [← ENNReal.ofReal_add hΔ (mul_nonneg hu.le (add_nonneg hx hP₀))]
    apply ENNReal.ofReal_le_ofReal
    calc Δ+u*(x+P) ≤ B^2*(x+(c n:ℝ))+u*(x+(c n:ℝ)) := add_le_add
           (hbnds.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (sq_nonneg _)))
           (mul_le_mul_of_nonneg_left (add_le_add_right hP.2 _) hu.le)
         _ = _ := by ring


/-- Restriction to the locally regular class at a convergent aspect ratio. -/
theorem polynomial_spectralInstance_printed_tuning (k : ℕ) (M σsq : ℝ≥0)
    {a L U φ lo hi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)/n)^(a/(a*ν+1))) (c n : ℝ)) (b*c n)
          let rate := (n:ℝ)^(-(a*ν/(a*ν+1))) + polynomialInstanceNoiseProfile ν (c n)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (V*diagonal (d n)*Vᵀ) (c n) θ')
          let total := (n:ℝ)^(-(a*ν/(a*ν+1))) + (c n:ℝ)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (K₂*rate) ∧
            ENNReal.ofReal (K₁*total) ≤ Δ + oracle ∧ Δ + risk ≤ ENNReal.ofReal (K₂*total) := by
  obtain ⟨cap,hcap,hbc⟩ := exists_larger_aspect_at_cutoff hb
  obtain ⟨A₀,hA₀,h⟩ := polynomial_allSpectralInstance_printed_tuning (B := B) k σsq
    ha hL hLU (half_pos hφ) ((half_lt_self hφ).le.trans hcap.le) hℓ hH hσ hν hq hbc
  have hcut : hi < b := by nlinarith [Real.sqrt_nonneg φ, sq_nonneg (Real.sqrt φ)]
  refine ⟨A₀,hA₀,fun A hA => ?_⟩
  obtain ⟨l,hl,u,hu,hr⟩ := h A hA
  refine ⟨l,hl,u,hu,?_⟩
  intro p d θ c haspect hc hd hs
  have hdim := (haspect.eventually_const_le (half_lt_self hφ)).and
    (haspect.eventually_le_const hcap)
  filter_upwards [hr d θ c hdim hc hd hs] with n hn
  intro V hV μ hμ
  obtain ⟨hlow,_,hhigh,hclean,htotal⟩ := hn V hV μ hμ
  have horacle := allSpectralInstanceRisk_le_locallyRegular μ (V*diagonal (d n)*Vᵀ)
    (rotateFeature V (θ n)) (c n) M lo hi
  exact ⟨thresholdTikhonov_mem_locallyRegularSpectralClass _ _ hcut _ _,
    hlow.trans horacle, instanceSpectralRisk_le_thresholdTikhonov _ _ _ _ _ hcut _ _, hhigh,
    hclean.trans (add_le_add le_rfl horacle), htotal⟩

/-- The infimum of excess risk relative to the clean oracle, as written in Corollary 5.3. -/
theorem polynomial_allSpectralInstance_cleanExcess (k : ℕ) (σsq : ℝ≥0)
    {a L U φlo φhi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb :
      2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)/n)^(a/(a*ν+1))) (c n : ℝ)) (b*c n)
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (V*diagonal (d n)*Vᵀ) (c n) θ')
          let total := (n:ℝ)^(-(a*ν/(a*ν+1))) + (c n:ℝ)
          let cleanOracle := ⨅ g : {g : ℝ → ℝ // Measurable g}, Δ +
            modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ) (c n) θ'
              (spectralEstimator g.val)
          ENNReal.ofReal (K₁*total) ≤ cleanOracle ∧ cleanOracle ≤ Δ + risk ∧
            Δ + risk ≤ ENNReal.ofReal (K₂*total) := by
  obtain ⟨A₀,hA₀,h⟩ := polynomial_allSpectralInstance_printed_tuning (B := B) k σsq
    ha hL hLU hφ hφs hℓ hH hσ hν hq hb
  refine ⟨A₀,hA₀,fun A hA => ?_⟩
  obtain ⟨l,hl,u,hu,hr⟩ := h A hA
  refine ⟨l,hl,u,hu,?_⟩
  intro p d θ c hdim hc hd hs
  filter_upwards [hr d θ c hdim hc hd hs] with n hn
  intro V hV μ hμ
  obtain ⟨_,hfit,_,hclean,htotal⟩ := hn V hV μ hμ
  dsimp only
  rw [← ENNReal.add_iInf]
  exact ⟨hclean,add_le_add le_rfl hfit,htotal⟩

end Papers.arxiv_2612_42617
