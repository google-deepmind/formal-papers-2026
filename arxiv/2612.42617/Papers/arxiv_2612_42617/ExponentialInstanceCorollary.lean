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
public import Papers.arxiv_2612_42617.ExponentialInstanceFunctional
public import Papers.arxiv_2612_42617.ExponentialInstanceLiteral

/-! # Fixed-instance rates under exponential eigenvalue decay -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Fixed-instance rates at the printed tuning for exponential spectra,
uniform over all deterministic measurable spectral filters and bounded aspect ratios. -/
theorem exponential_allSpectralInstance_printed_tuning (k : ℕ) (σsq : ℝ≥0)
    {η L U φlo φhi ℓ H B ν b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb :
      2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)*Real.log n/(η*n))^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := Real.log n/n + exponentialInstanceNoiseProfile ν (c n)
          let oracle := allSpectralInstanceRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n)
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (V*diagonal (d n)*Vᵀ) (c n) θ')
          let total := Real.log n/n + (c n:ℝ)
          ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (K₂*rate) ∧
            ENNReal.ofReal (K₁*total) ≤ Δ + oracle ∧ Δ + risk ≤ ENNReal.ofReal (K₂*total) := by
  obtain ⟨A₀, hA₀, hprinted⟩ :=
    exponential_fixedInstance_printed_upper_of_aspect_bounds (B := B) (ℓ := ℓ)
    k σsq hη hL hLU hφ (hφ.trans_le hφs) hH hσ hν hq hb
  obtain ⟨E,hE,hregular⟩ := exponential_spectralRegularity hη hL hLU
  obtain ⟨K,hK,horacle⟩ := allSpectralInstanceRisk_spectrum_lower (B := B) (D := U) (H := H)
    (ν := ν) hφ hℓ hσ hE.le (mul_pos hL (Real.exp_pos (-η)))
  obtain ⟨l, u, hl, hu, hfunc⟩ :=
    exponential_instance_learning_functional_of_aspect_lower σsq hη hν hL hLU hφ hσ
  let g := exponentialInstanceGapConstant η L U ν ℓ
  have hg : 0 < g := exponentialInstanceGapConstant_pos hL (hL.trans_le hLU) hℓ
  let C := Real.exp 1+2
  have hC : 1 ≤ C := by dsimp [C]; linarith [Real.exp_pos 1]
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨J,hJ,hr⟩ := hprinted A hA
  let a := K*l
  let z := J*u
  have ha : 0 < a := mul_pos hK hl
  have hz : 0 < z := mul_pos hJ hu
  have hUpper : z ≤ B^2+z*C :=
    (le_mul_of_one_le_right hz.le hC).trans (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨min a g,lt_min ha hg,B^2+z*C,hz.trans_le hUpper,?_⟩
  intro p d θ c hdim hc hd hs
  have hφn := hdim.mono fun _ h => h.1
  have heigen : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U := hd.mono (fun n hn i =>
    ⟨(exponential_eigenvalue_bounds hη hL (hL.trans_le hLU) hn i).1.le,
    (exponential_eigenvalue_bounds hη hL (hL.trans_le hLU) hn i).2⟩)
  have hlow := horacle d θ c (heigen.mono fun _ h i => (h i).1) (heigen.mono fun _ h i => (h i).2)
    hs (hd.mono fun n hn => (hregular {d n} (by simpa using hn)).1) hc hφn
  filter_upwards [hlow,hr d θ c hdim hc hd hs,hfunc d c hφn hc hd,hd,hs,
    hc.eventually_le_const zero_lt_one,hφn] with
    n hln hrn hrate hspec hsource hc₁ hratio
  have hp : 0 < p n := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hratio; linarith
  intro Q hQ μ hμ
  have hlow := hln Q hQ μ hμ
  have hhigh := hrn Q hQ μ hμ
  let x := Real.log n/n
  let P := exponentialInstanceNoiseProfile ν (c n)
  have hx : 0 ≤ x := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)
  have hP := exponentialInstanceNoiseProfile_bounds hν (c n).val_nonneg hc₁
  have hv : 0 ≤ x+P := add_nonneg hx hP.1
  have hlo' := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrate.1 hK.le)).trans hlow
  have hhi' := hhigh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrate.2 hJ.le))
  dsimp only at hlo' hhi' ⊢
  rw [← mul_assoc] at hlo' hhi'
  have hbnds := exponential_instanceMeasurementLoss_bounds (c n) hη hL hLU hspec hp hsource hc₁ Q hQ
  let Δ := measurementLoss (Q*diagonal (d n)*Qᵀ) (c n) (rotateFeature Q (θ n))
  have hΔ : 0 ≤ Δ := (mul_nonneg hg.le (c n).val_nonneg).trans hbnds.1
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left a g) hv)).trans hlo',
    allSpectralInstanceRisk_le_filter _ _ _ _ (measurable_thresholdTikhonov ..),
    hhi'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hUpper hv)),
    le_trans ?_ (add_le_add le_rfl hlo'),(add_le_add le_rfl hhi').trans ?_⟩
  · rw [← ENNReal.ofReal_add hΔ (mul_nonneg ha.le hv)]
    apply ENNReal.ofReal_le_ofReal
    calc min a g*(x+(c n:ℝ)) = min a g*(c n:ℝ)+min a g*x := by ring
         _ ≤ Δ+a*(x+P) := add_le_add
           ((mul_le_mul_of_nonneg_right (min_le_right ..) (c n).val_nonneg).trans hbnds.1)
           (mul_le_mul (min_le_left ..) (le_add_of_nonneg_right hP.1) hx ha.le)
  · rw [← ENNReal.ofReal_add hΔ (mul_nonneg hz.le hv)]
    apply ENNReal.ofReal_le_ofReal
    calc Δ+z*(x+P) ≤ B^2*(x+(c n:ℝ))+z*(C*(x+(c n:ℝ))) := add_le_add
           (hbnds.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (sq_nonneg _)))
           (mul_le_mul_of_nonneg_left (by
             rw [mul_add]
             exact add_le_add (le_mul_of_one_le_left hx hC) hP.2) hz.le)
         _ = _ := by ring


/-- Restriction to the locally regular class at a convergent aspect ratio. -/
theorem exponential_spectralInstance_printed_tuning (k : ℕ) (M σsq : ℝ≥0)
    {η L U φ lo hi ℓ H B ν b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)*Real.log n/(η*n))^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := Real.log n/n + exponentialInstanceNoiseProfile ν (c n)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (V*diagonal (d n)*Vᵀ) (c n) θ')
          let total := Real.log n/n + (c n:ℝ)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (K₂*rate) ∧
            ENNReal.ofReal (K₁*total) ≤ Δ + oracle ∧ Δ + risk ≤ ENNReal.ofReal (K₂*total) := by
  obtain ⟨cap,hcap,hbc⟩ := exists_larger_aspect_at_cutoff hb
  obtain ⟨A₀,hA₀,h⟩ := exponential_allSpectralInstance_printed_tuning (B := B) k σsq
    hη hL hLU (half_pos hφ) ((half_lt_self hφ).le.trans hcap.le) hℓ hH hσ hν hq hbc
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

end Papers.arxiv_2612_42617
