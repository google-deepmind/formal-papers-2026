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

public import Papers.arxiv_2612_42617.ComparableInstanceTuning
public import Papers.arxiv_2612_42617.GaussianDecayInstanceConditions

/-! # The fixed-instance estimator at the printed Gaussian-decay tuning -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The Gaussian-decay count envelope traps the multiplier that represents the paper's
printed tuning relative to the fixed-instance crossover. Both band endpoints
are chosen before the sequences; the multiplier itself may vary with n. -/
private theorem gaussianDecay_literal_band {η L U ν φ : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hν : 1 < ν) (hσ : 0 < σsq) (hφ : 0 < φ) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ 1 ∧ 1 ≤ u ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (c : ℕ → ℝ≥0), (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
        (∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) →
        let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
        let x := fun n : ℕ => ((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹
        (∀ᶠ n in atTop, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ A > (0:ℝ),
          let α := A*max (x n) (c n:ℝ)/max (t n) (c n:ℝ)
          A*l ≤ α ∧ α ≤ A*u ∧ α*max (t n) (c n:ℝ) = A*max (x n) (c n:ℝ) := by
  let z := ((σsq:ℝ)/Real.sqrt η)^ν⁻¹
  let lower := ((σsq:ℝ)*(Real.sqrt (ν⁻¹/η)/4)/(1:ℝ)^2)^ν⁻¹
  let upper := ((σsq:ℝ)*(4*Real.sqrt (ν⁻¹/η))/(1:ℝ)^2)^ν⁻¹
  let l := min 1 (z/upper)
  let u := max 1 (z/lower)
  have hU := hL.trans_le hLU
  have hν₀ := zero_lt_one.trans hν
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hz : 0 < z := by dsimp [z]; positivity
  have hlow : 0 < lower := by dsimp [lower]; positivity
  have hupp : 0 < upper := by dsimp [upper]; positivity
  have hl : 0 < l := lt_min zero_lt_one (div_pos hz hupp)
  have hu : 1 ≤ u := le_max_left ..
  refine ⟨l,u,hl,min_le_left ..,hu,?_⟩
  intro p d c haspect hspec t x
  have hband := gaussianDecay_singleton_crossover_band_of_aspect_lower
    σsq hη hL hU hν₀ hσ hφ d haspect hspec
  have hlimits := gaussianDecay_scale_limits hν₀ hlow hband
  refine ⟨hlimits.1,hlimits.2.1,hlimits.2.2,?_⟩
  filter_upwards [hband,hlimits.1] with n hb ht
  intro A hA
  let y := (Real.sqrt (Real.log n)/n)^ν⁻¹
  have hbase : (σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n) =
    ((σsq:ℝ)/Real.sqrt η)*(Real.sqrt (Real.log n)/n) := by ring
  have hy₀ := div_nonneg (Real.sqrt_nonneg (Real.log n)) (Nat.cast_nonneg n)
  have hy : 0 ≤ y := Real.rpow_nonneg hy₀ _
  have hx : x n = z*y := by
    dsimp [x,z,y]
    rw [hbase,Real.mul_rpow (div_nonneg hσ'.le (Real.sqrt_nonneg _)) hy₀]
  apply instance_tuning_ratio_band ht hA hl (min_le_left ..) hu (c n).val_nonneg
  · calc l*t n ≤ (z/upper)*(upper*y) :=
      mul_le_mul (min_le_right ..) hb.2 ht.le (div_nonneg hz.le hupp.le)
         _ = x n := by rw [hx]; field_simp
  · calc x n = (z/lower)*(lower*y) := by rw [hx]; field_simp
         _ ≤ u*t n := mul_le_mul (le_max_right ..) hb.1 (mul_nonneg hlow.le hy)
           (zero_le_one.trans hu)

/-- The fixed-signal risk of the paper's thresholded iterated Tikhonov estimator at
the printed regularization level, with all constants uniform over sequences.
The band theorem allows its actual crossover multiplier to vary with n. -/
theorem gaussianDecay_fixedInstance_printed_upper_of_aspect_bounds (k : ℕ) (σsq : ℝ≥0)
    {η L U φlo φhi ℓ H B ν b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφlo : 0 < φlo) (hφhi : 0 < φhi) (hH : 0 ≤ H) (hσ : 0 < σsq) (hν : 1 < ν)
    (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f) ≤ ENNReal.ofReal (K*rate) := by
  obtain ⟨l,u,hl,hl₁,hu₁,hratio⟩ := gaussianDecay_literal_band σsq hη hL hLU hν hσ hφlo
  obtain ⟨E,hE,hregular⟩ := gaussianDecay_spectralRegularity hη hL hLU
  have hhead := mul_pos hL (Real.exp_pos (-η))
  obtain ⟨A₀,hA₀,hgen⟩ := fixedInstance_comparable_tuning_upper_of_aspect_upper (U:=U) (B:=B) (ℓ:=ℓ)
    k σsq hφhi hH hσ hν hq hb hE.le (show 0 ≤ 2*E by positivity) hhead hl hl₁ hu₁
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K,hK,hupper⟩ := hgen A hA
  refine ⟨K,hK,?_⟩
  have hAp : 0 < A := by linarith
  intro p d θ c haspect hc hspec hsource
  obtain ⟨ht,hlim,hlog,hband⟩ := hratio d c (haspect.mono fun _ h => h.1) hspec
  let x := fun n : ℕ => ((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹
  have hreg := hspec.mono (fun n hn => hregular {d n} (by simpa using hn))
  have hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U := hspec.mono (fun n hn i =>
    ⟨(gaussianDecay_eigenvalue_bounds hη hL (hL.trans_le hLU) hn i).1.le,
    (gaussianDecay_eigenvalue_bounds hη hL (hL.trans_le hLU) hn i).2⟩)
  exact hupper d θ c x (haspect.mono fun _ h => h.2) hc hd hsource (hreg.mono (fun _ h =>
    h.1)) (hreg.mono (fun _ h => h.2))
    ht hlim hlog (hband.mono fun _ h => h A hAp)

/-- Specialization to a convergent positive aspect ratio. -/
theorem gaussianDecay_fixedInstance_printed_upper (k : ℕ) (σsq : ℝ≥0)
    {η L U φ ℓ H B ν b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hH : 0 ≤ H) (hσ : 0 < σsq) (hν : 1 < ν)
    (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f) ≤ ENNReal.ofReal (K*rate) := by
  obtain ⟨cap,hcap,hcut⟩ := exists_larger_aspect_at_cutoff hb
  obtain ⟨A₀,hA₀,h⟩ := gaussianDecay_fixedInstance_printed_upper_of_aspect_bounds (B := B) (ℓ := ℓ)
    k σsq hη hL hLU (half_pos hφ) (hφ.trans hcap) hH hσ hν hq hcut
  refine ⟨A₀,hA₀,fun A hA => ?_⟩
  obtain ⟨K,hK,hr⟩ := h A hA
  refine ⟨K,hK,fun d θ c hdim => hr d θ c ?_⟩
  exact (hdim.eventually_const_le (half_lt_self hφ)).and (hdim.eventually_le_const hcap)

/-- At the printed Gaussian-decay tuning, the very same estimator attains the
spectral oracle rate, uniformly over all admissible rotations and training
laws, including at zero measurement variance. -/
theorem gaussianDecay_spectralInstance_printed_functional (k : ℕ) (M σsq : ℝ≥0)
    {η L U φ lo hi ℓ H B ν b : ℝ} (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (((σsq:ℝ)*Real.sqrt (Real.log n)/(Real.sqrt η*n))^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧
              risk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨A₀,hA₀,hprinted⟩ := gaussianDecay_fixedInstance_printed_upper (B:=B) (ℓ:=ℓ)
    k σsq hη hL hLU hφ hH hσ hν hq hb
  obtain ⟨K₁,hK₁,hlower⟩ := instanceSpectralRisk_eventually_lower M hφ hℓ hlohi hlo hhi
  obtain ⟨E,hE,hreg⟩ := gaussianDecay_spectralRegularity hη hL hLU
  have hhead := mul_pos hL (Real.exp_pos (-η))
  have hcut : hi < b := by nlinarith [Real.sqrt_nonneg φ, sq_nonneg (Real.sqrt φ)]
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K₂,hK₂,hest⟩ := hprinted A hA
  refine ⟨K₁*min 1 ℓ,mul_pos hK₁ (lt_min zero_lt_one hℓ),K₂,hK₂,?_⟩
  intro p d θ c hdim hc hd hs
  have hU := hL.trans_le hLU
  have hν₀ := zero_lt_one.trans hν
  have heigen := hd.mono (fun _ h i => gaussianDecay_eigenvalue_bounds hη hL hU h i)
  have hnn := heigen.mono (fun n h i => (h i).1.le)
  have heff := hd.mono (fun n h => (hreg {d n} (by simpa using h)).1)
  have hband := gaussianDecay_singleton_crossover_band σsq hη hL hU hν₀ hσ hφ d hdim hd
  have hlims := gaussianDecay_scale_limits hν₀ (by positivity [show 0 < (σsq:ℝ) from hσ]) hband
  have hlow := hlower d θ c σsq hnn hs hσ hE.le hhead heff hlims.1 hlims.2.1 hlims.2.2 hc hdim
  filter_upwards [hlow,hest d θ c hdim hc hd hs,hs,heigen] with n hl hu hsn hen
  intro V hV μ hμ
  refine ⟨thresholdTikhonov_mem_locallyRegularSpectralClass _ _ hcut _ _,
    (ENNReal.ofReal_le_ofReal ?_).trans (hl V hV μ hμ),
    instanceSpectralRisk_le_thresholdTikhonov _ _ _ _ _ hcut _ _,hu V hV μ hμ⟩
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hK₁.le; rw [mul_add]
  have hP : 0 ≤ instancePerturbationSpectrum (d n) ν (c n) :=
    Finset.sum_nonneg (fun i _ => by positivity [(hen i).1])
  exact add_le_add (mul_le_of_le_one_left (classStructuredRate_nonneg
    (Set.singleton_nonempty _) _ _ _ _)
    (min_le_left ..)) ((mul_le_mul_of_nonneg_right (min_le_right ..) hP).trans
      (instancePerturbationRate_bounds (fun i => (hen i).1.le) hsn (c n)).1)

end Papers.arxiv_2612_42617
