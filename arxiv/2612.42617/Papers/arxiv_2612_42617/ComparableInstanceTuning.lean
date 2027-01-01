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

public import Papers.arxiv_2612_42617.InstanceOptimality

/-! # Fixed-instance estimator bounds at a comparable tuning scale -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Bounding the two crossover scales before taking a maximum with the
measurement variance bounds their tuning ratio in the same way. -/
theorem instance_tuning_ratio_band {z t c A l u : ℝ} (ht : 0 < t) (hA : 0 < A)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hu₁ : 1 ≤ u) (hc : 0 ≤ c)
    (hlt : l * t ≤ z) (hut : z ≤ u * t) :
    A*l ≤ A*max z c/max t c ∧ A*max z c/max t c ≤ A*u ∧
      (A*max z c/max t c)*max t c = A*max z c := by
  have hp := ht.trans_le (le_max_left t c)
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_, div_mul_cancel₀ _ hp.ne'⟩
  · rw [mul_assoc, mul_max_of_nonneg _ _ hl.le]
    exact mul_le_mul_of_nonneg_left (max_le_max hlt (mul_le_of_le_one_left hc hl₁)) hA.le
  · rw [mul_assoc, mul_max_of_nonneg _ _ (zero_le_one.trans hu₁)]
    exact mul_le_mul_of_nonneg_left (max_le_max hut (le_mul_of_one_le_left hc hu₁)) hA.le

/-- A thresholded filter at any positive scale comparable to the singleton
crossover enjoys the spectral-sum upper bound with a constant chosen before
the signal, design and noise sequences. A tuning multiplier may vary with n. -/
theorem fixedInstance_comparable_tuning_upper_of_aspect_upper (k : ℕ) (σsq : ℝ≥0)
    {U φ ℓ H B ν b E C t₀ l u : ℝ} (hφ : 0 < φ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hE : 0 ≤ E) (hReg : 0 ≤ C) (hhead : 0 < t₀) (hl : 0 < l) (hl₁ : l ≤ 1) (hu₁ : 1 ≤ u) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (x : ℕ → ℝ),
        let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
        (∀ᶠ n in atTop, (p n : ℝ)/n ≤ φ) →
        Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U) →
        (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
        (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₀) →
        (∀ᶠ n in atTop, HasScaleRegularity {d n} C t₀) →
        (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
        Tendsto (fun n => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, let α := A*max (x n) (c n:ℝ)/max (t n) (c n:ℝ)
                        A*l ≤ α ∧ α ≤ A*u ∧ α*max (t n) (c n:ℝ) = A*max (x n) (c n:ℝ)) →
        ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
          ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
            (V*diagonal (d n)*Vᵀ) (c n) σsq →
            let θ' := rotateFeature V (θ n)
            let f := thresholdTikhonov (k+1) (A*max (x n) (c n:ℝ)) (b*c n)
            let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
              instancePerturbationSpectrum (d n) ν (c n)
            modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
              (c n) θ' (spectralEstimator f) ≤ ENNReal.ofReal (K*rate) := by
  let tol := biasComparisonTolerance
  have htol : 0 < tol := by norm_num [tol,biasComparisonTolerance]
  let base := 2 + 2*φ/tol
  have hbase : 2 ≤ base := le_add_of_nonneg_right (div_nonneg (by positivity) htol.le)
  refine ⟨max 2 (base/l),le_max_left ..,?_⟩
  intro A hA
  have hAp : 0 < A := by linarith [(le_max_left 2 (base/l)).trans hA]
  have hLow : base ≤ A*l := (div_le_iff₀ hl).mp ((le_max_right ..).trans hA)
  have hAl := mul_pos hAp hl
  have hmid : φ/(A*l) ≤ tol/2 := by
    apply (div_le_iff₀ hAl).mpr
    have hbudget : 2*φ/tol ≤ A*l := (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans hLow
    have hmul := (div_le_iff₀ htol).mp hbudget
    calc φ = (2*φ)/2 := by ring
         _ ≤ (A*l*tol)/2 := div_le_div_of_nonneg_right hmul (by norm_num)
         _ = (tol/2)*(A*l) := by ring
  have hγ : φ/(1+A*l) ≤ tol/2 :=
    (div_le_div_of_nonneg_left hφ.le hAl (le_add_of_nonneg_left zero_le_one)).trans hmid
  obtain ⟨K,hK,hmain⟩ := gaussian_orientedInstanceLearningRate_band (D:=U) (B:=B)
    k σsq hσ (hbase.trans hLow) (mul_le_mul_of_nonneg_left (hl₁.trans hu₁) hAp.le)
    hb hAl hE hReg hφ.le hν hq hH hhead
    (hmid.trans_lt (half_lt_self htol)) hγ
  refine ⟨K*max 1 H,mul_pos hK (lt_max_of_lt_left zero_lt_one),?_⟩
  intro p d θ c x t haspect hc hd hsource heff hreg ht hlim hlog hband
  let α := fun n => A*max (x n) (c n:ℝ)/max (t n) (c n:ℝ)
  have hα : ∀ᶠ n in atTop, A*l ≤ α n ∧ α n ≤ A*u := hband.mono (fun n h => ⟨h.1,h.2.1⟩)
  have hr := hmain d θ c t α hhead (Eventually.of_forall fun _ => rfl) ht hlim hlog hc
    haspect heff
    hreg (hd.mono (fun _ hn i => (hn i).1)) (hd.mono (fun _ hn i => (hn i).2))
    hsource hα
  filter_upwards [hr,hband,hsource,hd] with n hrn hbn hsn hdn
  intro V hV μ hμ
  have hn := hrn V hV μ hμ
  dsimp only at hn ⊢
  have htuning : α n*max (t n) (c n:ℝ) = A*max (x n) (c n:ℝ) := hbn.2.2
  rw [htuning] at hn
  apply hn.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [mul_add]
  have hP : 0 ≤ instancePerturbationSpectrum (d n) ν (c n) :=
    Finset.sum_nonneg (fun i _ => by positivity [(hdn i).1])
  exact add_le_add (le_mul_of_one_le_left
    (classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _) (le_max_left ..))
    ((instancePerturbationRate_bounds (fun i => (hdn i).1) hsn (c n)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hP))

/-- Specialization to a convergent positive aspect ratio. -/
theorem fixedInstance_comparable_tuning_upper (k : ℕ) (σsq : ℝ≥0)
    {U φ ℓ H B ν b E C t₀ l u : ℝ} (hφ : 0 < φ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hE : 0 ≤ E) (hReg : 0 ≤ C) (hhead : 0 < t₀) (hl : 0 < l) (hl₁ : l ≤ 1) (hu₁ : 1 ≤ u) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (x : ℕ → ℝ),
        let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
        Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
        Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
        (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i ∧ d n i ≤ U) →
        (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
        (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₀) →
        (∀ᶠ n in atTop, HasScaleRegularity {d n} C t₀) →
        (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
        Tendsto (fun n => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, let α := A*max (x n) (c n:ℝ)/max (t n) (c n:ℝ)
                        A*l ≤ α ∧ α ≤ A*u ∧ α*max (t n) (c n:ℝ) = A*max (x n) (c n:ℝ)) →
        ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
          ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
            (V*diagonal (d n)*Vᵀ) (c n) σsq →
            let θ' := rotateFeature V (θ n)
            let f := thresholdTikhonov (k+1) (A*max (x n) (c n:ℝ)) (b*c n)
            let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
              instancePerturbationSpectrum (d n) ν (c n)
            modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
              (c n) θ' (spectralEstimator f) ≤ ENNReal.ofReal (K*rate) := by
  obtain ⟨cap,hcap,hcut⟩ := exists_larger_aspect_at_cutoff hb
  obtain ⟨A₀, hA₀, h⟩ := fixedInstance_comparable_tuning_upper_of_aspect_upper (U :=
    U) (B := B) (ℓ := ℓ)
    k σsq (hφ.trans hcap) hH hσ hν hq hcut hE hReg hhead hl hl₁ hu₁
  refine ⟨A₀,hA₀,fun A hA => ?_⟩
  obtain ⟨K,hK,hr⟩ := h A hA
  exact ⟨K,hK,fun d θ c x hdim => hr d θ c x (hdim.eventually_le_const hcap)⟩

end Papers.arxiv_2612_42617
