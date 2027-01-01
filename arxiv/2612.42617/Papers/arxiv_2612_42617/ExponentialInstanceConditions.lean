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

public import Papers.arxiv_2612_42617.ExponentialCrossover
public import Papers.arxiv_2612_42617.ExponentialRegularity
public import Papers.arxiv_2612_42617.InstanceOptimality
public import Papers.arxiv_2612_42617.InstanceMeasurementGap

/-! # Fixed-instance learning on an exponential spectrum at the actual crossover -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- A two-sided exponential envelope gives a positive eigenvalue at each
coordinate and a dimension-independent operator bound. -/
theorem exponential_eigenvalue_bounds {p : ℕ} {d : Fin p → ℝ} {η L U : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hd : HasExponentialSpectrum d η L U)
    (i : Fin p) : 0 < d i ∧ d i ≤ U :=
  ⟨(mul_pos hL (Real.exp_pos _)).trans_le (hd i).1,
    (hd i).2.trans (mul_le_of_le_one_right hU.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (Nat.cast_nonneg _))))⟩

/-- At a positive limiting aspect ratio the fixed-instance crossover is
uniformly comparable to the logarithmic scale. -/
theorem exponential_singleton_crossover_band_of_aspect_lower {p : ℕ → ℕ} {η L U ν φ : ℝ}
    (σsq : ℝ≥0) (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hν : 0 < ν)
    (hσ : 0 < σsq) (hφ : 0 < φ) (d : (n : ℕ) → Fin (p n) → ℝ)
    (hdim : (∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n))
    (hspec : ∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U) :
    ∀ᶠ n : ℕ in atTop,
      ((σsq:ℝ)/(4*η*ν*(1:ℝ)^2))^ν⁻¹ * (Real.log n/n)^ν⁻¹ ≤ cleanCrossoverScale n {d n} 1 ν σsq ∧
      cleanCrossoverScale n {d n} 1 ν σsq ≤ (4*(σsq:ℝ)/(η*ν*(1:ℝ)^2))^ν⁻¹ * (Real.log n/n)^ν⁻¹ := by
  have hb := exponential_crossover_eventually (R:=1) (ν:=ν) (σ:=(σsq:ℝ)) hη hL hU
    zero_lt_one hν hσ hφ hdim
  filter_upwards [hb,hspec] with n hn hs
  exact hn {d n} (Set.singleton_nonempty _) (by simpa using hs)

/-- Specialization to a convergent positive aspect ratio. -/
theorem exponential_singleton_crossover_band {p : ℕ → ℕ} {η L U ν φ : ℝ}
    (σsq : ℝ≥0) (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hν : 0 < ν)
    (hσ : 0 < σsq) (hφ : 0 < φ) (d : (n : ℕ) → Fin (p n) → ℝ)
    (hdim : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ))
    (hspec : ∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U) :
    ∀ᶠ n : ℕ in atTop,
      ((σsq:ℝ)/(4*η*ν*(1:ℝ)^2))^ν⁻¹ * (Real.log n/n)^ν⁻¹ ≤ cleanCrossoverScale n {d n} 1 ν σsq ∧
      cleanCrossoverScale n {d n} 1 ν σsq ≤ (4*(σsq:ℝ)/(η*ν*(1:ℝ)^2))^ν⁻¹ * (Real.log n/n)^ν⁻¹ := by
  exact exponential_singleton_crossover_band_of_aspect_lower σsq hη hL hU hν hσ (half_pos hφ) d
    (hdim.eventually_const_le (half_lt_self hφ)) hspec

/-- The fixed-instance spectral oracle and the estimator at its actual crossover
have the same order. The two-sided coordinate source allows the signal-dependent
measurement sum to be replaced by the purely spectral sum. -/
theorem exponential_spectralInstance_at_crossover (k : ℕ) (M σsq : ℝ≥0)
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
            (A*max (cleanCrossoverScale n {d n} 1 ν σsq) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationSpectrum (d n) ν (c n)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧
              risk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨E,hE,hregular⟩ := exponential_spectralRegularity hη hL hLU
  have hhead := mul_pos hL (Real.exp_pos (-η))
  have hE' : 0 ≤ 2*E := by positivity
  obtain ⟨A₀,hA₀,hgen⟩ := spectralInstanceOptimality (B := B) (D := U)
    k M σsq hφ hlohi hlo hhi hℓ hH hσ hE.le hE' hhead hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K₁,hK₁,K₂,hK₂,hmain⟩ := hgen A hA
  refine ⟨K₁*min 1 ℓ, mul_pos hK₁ (lt_min zero_lt_one hℓ), K₂*max 1 H,
    mul_pos hK₂ (lt_max_of_lt_left zero_lt_one), ?_⟩
  intro p d θ c hdim hc hspec hs
  have hν₀ := zero_lt_one.trans hν
  have hU := hL.trans_le hLU
  have hd := hspec.mono (fun n hn i => exponential_eigenvalue_bounds hη hL hU hn i)
  have hreg := hspec.mono (fun n hn => hregular {d n} (by simpa using hn))
  have hband := exponential_singleton_crossover_band σsq hη hL hU hν₀ hσ hφ d hdim hspec
  have hlimits := exponential_scale_limits hν₀ (by positivity [show 0 < (σsq:ℝ) from hσ]) hband
  have hr := hmain d θ c hhead (hd.mono (fun _ hn i =>
    (hn i).1.le)) (hd.mono (fun _ hn i => (hn i).2))
    hs (hreg.mono (fun _ hn => hn.1)) (hreg.mono (fun _ hn => hn.2)) hlimits.1
    hlimits.2.1 hlimits.2.2 hc hdim
  filter_upwards [hr,hd,hs] with n h rn sn
  intro V hV μ hμ
  have hn := h V hV μ hμ
  dsimp only at hn ⊢
  have hpop := instancePerturbationRate_bounds (fun i => (rn i).1.le) sn (c n)
  let S := classStructuredRate n {d n} (c n) σsq ν 1
  let P := instancePerturbationSpectrum (d n) ν (c n)
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _
  have hP : 0 ≤ P := Finset.sum_nonneg (fun i _ => by
    have hi := (rn i).1
    positivity)
  have hl : min 1 ℓ*(S+P) ≤ S + instancePerturbationRate (d n) (θ n) (c n) := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hS (min_le_left ..))
      ((mul_le_mul_of_nonneg_right (min_le_right ..) hP).trans hpop.1)
  have hu : S + instancePerturbationRate (d n) (θ n) (c n) ≤ max 1 H*(S+P) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hS (le_max_left ..))
      (hpop.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hP))
  refine ⟨hn.1, (ENNReal.ofReal_le_ofReal ?_).trans hn.2.1, hn.2.2.1,
    hn.2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hK₁.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hK₂.le

/-- A uniform lower coefficient for the irreducible measurement loss at the
same signal. The denominator bounds the inclusive rank at coordinate one. -/
noncomputable def exponentialInstanceGapConstant (η L U ν ℓ : ℝ) : ℝ :=
  ℓ*(L*Real.exp (-η))^ν/(max 1 (Real.log (U/(L*Real.exp (-η)))/η))/(U+1)

theorem exponentialInstanceGapConstant_pos {η L U ν ℓ : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hℓ : 0 < ℓ) :
    0 < exponentialInstanceGapConstant η L U ν ℓ := by
  unfold exponentialInstanceGapConstant
  positivity

/-- The measurement gap at the very same two-sided source signal has order
c, uniformly in the dimension and the covariance orientation. A leading
coordinate suffices because its inclusive count is uniformly bounded. -/
theorem exponential_instanceMeasurementLoss_bounds {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ν ℓ H B η L U : ℝ} (c : ℝ≥0) (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hd : HasExponentialSpectrum d η L U) (hp : 0 < p) (hs : TwoSidedInstanceSource d θ ν ℓ H B)
    (hc : (c : ℝ) ≤ 1) (V : Covariance p) (hV : V * Vᵀ = 1) :
    exponentialInstanceGapConstant η L U ν ℓ*(c:ℝ) ≤
      measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ∧
      measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ≤ B^2*(c:ℝ) := by
  let j : Fin p := ⟨0,hp⟩
  let D := L*Real.exp (-η)
  have hU := hL.trans_le hLU
  have hD : 0 < D := mul_pos hL (Real.exp_pos _)
  have hj : D ≤ d j := by simpa [D,j] using (hd j).1
  have hbounds := exponential_eigenvalue_bounds hη hL hU hd
  have hcount : (eigenvalueCountAt d (d j):ℝ) ≤ max 1 (Real.log (U/D)/η) := calc
    _ ≤ (eigenvalueCountAt d D:ℝ) := by exact_mod_cast eigenvalueCountAt_antitone d hj
    _ ≤ _ := (exponential_count_upper hd hη hU hD (hj.trans (hbounds j).2)).trans
      ((min_le_right ..).trans (le_max_right ..))
  exact instance_measurementLoss_of_pivot c (fun i =>
    (hbounds i).1.le) j hs hD hj (hbounds j).2 hcount hc V hV

end Papers.arxiv_2612_42617
