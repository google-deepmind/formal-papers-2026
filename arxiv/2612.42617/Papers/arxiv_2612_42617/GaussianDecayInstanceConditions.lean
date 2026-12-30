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

public import Papers.arxiv_2612_42617.GaussianDecayCrossover
public import Papers.arxiv_2612_42617.GaussianDecayRegularity
public import Papers.arxiv_2612_42617.InstanceOptimality
public import Papers.arxiv_2612_42617.InstanceMeasurementGap

/-! # Fixed-instance learning on a Gaussian-decay spectrum at the actual crossover -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- A two-sided Gaussian-decay envelope gives a positive eigenvalue at each
coordinate and a dimension-independent operator bound. -/
theorem gaussianDecay_eigenvalue_bounds {p : ℕ} {d : Fin p → ℝ} {η L U : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hd : HasGaussianDecaySpectrum d η L U)
    (i : Fin p) : 0 < d i ∧ d i ≤ U :=
  ⟨(mul_pos hL (Real.exp_pos _)).trans_le (hd i).1,
    (hd i).2.trans (mul_le_of_le_one_right hU.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _))))⟩

/-- At a positive limiting aspect ratio the fixed-instance crossover is
uniformly comparable to the logarithmic scale. -/
theorem gaussianDecay_singleton_crossover_band_of_aspect_lower {p : ℕ → ℕ} {η L U ν φ : ℝ}
    (σsq : ℝ≥0) (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hν : 0 < ν)
    (hσ : 0 < σsq) (hφ : 0 < φ) (d : (n : ℕ) → Fin (p n) → ℝ)
    (hdim : (∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n))
    (hspec : ∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) :
    ∀ᶠ n : ℕ in atTop,
      ((σsq:ℝ)*(Real.sqrt (ν⁻¹/η)/4)/(1:ℝ)^2)^ν⁻¹ * (Real.sqrt (Real.log n)/n)^ν⁻¹ ≤
        cleanCrossoverScale n {d n} 1 ν σsq ∧
      cleanCrossoverScale n {d n} 1 ν σsq ≤ ((σsq:ℝ)*(4*Real.sqrt (ν⁻¹/η))/(1:ℝ)^2)^ν⁻¹ *
        (Real.sqrt (Real.log n)/n)^ν⁻¹ := by
  have hb := gaussianDecay_crossover_eventually (R:=1) (ν:=ν) (σ:=(σsq:ℝ)) hη hL hU
    zero_lt_one hν hσ hφ hdim
  filter_upwards [hb,hspec] with n hn hs
  exact hn {d n} (Set.singleton_nonempty _) (by simpa using hs)

/-- Specialization to a convergent positive aspect ratio. -/
theorem gaussianDecay_singleton_crossover_band {p : ℕ → ℕ} {η L U ν φ : ℝ}
    (σsq : ℝ≥0) (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hν : 0 < ν)
    (hσ : 0 < σsq) (hφ : 0 < φ) (d : (n : ℕ) → Fin (p n) → ℝ)
    (hdim : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ))
    (hspec : ∀ᶠ n in atTop, HasGaussianDecaySpectrum (d n) η L U) :
    ∀ᶠ n : ℕ in atTop,
      ((σsq:ℝ)*(Real.sqrt (ν⁻¹/η)/4)/(1:ℝ)^2)^ν⁻¹ * (Real.sqrt (Real.log n)/n)^ν⁻¹ ≤
        cleanCrossoverScale n {d n} 1 ν σsq ∧
      cleanCrossoverScale n {d n} 1 ν σsq ≤ ((σsq:ℝ)*(4*Real.sqrt (ν⁻¹/η))/(1:ℝ)^2)^ν⁻¹ *
        (Real.sqrt (Real.log n)/n)^ν⁻¹ := by
  exact gaussianDecay_singleton_crossover_band_of_aspect_lower σsq hη hL hU hν hσ (half_pos hφ) d
    (hdim.eventually_const_le (half_lt_self hφ)) hspec

/-- A uniform lower coefficient for the irreducible measurement loss at the
same signal. The denominator bounds the inclusive rank at coordinate one. -/
noncomputable def gaussianDecayInstanceGapConstant (η L U ν ℓ : ℝ) : ℝ :=
  ℓ*(L*Real.exp (-η))^ν/(max 1 (Real.sqrt (Real.log (U/(L*Real.exp (-η)))/η)))/(U+1)

theorem gaussianDecayInstanceGapConstant_pos {η L U ν ℓ : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hℓ : 0 < ℓ) :
    0 < gaussianDecayInstanceGapConstant η L U ν ℓ := by
  unfold gaussianDecayInstanceGapConstant
  positivity

/-- The measurement gap at the very same two-sided source signal has order
c, uniformly in the dimension and the covariance orientation. A leading
coordinate suffices because its inclusive count is uniformly bounded. -/
theorem gaussianDecay_instanceMeasurementLoss_bounds {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ν ℓ H B η L U : ℝ} (c : ℝ≥0) (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U)
    (hd : HasGaussianDecaySpectrum d η L U) (hp : 0 < p) (hs : TwoSidedInstanceSource d θ ν ℓ H B)
    (hc : (c : ℝ) ≤ 1) (V : Covariance p) (hV : V * Vᵀ = 1) :
    gaussianDecayInstanceGapConstant η L U ν ℓ*(c:ℝ) ≤
      measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ∧
      measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ≤ B^2*(c:ℝ) := by
  let j : Fin p := ⟨0,hp⟩
  let D := L*Real.exp (-η)
  have hU := hL.trans_le hLU
  have hD : 0 < D := mul_pos hL (Real.exp_pos _)
  have hj : D ≤ d j := by simpa [D,j] using (hd j).1
  have hbounds := gaussianDecay_eigenvalue_bounds hη hL hU hd
  have hcount : (eigenvalueCountAt d (d j):ℝ) ≤ max 1 (Real.sqrt (Real.log (U/D)/η)) := calc
    _ ≤ (eigenvalueCountAt d D:ℝ) := by exact_mod_cast eigenvalueCountAt_antitone d hj
    _ ≤ _ := (gaussianDecay_count_upper hd hη hU hD (hj.trans (hbounds j).2)).trans
      ((min_le_right ..).trans (le_max_right ..))
  exact instance_measurementLoss_of_pivot c (fun i =>
    (hbounds i).1.le) j hs hD hj (hbounds j).2 hcount hc V hV

end Papers.arxiv_2612_42617
