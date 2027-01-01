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

public import Papers.arxiv_2612_42617.MatchingMinimax

/-! # Minimax attainment at a scale comparable to the actual crossover -/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

/-- Uniform comparability to the clean crossover suffices for the proposed
estimator. The multiplier at the specified scale is fixed before the model
sequence, and the effective multiplier at the exact crossover may vary. -/
theorem thresholdTikhonov_minimax_comparable_tuning (k : ℕ) (σsq : ℝ≥0)
    {b E L φ D ν R κ l u : ℝ} (hσ : 0 < σsq) (hR : 0 < R) (hν : 1 ≤ ν)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) (hl : 0 < l) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K : ℝ, 0 < K ∧
      ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0) (t x : ℕ → ℝ),
      MatchingRateConditions S c t σsq ν R D φ E L κ →
      (∀ᶠ n in atTop, l*t n ≤ x n ∧ x n ≤ u*t n) →
      ∀ᶠ n : ℕ in atTop,
        let f := thresholdTikhonov (k+1) (A*max (x n) (c n:ℝ)) (b*c n)
        let W := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        minimaxLearningRisk n (S n) ν R (c n) σsq ≤ W ∧
          W ≤ ENNReal.ofReal K*classMatchingRate n (S n) (c n) σsq ν R := by
  let low := min 1 l
  let high := max 1 u
  let δ := biasComparisonTolerance
  let base := 2 + φ/δ
  have hl₀ : 0 < low := lt_min one_pos hl
  have hl₁ : low ≤ 1 := min_le_left ..
  have hh₁ : 1 ≤ high := le_max_left ..
  have hδ : 0 < δ := by norm_num [δ, biasComparisonTolerance]
  have hbase : 2 ≤ base := le_add_of_nonneg_right (div_nonneg hφ hδ.le)
  refine ⟨max 2 (base/low), le_max_left .., ?_⟩
  intro A hA
  have hAp : 0 < A := by linarith [show 2 ≤ A from (le_max_left ..).trans hA]
  have hAl : base ≤ A*low := (div_le_iff₀ hl₀).mp ((le_max_right ..).trans hA)
  have hlow : 2 ≤ A*low := hbase.trans hAl
  have hband : A*low ≤ A*high := mul_le_mul_of_nonneg_left (hl₁.trans hh₁) hAp.le
  have hbudget : φ/(A*low) < δ := by
    apply (div_lt_iff₀ (mul_pos hAp hl₀)).mpr
    have hh := mul_le_mul_of_nonneg_left hAl hδ.le
    dsimp only [base] at hh
    rw [mul_add, mul_div_cancel₀ φ hδ.ne'] at hh
    linarith
  obtain ⟨K,hK,hgen⟩ := thresholdTikhonov_minimax_upper_rate_band (D:=D)
    k σsq hσ hR hlow hband hb hE hL hφ hν hq hbudget
  refine ⟨K,hK,?_⟩
  intro p S c t x h hx
  let α := fun n => A*max (x n) (c n:ℝ)/max (t n) (c n:ℝ)
  have hα : ∀ᶠ n in atTop, (A*low ≤ α n ∧ α n ≤ A*high) ∧
      α n*max (t n) (c n:ℝ) = A*max (x n) (c n:ℝ) := by
    filter_upwards [hx,h.crossoverPositive] with n hxn ht
    have hm := ht.trans_le (le_max_left (t n) (c n:ℝ))
    refine ⟨⟨(le_div_iff₀ hm).mpr ?_, (div_le_iff₀ hm).mpr ?_⟩, div_mul_cancel₀ _ hm.ne'⟩
    · rw [mul_assoc, mul_max_of_nonneg _ _ hl₀.le]
      apply mul_le_mul_of_nonneg_left _ hAp.le
      exact max_le_max ((mul_le_mul_of_nonneg_right (min_le_right ..) ht.le).trans hxn.1)
        (mul_le_of_le_one_left (c n).val_nonneg hl₁)
    · rw [mul_assoc, mul_max_of_nonneg _ _ (zero_le_one.trans hh₁)]
      apply mul_le_mul_of_nonneg_left _ hAp.le
      exact max_le_max (hxn.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le))
        (le_mul_of_one_le_left (c n).val_nonneg hh₁)
  obtain ⟨t₁,ht₁,heff⟩ := h.effectiveDimension
  obtain ⟨t₂,ht₂,hscale⟩ := h.scaleRegularity
  have hr := hgen S c t α ht₁ ht₂ h.crossover h.crossoverPositive h.crossoverVanishing
    h.crossoverSubexponential h.noiseVanishing h.aspectRatio heff hscale
    (h.boundedSpectra.mono fun _ hd d hmem i => (hd d hmem i).2) (hα.mono fun _ hn => hn.1)
  filter_upwards [hr,hα] with n hn hαn
  dsimp only at hn ⊢
  rwa [hαn.2] at hn

end Papers.arxiv_2612_42617
