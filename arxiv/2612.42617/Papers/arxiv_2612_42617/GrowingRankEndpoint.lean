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

public import Papers.arxiv_2612_42617.FiniteRankInstance

/-! # Fixed-signal rates at the finite-rank source endpoint -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The full norm and positive-coordinate inequalities at smoothness one. -/
structure EndpointInstanceSource {p : ℕ} (d : Fin p → ℝ) (θ : Feature p)
    (ℓ H B : ℝ) : Prop where
  norm_lt : ‖θ‖ < B
  energy : ∀ i, 0 < d i →
    ℓ * d i / eigenvalueCountAt d (d i) ≤ d i * (θ i)^2 ∧
    d i * (θ i)^2 ≤ H * d i / eigenvalueCountAt d (d i)

/-- On a positive band the endpoint inequalities imply an interior source condition,
with the original norm bound, even when the covariance has a kernel. -/
theorem finiteRank_endpoint_source_threeHalves {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ℓ H B a D : ℝ} (ha : 0 < a) (haD : a ≤ D) (hℓ : 0 < ℓ) (hℓH : ℓ ≤ H)
    (hs : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) (h : EndpointInstanceSource d θ ℓ H B) :
    TwoSidedInstanceSource d θ (3/2) (ℓ / D^(1/2 : ℝ)) (H / a^(1/2 : ℝ)) B := by
  have hD := ha.trans_le haD
  have hp := Real.rpow_pos_of_pos ha (1/2 : ℝ)
  have hP := Real.rpow_pos_of_pos hD (1/2 : ℝ)
  have hband := Real.rpow_le_rpow ha.le haD (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨by norm_num, div_pos hℓ hP, div_le_div₀ (hℓ.le.trans hℓH) hℓH hp hband,
    h.norm_lt, ?_⟩
  intro i hi
  have hb := (hs i).resolve_left (ne_of_gt hi)
  have hd : d i^(3/2 : ℝ) = d i^(1/2 : ℝ) * d i := by
    convert Real.rpow_add_one hi.ne' (1/2 : ℝ) using 2; norm_num
  have hleft : ℓ / D^(1/2 : ℝ) * d i^(1/2 : ℝ) ≤ ℓ := by
    calc _ ≤ ℓ / D^(1/2 : ℝ) * D^(1/2 : ℝ) :=
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi.le hb.2 (by norm_num)) (div_pos hℓ hP).le
         _ = _ := div_mul_cancel₀ _ hP.ne'
  have hright : H ≤ H / a^(1/2 : ℝ) * d i^(1/2 : ℝ) := by
    calc H = H / a^(1/2 : ℝ) * a^(1/2 : ℝ) := (div_mul_cancel₀ _ hp.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hb.1 (by norm_num))
           (div_nonneg (hℓ.le.trans hℓH) hp.le)
  rw [hd, ← mul_assoc, ← mul_assoc]
  have hF := Nat.cast_nonneg (α := ℝ) (eigenvalueCountAt d (d i))
  exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hleft
    hi.le) hF).trans (h.energy i hi).1,
    (h.energy i hi).2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hright hi.le) hF)⟩

/-- The endpoint uses qualification at three halves and the rank exponent two thirds. -/
theorem growingRank_endpoint_spectralInstanceOptimality (k : ℕ) (M σsq : ℝ≥0)
    {a D φ lo hi ℓ H B b : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hℓH : ℓ ≤ H)
    (hσ : 0 < σsq) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)/n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
        ∃ i, 0 < d n i) →
      (∀ᶠ n in atTop, EndpointInstanceSource (d n) (θ n) ℓ H B) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let r := ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)
          let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*r/n)^(2/3 : ℝ)) (c n : ℝ)) (b*c n)
          let rate := r/n + (c n : ℝ)^2
          let θ' := rotateFeature U (θ n)
          let oracle := instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (U*diagonal (d n)*Uᵀ) (c n) θ')
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (C₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (C₂*rate) ∧
            ENNReal.ofReal (C₁*(r/n + (c n : ℝ))) ≤ Δ + oracle ∧
            Δ + risk ≤ ENNReal.ofReal (C₂*(r/n + (c n : ℝ))) := by
  have hq : (3/2 : ℝ) < ((2*(k+1) : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hD := ha.trans_le haD
  obtain ⟨A₀,hA₀,h⟩ := growingRank_spectralInstanceOptimality (B:=B) k M σsq
    ha haD hφ hlohi hlo hhi (div_pos hℓ (Real.rpow_pos_of_pos hD _))
    (div_nonneg (hℓ.le.trans hℓH) (Real.rpow_nonneg ha.le _)) hσ (by norm_num : (1:ℝ) < 3/2) hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨C₁,h₁,C₂,h₂,hfit⟩ := h A hA
  refine ⟨C₁,h₁,C₂,h₂,?_⟩
  intro p d θ c haspect hc hrank hspec hs
  have hsource := (hspec.and hs).mono fun n hn =>
    finiteRank_endpoint_source_threeHalves ha haD hℓ hℓH hn.1.1 hn.2
  simpa only [show (3/2 : ℝ)⁻¹ = 2/3 by norm_num] using hfit d θ c haspect hc hrank hspec hsource

end Papers.arxiv_2612_42617
