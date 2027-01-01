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
public import Papers.arxiv_2612_42617.PolynomialTuningCrossover

/-! # The estimator at the printed polynomial tuning -/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

/-- The risk of the same estimator can only increase on enlarging the class
of spectra and the source-ball radius. The training law for each fixed model
is unaffected by this comparison. -/
theorem worstLearningRisk_mono_spectra_radius {n p : ℕ} {S T : Set (Fin p → ℝ)}
    {R R' : ℝ} (hST : S ⊆ T) (hRR : R ≤ R') (ν : ℝ) (c σsq : ℝ≥0)
    (fit : ObservedTraining n p → Feature p) :
    worstLearningRisk S ν R c σsq fit ≤ worstLearningRisk T ν R' c σsq fit := by
  refine iSup_le fun D => iSup_le fun θ => iSup_le fun h => iSup_le fun μ => iSup_le fun hμ => ?_
  obtain ⟨d,hd,hpos,U,w,horth,hw,heq,hθ⟩ := h
  exact modelLearningRisk_le_worstLearningRisk
    ⟨d,hST hd,hpos,U,w,horth,hw.trans hRR,heq,hθ⟩ hμ fit

/-- The minimax risk and the thresholded iterated Tikhonov estimator at the paper's
literal polynomial tuning both have the sum of the clean and measurement
rates. The comparison constants precede the dimensions, classes and noise. -/
theorem polynomial_minimax_printed_tuning (k : ℕ) (σsq : ℝ≥0) {a L U R ν φlo φhi A b : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi) (hA : 2 ≤ A)
    (hAφ : φhi / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), PolynomialModel S c a L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal ((n:ℝ)^(-(a*ν/(a*ν+1)))+(c n:ℝ)^(min ν 2))
        let t := ((σsq:ℝ)/n)^(a/(a*ν+1))
        let f := thresholdTikhonov (k+1) (A*max t (c n:ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        let worst := worstLearningRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M*rate := by
  obtain ⟨R', U', hRR, hR', hUU, haux⟩ := polynomial_tuning_class_sequence
    (zero_lt_one.trans ha) hL hLU hR (zero_lt_one.trans_le hν) (show 0<(σsq:ℝ) from hσ) hφlo
  obtain ⟨m, _, hm, _, hlow⟩ := polynomial_minimax_at_crossover k σsq ha hL hLU hR hν
    hσ hφlo hφhi hA hAφ hb hq
  obtain ⟨_, M, _, hM, hupp⟩ := polynomial_minimax_at_crossover k σsq ha hL (hLU.trans hUU) hR' hν
    hσ hφlo hφhi hA hAφ hb hq
  refine ⟨m,M,hm,hM,?_⟩
  intro p S c hS
  obtain ⟨T,hST,hne,hspec,ht⟩ := haux S (hS.aspect.mono fun _ h => h.1) hS.nonempty hS.spectra
  have hT : PolynomialModel T c a L U' φlo φhi := ⟨hS.aspect,hS.vanishing,hne,hspec⟩
  filter_upwards [hlow S c hS, hupp T c hT, hST, ht] with n hln hun hsub heq
  dsimp only at hun ⊢
  rw [heq] at hun
  let f := thresholdTikhonov (k+1) (A*max (((σsq:ℝ)/n)^(a/(a*ν+1))) (c n:ℝ)) (b*c n)
  exact ⟨hln.1, minimaxLearningRisk_le_worstLearningRisk _ _ _ (measurable_spectralEstimator
      (measurable_thresholdTikhonov ..)),
    (worstLearningRisk_mono_spectra_radius hsub hRR ν (c n) σsq
      (spectralEstimator f)).trans hun.2.2⟩

end Papers.arxiv_2612_42617
