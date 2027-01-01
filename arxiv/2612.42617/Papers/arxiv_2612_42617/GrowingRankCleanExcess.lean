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
public import Papers.arxiv_2612_42617.CleanExcessMinimaxModel
public import Papers.arxiv_2612_42617.SourceOracleGap
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Minimax comparison with the clean oracle for sublinear finite rank -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

private theorem growingRank_gap_bounds {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)}
    {c : ℕ → ℝ≥0} {a D R ν φlo φhi : ℝ} (σsq : ℝ≥0)
    (ha : 0 < a) (haD : a ≤ D) (hν : 1 ≤ ν) (hR : 0 < R)
    (h : GrowingRankModel S c a D φlo φhi) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((R^2*a^ν/(D+1))*(c n:ℝ)) ≤ minimaxCleanExcessRisk n (S n) ν R (c n) σsq ∧
      ∀ C θ, InOrientedSourceBall (S n) ν R C θ → ENNReal.ofReal (measurementLoss C (c n) θ) ≤
        ENNReal.ofReal ((D^(ν-1)*R^2)*(c n:ℝ)) := by
  filter_upwards [h.nonempty, h.spectrum,
    h.noiseVanishing.eventually_le_const zero_lt_one] with n hne hs hc
  obtain ⟨d,hmem⟩ := hne
  obtain ⟨hband,i,hi⟩ := hs d hmem
  have hd (j) : 0 ≤ d j := (hband j).elim (fun e => e.ge) (fun h => ha.le.trans h.1)
  obtain ⟨C,θ,hθ,hΔ⟩ := exists_source_measurementLoss_ge_of_pivot (R := R) (c n) hmem hd i
    ha hν hR.le hc ((hband i).resolve_left hi.ne')
  refine ⟨(ENNReal.ofReal_le_ofReal hΔ).trans (measurementLoss_le_minimaxCleanExcessRisk hθ), ?_⟩
  intro C θ hsrc
  apply ENNReal.ofReal_le_ofReal (measurementLoss_le_orientedSource
    (c n) hν (ha.le.trans haD) ?_ hsrc)
  intro e he j
  exact ((hs e he).1 j).elim (fun hz => hz.trans_le (ha.le.trans haD)) And.right

/-- Excess risk above the clean oracle, with the infimum over measurable fits. -/
theorem growingRank_minimax_cleanExcess_rate {a D φlo φ ν R : ℝ} (σsq : ℝ≥0)
    (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      GrowingRankModel spectra c a D φlo φ →
      ∀ᶠ n in atTop,
        let rate := ENNReal.ofReal ((classEigenvalueCount (spectra n) a : ℝ)/n + (c n : ℝ))
        let risk := minimaxCleanExcessRisk n (spectra n) ν R (c n) σsq
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m,M,hm,hM,hlearn⟩ := growingRank_minimax_rate σsq ha haD hφlo hφ hν hR hσ
  let k := R^2*a^ν/(D+1)
  let K := D^(ν-1)*R^2
  have hD := ha.trans_le haD
  have hk : 0 < k := by dsimp [k]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min m k/2,K+M,half_pos (lt_min hm hk),add_pos_of_nonneg_of_pos hK hM,?_⟩
  intro dim S c h
  filter_upwards [hlearn S c h, growingRank_gap_bounds σsq ha haD hν hR h,
    h.noiseVanishing.eventually_le_const zero_lt_one] with n hn hgap hc
  let x := (classEigenvalueCount (S n) a : ℝ)/n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  constructor
  · apply cleanExcess_lower_of_two_bounds hx (c n).val_nonneg hm.le hk.le _ hgap.1
    rw [ENNReal.ofReal_mul hm.le]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg (c n :
      ℝ)))) _).trans ?_
    exact hn.1.trans (minimaxLearningRisk_le_minimaxCleanExcessRisk n (S n) ν R (c n) σsq)
  · exact (minimaxCleanExcessRisk_le_add_minimaxLearningRisk hgap.2).trans
      ((add_le_add le_rfl hn.2).trans (cleanExcess_upper_of_penalty_le hx (c n).val_nonneg hM.le hK
        (sq_nonneg _) (by simpa [sq] using mul_le_mul_of_nonneg_left hc (c n).val_nonneg)))

/-- The same filter and tuning also attain minimax excess risk over the clean oracle. -/
theorem growingRank_cleanExcess_printed_tuning (k : ℕ) {a D φlo φ A b ν R : ℝ}
    (σsq : ℝ≥0) (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq)
    (hA : 2 ≤ A) (hAφ : φ / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      GrowingRankModel spectra c a D φlo φ →
      ∀ᶠ n in atTop,
        let maxRank := (classEigenvalueCount (spectra n) a : ℝ)
        let rate := ENNReal.ofReal (maxRank/n + (c n : ℝ))
        let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*maxRank/n)^ν⁻¹) (c n : ℝ)) (b*c n)
        let risk := minimaxCleanExcessRisk n (spectra n) ν R (c n) σsq
        let worst := worstCleanExcessRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m,_,hm,_,htotal⟩ := growingRank_minimax_cleanExcess_rate σsq ha haD hφlo hφ hν hR hσ
  obtain ⟨_,M,_,hM,hlearn⟩ := growingRank_thresholdTikhonov_matching_rate k σsq ha haD hφlo hφ
    hν hR hσ hA hAφ hb hq
  let K := D^(ν-1)*R^2
  have hD := ha.trans_le haD
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨m,K+M,hm,add_pos_of_nonneg_of_pos hK hM,?_⟩
  intro dim S c h
  filter_upwards [htotal S c h,hlearn S c h,growingRank_gap_bounds σsq ha haD hν hR h,
      h.noiseVanishing.eventually_le_const zero_lt_one] with n hn hfit hgap hc
  dsimp only at hfit ⊢
  refine ⟨hn.1,minimaxCleanExcessRisk_le_worstCleanExcessRisk (S n) ν R (c n) σsq
    (measurable_spectralEstimator (measurable_thresholdTikhonov ..)),?_⟩
  exact (worstCleanExcessRisk_le_add_worstLearningRisk hgap.2 _).trans
    ((add_le_add le_rfl hfit.2.2).trans (cleanExcess_upper_of_penalty_le
      (by positivity) (c n).val_nonneg
      hM.le hK (sq_nonneg _) (by simpa [sq] using mul_le_mul_of_nonneg_left hc (c n).val_nonneg)))

open Asymptotics in
/-- Necessary and sufficient precision for preserving the clean rate under each benchmark. -/
theorem growingRank_minimax_risk_precision {a D φlo φ ν R : ℝ} (σsq : ℝ≥0)
    (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq)
    {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0)
    (h : GrowingRankModel S c a D φlo φ) :
    let x := fun n : ℕ => (classEigenvalueCount (S n) a : ℝ)/n
    ((fun n => (minimaxLearningRisk n (S n) ν R (c n) σsq).toReal) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] (fun n => Real.sqrt (x n))) ∧
    ((fun n => (minimaxCleanExcessRisk n (S n) ν R (c n) σsq).toReal) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] x) := by
  intro x
  obtain ⟨m,M,hm,hM,hlearn⟩ := growingRank_minimax_rate σsq ha haD hφlo hφ hν hR hσ
  obtain ⟨l,B,hl,hB,htotal⟩ := growingRank_minimax_cleanExcess_rate σsq ha haD hφlo hφ hν hR hσ
  have hx (n) : 0 ≤ x n := by dsimp [x]; positivity
  have h₁ := isTheta_toReal_of_eventually_ofReal_bounds
    (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) (fun n => x n + (c n : ℝ)^2)
    hm hM (fun n => add_nonneg (hx n) (sq_nonneg _)) (hlearn S c h)
  have h₂ := isTheta_toReal_of_eventually_ofReal_bounds
    (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) (fun n => x n + (c n : ℝ))
    hl hB (fun n => add_nonneg (hx n) (c n).val_nonneg) (htotal S c h)
  have hp := finiteRank_precision_thresholds (fun n => classEigenvalueCount (S n) a) c
  exact ⟨h₁.isBigO_congr_left.trans hp.1,h₂.isBigO_congr_left.trans hp.2⟩

end Papers.arxiv_2612_42617
