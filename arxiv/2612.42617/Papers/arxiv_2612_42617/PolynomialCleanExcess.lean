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

public import Papers.arxiv_2612_42617.CleanExcessMinimaxModel
public import Papers.arxiv_2612_42617.SourceOracleGap
public import Papers.arxiv_2612_42617.PolynomialPrintedTuning
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Polynomial minimax prediction risk above the clean oracle -/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

/-- A single source signal supplies the lower bound. The upper bound holds at
every oriented source signal in the original model. -/
private theorem polynomial_gap_eventually {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)}
    {c : ℕ → ℝ≥0} {a L U R ν φlo φhi : ℝ} (σsq : ℝ≥0)
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hφlo : 0 < φlo) (h : PolynomialModel S c a L U φlo φhi) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((R^2*L^ν/(U+1))*(c n:ℝ)) ≤ minimaxCleanExcessRisk n (S n) ν R (c n) σsq ∧
      ∀ D θ, InOrientedSourceBall (S n) ν R D θ → ENNReal.ofReal (measurementLoss D (c n) θ) ≤
        ENNReal.ofReal ((U^(ν-1)*R^2)*(c n:ℝ)) := by
  have hU := hL.trans_le hLU
  filter_upwards [h.nonempty,h.spectra,h.aspect,h.vanishing.eventually_le_const zero_lt_one]
    with n hne hd haspect hc
  have hp : 0 < p n := by
    have hpos := hφlo.trans_le haspect.1
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hpos
  obtain ⟨D, θ, hs, hΔ⟩ := polynomial_exists_source_measurementLoss_ge
    (c n) hp hL hν hR.le hc hne hd
  refine ⟨(ENNReal.ofReal_le_ofReal hΔ).trans (measurementLoss_le_minimaxCleanExcessRisk hs), ?_⟩
  intro D θ hs
  apply ENNReal.ofReal_le_ofReal (measurementLoss_le_orientedSource (c n) hν hU.le ?_ hs)
  intro d hmem i
  have hi : 1 ≤ ((i.val+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact ((hd d hmem) i).2.trans (mul_le_of_le_one_right hU.le
    (Real.rpow_le_one_of_one_le_of_nonpos hi (by linarith)))

private theorem polynomial_total_upper {x c M K ν : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hc₁ : c ≤ 1) (hM : 0 ≤ M) (hK : 0 ≤ K) (hν : 1 ≤ ν) :
    ENNReal.ofReal (K*c) + ENNReal.ofReal M*ENNReal.ofReal (x+c^(min ν 2)) ≤
      ENNReal.ofReal (K+M)*ENNReal.ofReal (x+c) := by
  exact cleanExcess_upper_of_penalty_le hx hc hM hK (Real.rpow_nonneg hc _)
    (Real.rpow_le_self_of_le_one hc hc₁ (le_min hν one_le_two))

/-- The paper's minimax excess risk above the clean oracle has the polynomial clean
learning term plus the measurement variance. The infimum ranges over all
measurable estimators, and each model's loss includes its own irreducible gap. -/
theorem polynomial_minimax_cleanExcess_rate (σsq : ℝ≥0) {a L U R ν φlo φhi : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), PolynomialModel S c a L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal ((n:ℝ)^(-(a*ν/(a*ν+1)))+(c n:ℝ))
        let risk := minimaxCleanExcessRisk n (S n) ν R (c n) σsq
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ ENNReal.ofReal M*rate := by
  obtain ⟨m,M,hm,hM,hlearn⟩ := polynomial_minimax_rate σsq ha hL hLU hR hν hσ hφlo hφhi
  let k := R^2*L^ν/(U+1)
  let K := U^(ν-1)*R^2
  have hU := hL.trans_le hLU
  have hk : 0 < k := by dsimp [k]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min m k/2,K+M,half_pos (lt_min hm hk),add_pos_of_nonneg_of_pos hK hM,?_⟩
  intro p S c h
  filter_upwards [hlearn S c h, polynomial_gap_eventually σsq ha hL hLU hR hν hφlo h,
    h.vanishing.eventually_le_const zero_lt_one] with n hlearnn hgap hc
  let x := (n:ℝ)^(-(a*ν/(a*ν+1)))
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · apply cleanExcess_lower_of_two_bounds hx (c n).val_nonneg hm.le hk.le _ hgap.1
    rw [ENNReal.ofReal_mul hm.le]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (Real.rpow_nonneg (c n).val_nonneg (min ν 2)))) _).trans ?_
    exact hlearnn.1.trans (minimaxLearningRisk_le_minimaxCleanExcessRisk n (S n) ν R (c n) σsq)
  · exact (minimaxCleanExcessRisk_le_add_minimaxLearningRisk hgap.2).trans
      ((add_le_add le_rfl hlearnn.2).trans (polynomial_total_upper hx
        (c n).val_nonneg hc hM.le hK hν))

/-- The same estimator, at the same printed learning tuning, attains the
polynomial minimax excess risk relative to the clean oracle. -/
theorem polynomial_cleanExcess_printed_tuning (k : ℕ) (σsq : ℝ≥0) {a L U R ν φlo φhi A b : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi) (hA : 2 ≤ A)
    (hAφ : φhi / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 <
      b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), PolynomialModel S c a L U φlo φhi →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal ((n:ℝ)^(-(a*ν/(a*ν+1)))+(c n:ℝ))
        let t := ((σsq:ℝ)/n)^(a/(a*ν+1))
        let f := thresholdTikhonov (k+1) (A*max t (c n:ℝ)) (b*c n)
        let risk := minimaxCleanExcessRisk n (S n) ν R (c n) σsq
        let worst := worstCleanExcessRisk (n:=n) (S n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M*rate := by
  obtain ⟨m,_,hm,_,htotal⟩ := polynomial_minimax_cleanExcess_rate σsq ha hL hLU hR hν hσ hφlo hφhi
  obtain ⟨_,M,_,hM,hlearn⟩ := polynomial_minimax_printed_tuning k σsq ha hL hLU hR hν
    hσ hφlo hφhi hA hAφ hb hq
  let K := U^(ν-1)*R^2
  have hU := hL.trans_le hLU
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨m,K+M,hm,add_pos_of_nonneg_of_pos hK hM,?_⟩
  intro p S c h
  filter_upwards [htotal S c h, hlearn S c h,
    polynomial_gap_eventually σsq ha hL hLU hR hν hφlo h,
      h.vanishing.eventually_le_const zero_lt_one]
    with n hn hlearnn hgap hc
  dsimp only at hlearnn ⊢
  refine ⟨hn.1, minimaxCleanExcessRisk_le_worstCleanExcessRisk (S n) ν R (c n) σsq
    (measurable_spectralEstimator (measurable_thresholdTikhonov ..)), ?_⟩
  exact (worstCleanExcessRisk_le_add_worstLearningRisk hgap.2 _).trans
    ((add_le_add le_rfl hlearnn.2.2).trans
      (polynomial_total_upper (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (c n).val_nonneg hc hM.le hK hν))

open Asymptotics in
/-- Necessary and sufficient measurement precision to preserve the clean
polynomial rate, for each of the two model-level minimax risks. -/
theorem polynomial_minimax_risk_precision (σsq : ℝ≥0) {a L U R ν φlo φhi : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi)
    {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0)
    (h : PolynomialModel S c a L U φlo φhi) :
    let α := a*ν/(a*ν+1)
    let q := min ν 2
    let x := fun n : ℕ => (n : ℝ)^(-α)
    ((fun n => (minimaxLearningRisk n (S n) ν R (c n) σsq).toReal) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-(α/q)))) ∧
    ((fun n => (minimaxCleanExcessRisk n (S n) ν R (c n) σsq).toReal) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] x) := by
  intro α q x
  obtain ⟨m,M,hm,hM,hlearn⟩ := polynomial_minimax_rate σsq ha hL hLU hR hν hσ hφlo hφhi
  obtain ⟨l,B,hl,hB,htotal⟩ := polynomial_minimax_cleanExcess_rate σsq ha hL hLU hR hν hσ hφlo hφhi
  have hx (n : ℕ) : 0 ≤ x n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₁ := isTheta_toReal_of_eventually_ofReal_bounds
    (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) (fun n => x n + (c n : ℝ)^q)
    hm hM (fun n => add_nonneg (hx n) (Real.rpow_nonneg (c n).val_nonneg _)) (hlearn S c h)
  have h₂ := isTheta_toReal_of_eventually_ofReal_bounds
    (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) (fun n => x n + (c n : ℝ))
    hl hB (fun n => add_nonneg (hx n) (c n).val_nonneg) (htotal S c h)
  have hp := polynomial_minimax_precision_thresholds (a:=a) hν c
  exact ⟨h₁.isBigO_congr_left.trans hp.1, h₂.isBigO_congr_left.trans hp.2⟩

end Papers.arxiv_2612_42617
