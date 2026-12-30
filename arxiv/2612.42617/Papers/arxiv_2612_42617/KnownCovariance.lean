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

public import Papers.arxiv_2612_42617.KnownCovarianceRotation
public import Papers.arxiv_2612_42617.KnownCovarianceMoments
public import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # Appendix H. Minimax prediction with a known latent covariance

The spectrum may have zero eigenvalues. The estimator inverts the observed
variances only on coordinates selected by the cutoff. Each selected coordinate
has positive latent variance, even when there is no measurement error.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ} {d : Fin p → ℝ} {ν R D : ℝ}

/-- The squared semiaxis, without the radius factor, in the whitened coordinates. -/
noncomputable def whitenedAxis (d c ν : ℝ) := d^(ν+1) / (d+c)

theorem source_whitened_coordinate (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    (hν : 1 ≤ ν) (w : Feature p) (i : Fin p) :
    (d i + c) * (sourceObserved d c ν w i)^2 = whitenedAxis (d i) c ν * w i^2 := by
  by_cases hz : d i = 0
  · have hp : ν + 1 ≠ 0 := by linarith
    by_cases hc : (c:ℝ) = 0 <;>
      simp [sourceObserved, diagonalSource, whitenedAxis, hz, hc, Real.zero_rpow hp]
  have hi := lt_of_le_of_ne (hd i) (Ne.symm hz)
  have hden : 0 < d i + (c:ℝ) := by positivity
  have ha : (if (c:ℝ) = 0 then (1:ℝ) else d i / (d i + c)) = d i / (d i + c) := by
    split
    · rename_i h
      simp [h,hi.ne']
    · rfl
  have hpow : d i ^ (ν+1) = d i ^ 2 * (d i ^ ((ν-1)/2)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hi.le, ← Real.rpow_natCast (d i) 2, ← Real.rpow_add hi]
    congr 1
    push_cast
    ring
  simp only [sourceObserved,WithLp.ofLp_toLp,diagonalSource,ha,whitenedAxis,hpow]
  field_simp

/-- Retain exactly the axes whose worst possible prediction loss exceeds the
structured rate. This choice uses the known parameters and no source witness. -/
noncomputable def knownCoordinates (n : ℕ) (d : Fin p → ℝ) (c σsq : ℝ≥0) (ν R : ℝ) :=
  Finset.univ.filter fun i => classStructuredRate n {d} c σsq ν R <
    R^2 * whitenedAxis (d i) c ν

/-- The cutoff excludes every direction with zero latent variance, even when
the measurement noise vanishes and the design itself is singular. -/
theorem knownCoordinates_pos (hd : ∀ i, 0 ≤ d i) (hν : 1 ≤ ν)
    (c σsq : ℝ≥0) {i : Fin p} (hi : i ∈ knownCoordinates n d c σsq ν R) : 0 < d i := by
  rcases (hd i).eq_or_lt with hz | hp
  · have hg := (Finset.mem_filter.mp hi).2
    have hr := classStructuredRate_nonneg (n:=n) (Set.singleton_nonempty d) c σsq ν R
    have hpow : ν + 1 ≠ 0 := by linarith
    simp only [whitenedAxis, ← hz, Real.zero_rpow hpow, zero_div, mul_zero] at hg
    exact (not_lt_of_ge hr hg).elim
  · exact hp

theorem knownCoordinates_budget (hd : ∀ i, 0 ≤ d i) (c σsq : ℝ≥0) (hν : 1 ≤ ν) (R : ℝ) :
    (σsq:ℝ) * (knownCoordinates n d c σsq ν R).card / n ≤ classStructuredRate n {d} c σsq ν R := by
  let T := knownCoordinates n d c σsq ν R
  by_cases ht : T.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image T d ht
    have hcount : T.card ≤ eigenvalueCountAt d (d i) := by
      apply Finset.card_le_card
      exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin j hj⟩
    have hle := structuredRateAt_le_classStructuredRate (n:=n) (Set.mem_singleton d) c σsq ν R
      (knownCoordinates_pos hd hν c σsq hi)
    have hgt := (Finset.mem_filter.mp hi).2
    unfold whitenedAxis at hgt
    rw [← mul_div_assoc] at hgt
    have hc := (min_le_iff.mp hle).resolve_left (not_le.mpr hgt)
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) σsq.val_nonneg) (Nat.cast_nonneg _)) hc
  · rw [show knownCoordinates n d c σsq ν R = ∅ from Finset.not_nonempty_iff_eq_empty.mp ht]
    simpa using classStructuredRate_nonneg (n:=n) (Set.singleton_nonempty d) c σsq ν R

private theorem energy_sum_le (w : Feature p) (hw : ‖w‖ ≤ R) {M : ℝ} (hM : 0 ≤ M)
    {f : Fin p → ℝ} (hf : ∀ i, f i ≤ M * (w i) ^ 2) :
    ∑ i, f i ≤ M * R^2 := by
  calc
    _ ≤ ∑ i, M * w i ^ 2 := Finset.sum_le_sum fun i _ => hf i
    _ = M * ‖w‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    _ ≤ M * R ^ 2 := by gcongr

theorem knownCoordinates_omitted (hd : ∀ i, 0 ≤ d i) (hR : 0 < R)
    (c σsq : ℝ≥0) (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R) :
    (∑ i, if i ∈ knownCoordinates n d c σsq ν R then 0 else
       (d i + c) * (sourceObserved d c ν w i)^2) ≤ classStructuredRate n {d} c σsq ν R := by
  let r := classStructuredRate n {d} c σsq ν R
  have hr : 0 ≤ r := classStructuredRate_nonneg (Set.singleton_nonempty d) c σsq ν R
  have hm : 0 ≤ r/R^2 := by positivity
  apply le_trans _ (div_mul_cancel₀ r (sq_pos_of_pos hR).ne').le
  apply energy_sum_le w hw hm
  intro i
  split
  · positivity
  · rename_i hi
    rw [source_whitened_coordinate hd c hν]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (sq_pos_of_pos hR),mul_comm]
    exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem known_signal_energy (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i ≤ D)
    (hν : 1 ≤ ν) (c : ℝ≥0) (w : Feature p) (hw : ‖w‖ ≤ R) :
    quadraticLoss (diagonal (fun i => d i + (c:ℝ))) (sourceObserved d c ν w) ≤
      (max 0 D)^ν * R^2 := by
  rw [diagonal_energy]
  apply energy_sum_le w hw (by positivity)
  intro i
  rw [source_whitened_coordinate hd c hν]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hz : d i = 0
  · have hp : ν + 1 ≠ 0 := by linarith
    simp only [whitenedAxis, hz, Real.zero_rpow hp, zero_div]
    positivity
  have hi := lt_of_le_of_ne (hd i) (Ne.symm hz)
  unfold whitenedAxis
  rw [Real.rpow_add_one hi.ne', div_le_iff₀ (add_pos_of_pos_of_nonneg hi c.coe_nonneg)]
  exact mul_le_mul (Real.rpow_le_rpow hi.le ((hD i).trans (le_max_right ..)) (by linarith))
    (le_add_of_nonneg_right c.coe_nonneg) hi.le
      (by positivity)

/-- The estimator restricted to the selected coordinates in the known eigenbasis. -/
noncomputable def knownCovarianceEstimator (n : ℕ) (d : Fin p → ℝ) (U : Covariance p)
    (ν R : ℝ) (c σsq : ℝ≥0) : ObservedTraining n p → Feature p :=
  linearResponseFit (inKnownBasis U (populationWeights (fun i => d i + (c:ℝ))
    (knownCoordinates n d c σsq ν R)))

/-- Uniform upper constant, independent of the spectrum, orientation, dimension,
measurement error and sample size. -/
noncomputable def knownCovarianceFactor (D ν R : ℝ) (σsq : ℝ≥0) : ℝ :=
  1 + (2 * ((max 0 D)^ν * R^2) +
    ((σsq:ℝ) + max 0 D * ((max 0 D)^(ν-1)*R^2))) / σsq

theorem knownCovariance_upper (hn : 0 < n) (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i ≤ D)
    (U : Covariance p) (hU : U * Uᵀ = 1) (hν : 1 ≤ ν) (hR : 0 < R)
    (c σsq : ℝ≥0) (hσ : 0 < σsq) :
    fixedCovarianceWorstRisk d U ν R c σsq (knownCovarianceEstimator n d U ν R c σsq) ≤
      ENNReal.ofReal (knownCovarianceFactor D ν R σsq * classStructuredRate n {d} c σsq ν R) := by
  let T := knownCoordinates n d c σsq ν R
  let s := fun i => d i + (c:ℝ)
  let A := populationWeights (n:=n) s T
  have hA : Measurable A := measurable_populationWeights s T
  have hs : ∀ i, 0 ≤ s i := fun i => add_nonneg (hd i) c.val_nonneg
  have hsT : ∀ i ∈ T, 0 < s i := fun i hi =>
    add_pos_of_pos_of_nonneg (knownCoordinates_pos hd hν c σsq hi) c.val_nonneg
  have hK := posSemidef_diagonal_iff.mpr hd
  refine iSup_le fun w => iSup_le fun hw => iSup_le fun μ => iSup_le fun hμ => ?_
  let θ := diagonalSource d ν w
  let β := sourceObserved d c ν w
  let v := if c = 0 then (σsq:ℝ) else σsq + measurementLoss (diagonal d) c θ
  obtain ⟨hv,hv'⟩ := source_residualVariance_bounds d hd hD hν w hw c σsq
  refine (inKnownBasis_risk_le hK U hU c σsq θ hA hμ).trans ?_
  have he : modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n (diagonal d) c σsq) θ)
      (diagonal d) c θ (linearResponseFit A) =
      ∫⁻ X, ENNReal.ofReal (quadraticLoss (diagonal s) (linearResponseBias A β X) +
        v * (diagonal s * (A X * (A X)ᵀ)).trace) ∂gaussianRows n (diagonal s) := by
    have hadm := gaussianLatentLaw_admissible n (diagonal d) c σsq
    by_cases hz : c = 0
    · subst c
      rw [noiselessLinearResponseRisk hK hadm θ hA]
      simp [v,s,β,θ]
    · have hc := pos_iff_ne_zero.mpr hz
      have hcov : observedCovariance (diagonal d) c = diagonal s := by
        rw [observedCovariance_diagonal]
        simp only [s, add_comm]
      rw [modelLearningRisk_of_pos _ _ hc,observedLinearResponseRisk hK hc hadm θ hA,hcov]
      simp only [v,hz,ite_false,β,θ,sourceObserved_eq_predictive d hd hc]
  rw [he]
  apply (populationWeights_expected_bound hn hs T hsT β hv).trans
  apply ENNReal.ofReal_le_ofReal
  let r := classStructuredRate n {d} c σsq ν R
  let M := 2 * ((max 0 D)^ν * R^2) + ((σsq:ℝ) + max 0 D * ((max 0 D)^(ν-1)*R^2))
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hM : 0 ≤ M := by unfold M; positivity
  have henergy : 2 * quadraticLoss (diagonal s) β + v ≤ M :=
    add_le_add (mul_le_mul_of_nonneg_left (known_signal_energy hd hD hν c w hw) (by norm_num)) hv'
  change _ ≤ (1 + M / σsq) * r
  rw [add_mul 1 (M / σsq) r, one_mul]
  refine add_le_add (knownCoordinates_omitted (n:=n) hd hR c σsq hν w hw) ?_
  · calc
      _ ≤ M * T.card / n := by gcongr
      _ = M / σsq * ((σsq:ℝ)*T.card/n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (knownCoordinates_budget hd c σsq hν R)
        (by positivity)
/-- Proposition H.1 for any nonnegative spectrum with explicit constants. The middle bound
exhibits a single measurable estimator for all source witnesses and noise laws. -/
theorem knownCovariance_minimax_matching_rate (hn : 0 < n) (hd : ∀ i, 0 ≤ d i)
    (hD : ∀ i, d i ≤ D) (U : Covariance p) (hU : U * Uᵀ = 1)
    (hν : 1 ≤ ν) (hR : 0 < R) (c σsq : ℝ≥0) (hσ : 0 < σsq) :
    let r := classStructuredRate n {d} c σsq ν R
    let risk := knownCovarianceMinimaxRisk n d U ν R c σsq
    let fit := knownCovarianceEstimator n d U ν R c σsq
    ENNReal.ofReal (3/128 * r) ≤ risk ∧
    risk ≤ fixedCovarianceWorstRisk d U ν R c σsq fit ∧
    fixedCovarianceWorstRisk d U ν R c σsq fit ≤
      ENNReal.ofReal (knownCovarianceFactor D ν R σsq * r) := by
  refine ⟨knownCovariance_lower hd U hU hν hR.le c σsq hσ hn, ?_,
    knownCovariance_upper hn hd hD U hU hν hR c σsq hσ⟩
  exact iInf_le_of_le _ (iInf_le_of_le (measurable_linearResponseFit
    (measurable_inKnownBasis U (measurable_populationWeights _ _))) le_rfl)

end Papers.arxiv_2612_42617
