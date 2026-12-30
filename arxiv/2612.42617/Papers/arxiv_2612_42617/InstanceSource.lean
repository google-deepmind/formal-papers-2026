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

public import Papers.arxiv_2612_42617.SourceBiasBounds
public import Papers.arxiv_2612_42617.DiagonalBias

/-! # The two-sided source condition at a fixed instance -/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The paper's two-sided source condition in a chosen clean covariance eigenbasis.
The constants are fixed across samples when this predicate is imposed on a sequence.
Only the norm bound restricts coordinates at zero eigenvalues. -/
structure TwoSidedInstanceSource (d : Fin p → ℝ) (θ : Feature p)
    (ν lower upper normBound : ℝ) : Prop where
  smoothness : 1 < ν
  positiveLower : 0 < lower
  ordered : lower ≤ upper
  norm_lt : ‖θ‖ < normBound
  energy : ∀ i, 0 < d i →
    lower * (d i)^ν / eigenvalueCountAt d (d i) ≤ d i * (θ i)^2 ∧
    d i * (θ i)^2 ≤ upper * (d i)^ν / eigenvalueCountAt d (d i)

/-- The signal-dependent perturbation term in the fixed-instance rate. -/
noncomputable def instancePerturbationRate (d : Fin p → ℝ) (θ : Feature p) (c : ℝ≥0) : ℝ :=
  ∑ i, (c : ℝ)^2 * (d i)^2 * (θ i)^2 / (d i+c)^3

/-- Replacing the coordinate energies by their two-sided spectral profile yields
a sum that counts repeated eigenvalues with their full threshold multiplicities. -/
noncomputable def instancePerturbationSpectrum (d : Fin p → ℝ) (ν : ℝ) (c : ℝ≥0) : ℝ :=
  ∑ i, (c : ℝ)^2 * (d i)^(ν+1) / ((d i+c)^3 * eigenvalueCountAt d (d i))

@[simp] theorem instancePerturbationRate_zero (d : Fin p → ℝ) (θ : Feature p) :
    instancePerturbationRate d θ 0 = 0 := by simp [instancePerturbationRate]

/-- At positive noise the coordinate sum is exactly the inverse-covariance
quadratic form at the observed regression coefficient. -/
theorem instancePerturbationRate_eq_quadraticLoss (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {c : ℝ≥0} (hc : 0 < c) :
    instancePerturbationRate d θ c =
      (c : ℝ)^2 * quadraticLoss (observedCovariance (diagonal d) c)⁻¹
        (predictiveCoefficient (diagonal d) c θ) := by
  rw [diagonalCutoffPenalty_eq_sum d hd hc, instancePerturbationRate]
  have hpos (i : Fin p) : 0 < (c : ℝ) + d i := add_pos_of_pos_of_nonneg hc (hd i)
  have hinv : (diagonal fun i => (c : ℝ) + d i)⁻¹ = diagonal fun i => ((c : ℝ) + d i)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hpos i).ne')
  apply Finset.sum_congr rfl
  intro i _
  simp only [predictiveCoefficient, observedCovariance_diagonal, hinv, diagonal_mul_diagonal,
    mulVec_diagonal, WithLp.ofLp_toLp]
  rw [add_comm (d i)]
  field_simp [(hpos i).ne']

/-- The fixed-instance functional is bounded on both sides by the spectrum-only
sum, with exactly the two source constants. -/
theorem instancePerturbationRate_bounds {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i)
    {θ : Feature p} {ν lower upper B : ℝ} (h : TwoSidedInstanceSource d θ ν lower upper B)
    (c : ℝ≥0) :
    lower * instancePerturbationSpectrum d ν c ≤ instancePerturbationRate d θ c ∧
    instancePerturbationRate d θ c ≤ upper * instancePerturbationSpectrum d ν c := by
  let S (i : Fin p) := (c : ℝ)^2 * (d i)^(ν+1) / ((d i+c)^3 * eigenvalueCountAt d (d i))
  let W (i : Fin p) := (c : ℝ)^2 * (d i)^2 * (θ i)^2 / (d i+c)^3
  have hterm (i : Fin p) : lower * S i ≤ W i ∧ W i ≤ upper * S i := by
    rcases eq_or_lt_of_le (hd i) with heq | hi
    · simp [S, W, ← heq, Real.zero_rpow (show ν+1 ≠ 0 by linarith [h.smoothness])]
    let w := (c : ℝ)^2 * d i / (d i+c)^3
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hS (q : ℝ) : q*S i = w*(q*d i^ν / eigenvalueCountAt d (d i)) := by
      dsimp only [S, w]
      rw [Real.rpow_add_one hi.ne', div_mul_eq_div_div]
      ring
    have hW : W i = w*(d i*(θ i)^2) := by dsimp only [W, w]; ring
    rw [hS, hS, hW]
    exact ⟨mul_le_mul_of_nonneg_left (h.energy i hi).1 hw,
      mul_le_mul_of_nonneg_left (h.energy i hi).2 hw⟩
  change lower * (∑ i, S i) ≤ ∑ i, W i ∧ (∑ i, W i) ≤ upper * ∑ i, S i
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (hterm i).1, Finset.sum_le_sum fun i _ => (hterm i).2⟩

/-- The variance-weighted squared target coefficient in a population eigenvector. -/
noncomputable def instanceCoordinateEnergy (d : Fin p → ℝ) (θ :
    Feature p) (c : ℝ≥0) (i : Fin p) : ℝ :=
  (d i)^2 * (θ i)^2 / (d i+c)

private theorem instance_source_factor_mono {x t ν c : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (hν : 0 ≤ ν) (hc : 0 ≤ c) : t^(ν+1)/(t+c) ≤ x^(ν+1)/(x+c) := by
  have hx := ht.trans_le htx
  have hrat : t/(t+c) ≤ x/(x+c) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right htx hc]
  rw [Real.rpow_add_one ht.ne', Real.rpow_add_one hx.ne', mul_div_assoc, mul_div_assoc]
  exact mul_le_mul (Real.rpow_le_rpow ht.le htx hν) hrat (by positivity) (by positivity)

private theorem active_coordinateEnergy_lower {d : Fin p → ℝ} {θ : Feature p} {ν L H B : ℝ}
    (h : TwoSidedInstanceSource d θ ν L H B) (c : ℝ≥0) {t : ℝ} (ht : 0 < t)
    {i : Fin p} (hi : t ≤ d i) :
    L * (t^(ν+1)/(t+c)) / eigenvalueCountAt d t ≤ instanceCoordinateEnergy d θ c i := by
  have hdi := ht.trans_le hi
  have hcard : 0 < eigenvalueCountAt d (d i) := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hcount := eigenvalueCountAt_antitone d hi
  have hscalar := instance_source_factor_mono ht hi
    (by linarith [h.smoothness] : 0 ≤ ν) c.val_nonneg
  calc
    _ ≤ L * (d i^(ν+1)/(d i+c)) / eigenvalueCountAt d (d i) := by
      apply div_le_div₀
      · positivity [h.positiveLower]
      · exact mul_le_mul_of_nonneg_left hscalar h.positiveLower.le
      · exact_mod_cast hcard
      · exact_mod_cast hcount
    _ = (d i / (d i+c)) * (L * (d i)^ν / eigenvalueCountAt d (d i)) := by
      rw [Real.rpow_add_one hdi.ne']; ring
    _ ≤ (d i / (d i+c)) * (d i * (θ i)^2) :=
      mul_le_mul_of_nonneg_left (h.energy i hdi).1 (by positivity)
    _ = _ := by unfold instanceCoordinateEnergy; ring

/-- Deterministic structured lower bound for any vector of real gains.
The bias and variance comparison with the actual estimator risk is a separate step.
Here the structured rate uses radius one, as in the paper's fixed-instance definition. -/
theorem instanceStructuredRate_le_coordinateGainLoss {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i)
    {θ : Feature p} {ν L H B : ℝ} (h : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (g : Fin p → ℝ) :
    (min L 1 / 2) * classStructuredRate n {d} c σsq ν 1 ≤
      ∑ i, (instanceCoordinateEnergy d θ c i * (1-g i)^2 + ((σsq : ℝ)/n)*(g i)^2) := by
  let v := (σsq : ℝ)/n
  let f (i : Fin p) := instanceCoordinateEnergy d θ c i*(1-g i)^2 + v*(g i)^2
  let m := min L 1
  have hm : 0 < m := lt_min h.positiveLower zero_lt_one
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hf (i : Fin p) : 0 ≤ f i := by
    dsimp only [f, instanceCoordinateEnergy]
    positivity [hd i]
  change (m/2) * classStructuredRate n {d} c σsq ν 1 ≤ ∑ i, f i
  rw [mul_comm, ← le_div_iff₀ (half_pos hm)]
  apply csSup_le
  · exact ⟨_, d, Set.mem_singleton d, 1, one_pos, rfl⟩
  rintro _ ⟨e, he, t, ht, rfl⟩
  obtain rfl : e = d := he
  apply (le_div_iff₀ (half_pos hm)).mpr
  let T := Finset.univ.filter (fun i => t ≤ e i)
  let N : ℝ := T.card
  let A := t^(ν+1)/(t+c)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  unfold structuredRateAt
  rw [one_pow, one_mul, show (σsq : ℝ) * (T.card : ℝ)/n = v*N by dsimp [v,N]; ring]
  change min A (v*N) * (m/2) ≤ ∑ i, f i
  by_cases hzero : N = 0
  · simp [hzero, min_eq_right hA, Finset.sum_nonneg fun i _ => hf i]
  have hNp := lt_of_le_of_ne hN (Ne.symm hzero)
  let w := m * min A (v*N) / N
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwa : w ≤ L * A / N := by
    apply div_le_div_of_nonneg_right _ hN
    exact mul_le_mul (min_le_left ..) (min_le_left ..) (le_min hA
      (mul_nonneg hv hN)) h.positiveLower.le
  have hwv : w ≤ v := by
    apply (div_le_iff₀ hNp).2
    calc m * min A (v*N) ≤ 1 * (v*N) := mul_le_mul (min_le_right ..) (min_le_right ..)
           (le_min hA (mul_nonneg hv hN)) zero_le_one
         _ = _ := one_mul _
  have hactive (i : Fin p) (hi : i ∈ T) : w/2 ≤ f i := by
    have hwα := hwa.trans (active_coordinateEnergy_lower h c ht (Finset.mem_filter.mp hi).2)
    calc
      w/2 ≤ w*(1-g i)^2 + w*(g i)^2 := by
        nlinarith [mul_nonneg hw (sq_nonneg (2*g i-1))]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hwα (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hwv (sq_nonneg _))
  calc
    _ = N * (w/2) := by dsimp [w]; field_simp
    _ = ∑ _i ∈ T, w/2 := by simp [N]
    _ ≤ ∑ i ∈ T, f i := Finset.sum_le_sum hactive
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => hf i

end Papers.arxiv_2612_42617
