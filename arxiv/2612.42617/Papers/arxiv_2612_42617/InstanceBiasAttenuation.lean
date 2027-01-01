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

public import Papers.arxiv_2612_42617.InstanceStructuredLower

/-! # Bias comparisons at the attenuated fixed signal -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- The measurement attenuation is a contraction, including the representative
that retains the latent coefficient at zero measurement variance. -/
theorem instanceObserved_norm_sq_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (c : ℝ≥0) : ‖sourceObserved d c 1 θ‖^2 ≤ ‖θ‖^2 := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : 0 < (c : ℝ) := hc
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have hs : 0 < d i + (c : ℝ) := add_pos_of_nonneg_of_pos (hd i) hc'
  have hrat := (div_le_one hs).mpr (le_add_of_nonneg_right c.val_nonneg)
  have hnon := div_nonneg (hd i) hs.le
  simp only [sourceObserved, ite_eq_right hc'.ne', diagonalSource_one, WithLp.ofLp_toLp, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ hnon hrat 2)

/-- Both localized bias estimates at any positive regularization level.
The perturbation functional carries the actual coordinate energies of θ. -/
theorem instanceLocalizedNorm_bounds (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (c : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    sourceLocalizedNorm d c r (sourceObserved d c 1 θ) ≤ r*‖θ‖^2 ∧
    ((c : ℝ)/r)^2 * sourceLocalizedNorm d c r (sourceObserved d c 1 θ) ≤
      instancePerturbationRate d θ c := by
  refine ⟨(sourceLocalizedNorm_le_norm d hd c.val_nonneg hr _).trans
    (mul_le_mul_of_nonneg_left (instanceObserved_norm_sq_le d hd θ c) hr.le), ?_⟩
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : 0 < (c : ℝ) := hc
  rw [sourceLocalizedNorm, Finset.mul_sum, instancePerturbationRate]
  apply Finset.sum_le_sum
  intro i _
  let s := d i + (c : ℝ)
  let β := sourceObserved d c 1 θ i
  have hs : 0 < s := add_pos_of_nonneg_of_pos (hd i) hc'
  calc
    ((c : ℝ)/r)^2 * (r^2*β^2/(s+r)) = (c : ℝ)^2 * β^2 / (s+r) := by field_simp
    _ ≤ (c : ℝ)^2*β^2/s := div_le_div_of_nonneg_left (by positivity) hs (by linarith)
    _ = (c : ℝ)^2 * (d i)^2 * (θ i)^2 / s^3 := by
      simp only [β, sourceObserved, ite_eq_right hc'.ne', diagonalSource_one, WithLp.ofLp_toLp]
      change (c : ℝ)^2 * (d i / s * θ i)^2 / s = _
      field_simp [hs.ne']

/-- For at least one iteration the population bias is dominated by the localized
sum. This comparison holds for any observed coefficient and any positive tuning. -/
theorem populationBias_le_localizedNorm {q : ℕ} (hq : 0 < q) (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0) {r : ℝ} (hr : 0 < r) (β : Feature p) :
    sourcePopulationBias q d c r β ≤ sourceLocalizedNorm d c r β := by
  apply Finset.sum_le_sum
  intro i _
  let s := d i + (c : ℝ)
  have hs : 0 ≤ s := add_nonneg (hd i) c.val_nonneg
  have hsr : 0 < s+r := add_pos_of_nonneg_of_pos hs hr
  have hratio := pow_le_of_le_one (div_nonneg hr.le hsr.le)
    ((div_le_one hsr).mpr (le_add_of_nonneg_left hs)) hq.ne'
  calc
    (s*(β i)^2)*((r/(s+r))^q)^2 ≤ (s*(β i)^2)*(r/(s+r))^2 := by gcongr
    _ ≤ ((s+r)*(β i)^2)*(r/(s+r))^2 := by gcongr; linarith
    _ = r^2*(β i)^2/(s+r) := by field_simp

/-- When the tuning is proportional to the measurement variance, one iteration
suffices to bound both bias sums by the signal-specific perturbation rate. -/
theorem instanceBias_at_measurement {q : ℕ} (hq : 0 < q) (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (θ : Feature p) {c : ℝ≥0} (hc : 0 < c) {A : ℝ} (hA : 0 < A) :
    sourcePopulationBias q d c (A*c) (sourceObserved d c 1 θ) ≤ A^2*instancePerturbationRate d θ c ∧
    sourceLocalizedNorm d c (A*c) (sourceObserved d c 1 θ) ≤
      A^2*instancePerturbationRate d θ c := by
  have hc' : 0 < (c : ℝ) := hc
  have h := (instanceLocalizedNorm_bounds d hd θ c (mul_pos hA hc')).2
  have hb := mul_le_mul_of_nonneg_left h (sq_nonneg A)
  rw [← mul_assoc, ← mul_pow, show A*((c : ℝ)/(A*c)) = 1 by field_simp, one_pow, one_mul] at hb
  exact ⟨(populationBias_le_localizedNorm hq d hd c (mul_pos hA hc') _).trans hb, hb⟩

/-- At the clean tuning the observed bias is controlled by the clean latent
spectral sum for all measurement variances. -/
theorem instancePopulationBias_le_clean_sum (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (c : ℝ≥0) {t A : ℝ} (ht : 0 < t) (hA : 1 ≤ A) :
    sourcePopulationBias q d c (A*t) (sourceObserved d c 1 θ) ≤
      A^(2*q) * ∑ i, d i*(θ i)^2*(t/(d i+t))^(2*q) := by
  rw [sourcePopulationBias, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let s := d i + (c : ℝ)
  have hs : 0 ≤ s := add_nonneg (hd i) c.val_nonneg
  have hE : s * (sourceObserved d c 1 θ i)^2 ≤ d i * (θ i)^2 := by
    dsimp only [s]
    rw [add_comm, observed_sq_mul_eigenvalue_eq_instanceEnergy d hd θ c i]
    unfold instanceCoordinateEnergy
    rcases eq_or_lt_of_le hs with h0 | hpos
    · change _ / s ≤ _
      rw [← h0, div_zero]
      exact mul_nonneg (hd i) (sq_nonneg _)
    · apply (div_le_iff₀ hpos).2
      calc (d i)^2*(θ i)^2 = (d i*(θ i)^2)*d i := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right c.val_nonneg)
             (mul_nonneg (hd i) (sq_nonneg _))
  have hr : 0 < A*t := mul_pos (by linarith) ht
  have hat : t ≤ A*t := le_mul_of_one_le_left ht.le hA
  have hfrac : A*t/(s+A*t) ≤ A*(t/(d i+t)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_left hr.le (add_pos_of_nonneg_of_pos (hd i) ht)
    exact add_le_add (le_add_of_nonneg_right c.val_nonneg) hat
  have hpow := pow_le_pow_left₀ (div_nonneg hr.le (add_pos_of_nonneg_of_pos hs hr).le) hfrac (2*q)
  calc
    _ = (s*(sourceObserved d c 1 θ i)^2)*(A*t/(s+A*t))^(2*q) := by rw [← pow_mul]; ring
    _ ≤ (d i*(θ i)^2)*(A*(t/(d i+t)))^(2*q) :=
      mul_le_mul hE hpow (by positivity) (mul_nonneg (hd i) (sq_nonneg _))
    _ = _ := by rw [mul_pow]; ring

end Papers.arxiv_2612_42617
