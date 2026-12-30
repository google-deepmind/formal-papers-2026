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

public import Papers.arxiv_2612_42617.InstanceBiasShell
public import Papers.arxiv_2612_42617.InstanceBiasDyadic
public import Papers.arxiv_2612_42617.InstanceBiasAttenuation

/-! # Population bias sums for a fixed signal

Scale regularity bounds the source energy in each band of comparable eigenvalues.
The population norm controls directions above the range of scale regularity.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem large_eigenvalue_bias_le {ν t t₂ x : ℝ} {q : ℕ}
    (ht : 0 < t) (htt : t ≤ t₂) (hx : t₂ ≤ x) (hν : 1 ≤ ν) (hq : ν ≤ (2 * q : ℕ)) :
    x*(t/(x+t))^(2*q) ≤ t^ν*t₂^(1-ν) := by
  have hx₀ : 0 < x := ht.trans_le (htt.trans hx)
  have hratio : t/x ≤ 1 := (div_le_one hx₀).mpr (htt.trans hx)
  have hpow := Real.rpow_le_rpow_of_exponent_ge (div_pos ht hx₀) hratio hq
  rw [Real.rpow_natCast] at hpow
  have h₁ : t/(x+t) ≤ t/x := div_le_div_of_nonneg_left ht.le hx₀ (by linarith)
  calc
    x*(t/(x+t))^(2*q) ≤ x*(t/x)^(2*q) := by gcongr
    _ ≤ x*(t/x)^ν := mul_le_mul_of_nonneg_left hpow hx₀.le
    _ = t^ν*x^(1-ν) := by
      rw [Real.div_rpow ht.le hx₀.le, Real.rpow_sub hx₀, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (ht.trans_le htt) hx
        (by linarith)) (Real.rpow_nonneg ht.le _)
/-- A zero eigenvalue contributes zero even when the noiseless coefficient
retains a component in its null space. -/
private theorem bias_outside_scale_range (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {ν t t₂ : ℝ} {q : ℕ} (ht : 0 < t) (htt : t ≤ t₂)
    (hν : 1 ≤ ν) (hq : ν ≤ (2 * q : ℕ)) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ (0 < d i ∧ d i ≤ t₂)),
        d i*(θ i)^2*(t/(d i+t))^(2*q) ≤ (t^ν*t₂^(1-ν))*‖θ‖^2 := by
  classical
  let T := Finset.univ.filter (fun i => ¬ (0 < d i ∧ d i ≤ t₂))
  have hcoef : 0 ≤ t^ν*t₂^(1-ν) := mul_nonneg (Real.rpow_nonneg ht.le _)
    (Real.rpow_nonneg (ht.le.trans htt) _)
  calc
    _ ≤ ∑ i ∈ T, (t^ν*t₂^(1-ν))*(θ i)^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rcases (hd i).eq_or_lt with h | h
      · simp only [← h, zero_mul]
        exact mul_nonneg hcoef (sq_nonneg _)
      · have hi₂ : t₂ ≤ d i := le_of_lt (lt_of_not_ge fun h₂ =>
          (Finset.mem_filter.mp hi).2 ⟨h, h₂⟩)
        simpa only [mul_right_comm (d i) ((θ i)^2)] using
          (mul_le_mul_of_nonneg_right (large_eigenvalue_bias_le ht htt hi₂ hν hq) (sq_nonneg (θ i)))
    _ ≤ ∑ i, (t^ν*t₂^(1-ν))*(θ i)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ T) (fun i _ _ => mul_nonneg hcoef (sq_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
/-- The clean residual sum in the paper's instance sum lemma. The constant is chosen
before the dimension, spectrum, signal and regularization scale. -/
theorem instance_cleanBias_sum_le {ν L H B t₂ : ℝ} {q : ℕ} (hν : 1 < ν)
    (hq : ν < (2 * q : ℕ)) (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₂ : 0 < t₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ} (d : Fin p → ℝ) (θ : Feature p) {ℓ t : ℝ},
      (∀ i, 0 ≤ d i) → TwoSidedInstanceSource d θ ν ℓ H B →
      HasScaleRegularity {d} L t₂ → 0 < t → t ≤ t₂ →
      ∑ i, d i*(θ i)^2*(t/(d i+t))^(2*q) ≤ K*t^ν := by
  obtain ⟨C, hC, hsum⟩ := dyadic_bias_sum_bound (zero_lt_one.trans hν) hq
  let D := 2*L*H*(2:ℝ)^ν
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ t₂^(1-ν) := Real.rpow_nonneg ht₂.le _
  refine ⟨C*D+t₂^(1-ν)*B^2+1, by positivity, ?_⟩
  intro p d θ ℓ t hd hs hscale ht htt
  classical
  let e := fun i => d i*(θ i)^2*(t/(d i+t))^(2*q)
  let S := Finset.univ.filter fun i => 0 < d i ∧ d i ≤ t₂
  have hsmall := hsum S d e ht hD (fun i hi => (Finset.mem_filter.mp hi).2.1)
    (fun x hx T hT hband => by
      have h := instanceBias_shell hs hscale hL hx ht q T (fun i hi =>
        ⟨(hband i hi).1, (hband i hi).2, (Finset.mem_filter.mp (hT hi)).2.2⟩)
      dsimp only [e,D]
      simpa only [Real.mul_rpow (show (0:ℝ) ≤ 2 by norm_num) hx.le, mul_assoc] using h)
  have hnorm : ‖θ‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hs.norm_lt.le 2
  have hlarge := bias_outside_scale_range d hd θ ht htt hν.le hq.le
  have htν := Real.rpow_nonneg ht.le ν
  calc
    _ = (∑ i ∈ S, e i) + ∑ i ∈ Finset.univ.filter (fun i => ¬ (0 < d i ∧ d i ≤ t₂)), e i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ e).symm
    _ ≤ C*D*t^ν + (t^ν*t₂^(1-ν))*B^2 := add_le_add hsmall
      (hlarge.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg htν hR)))
    _ ≤ _ := by
      linarith only [htν]
/-- At the paper's tuning, the population prediction bias is bounded by the
structured rate plus the perturbation rate of the particular signal. This
finite statement also covers zero measurement noise. -/
theorem instancePopulationBias_at_tuning {ν L H B t₂ A : ℝ} {q : ℕ} (hν : 1 < ν)
    (hq : ν < (2 * q : ℕ)) (hL : 0 ≤ L) (hH : 0 ≤ H) (ht₂ : 0 < t₂) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (θ : Feature p)
      (c σsq : ℝ≥0) {ℓ t : ℝ}, (∀ i, 0 ≤ d i) → TwoSidedInstanceSource d θ ν ℓ H B →
      HasScaleRegularity {d} L t₂ → 0 < t → t ≤ t₂ → t = cleanCrossoverScale n {d} 1 ν σsq →
      sourcePopulationBias q d c (A*max t (c:ℝ)) (sourceObserved d c 1 θ) ≤
        K*(classStructuredRate n {d} c σsq ν 1 + instancePerturbationRate d θ c) := by
  obtain ⟨C, hC, hclean⟩ := instance_cleanBias_sum_le (B := B) hν hq hL hH ht₂
  let J := 2*(2:ℝ)^(ν+1)
  let K := A^(2*q)*C*J+A^2
  have hA₀ := zero_lt_one.trans_le hA
  have hJ : 0 < J := by dsimp [J]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro p n d θ c σsq ℓ t hd hs hscale ht htt hdef
  let S := classStructuredRate n {d} c σsq ν 1
  let W := instancePerturbationRate d θ c
  have hS : 0 ≤ S := classStructuredRate_nonneg (singleton_nonempty d) _ _ _ _
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => by
    dsimp [instancePerturbationRate]; positivity [hd i])
  by_cases hc : (c:ℝ) ≤ t
  · rw [max_eq_left hc]
    have hcross : t^ν ≤ J*S := by
      simpa only [one_pow, one_mul] using crossover_clean_le_classStructuredRate
        (singleton_nonempty d) c σsq (zero_lt_one.trans hν).le ht hdef hc
    calc
      _ ≤ A^(2*q)*(∑ i, d i*(θ i)^2*(t/(d i+t))^(2*q)) :=
        instancePopulationBias_le_clean_sum q d hd θ c ht hA
      _ ≤ A^(2*q)*(C*(J*S)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA₀.le _)
        exact (hclean d θ hd hs hscale ht htt).trans (mul_le_mul_of_nonneg_left hcross hC.le)
      _ = (A^(2*q)*C*J)*S := by ring
      _ ≤ K*(S+W) := mul_le_mul (le_add_of_nonneg_right (sq_nonneg A))
        (le_add_of_nonneg_right hW) hS hK.le
  · have htc := lt_of_not_ge hc
    have hqpos : 0 < q := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hq
      norm_num at hq
      linarith
    rw [max_eq_right htc.le]
    have hnoise := (instanceBias_at_measurement hqpos d hd θ (ht.trans htc) hA₀).1
    exact hnoise.trans (mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ A^(2*q)*C*J))
      (le_add_of_nonneg_left hS) hW hK.le)

end Papers.arxiv_2612_42617
