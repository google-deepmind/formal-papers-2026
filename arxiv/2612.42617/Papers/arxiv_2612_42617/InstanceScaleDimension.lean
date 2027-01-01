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

public import Papers.arxiv_2612_42617.BiasCutoffRegimes

/-! # Effective-dimension bounds for the instance scale split -/

@[expose] public section

open Filter Matrix
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- When the effective dimension at `c` is small, few eigenvalues can exceed
the lower threshold `t^(1/8) c`. -/
theorem instance_lowDimension_count_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {t c : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c) (hn : 0 < n)
    (hlow : effectiveDimension (diagonal d) c ≤ (n : ℝ) * t ^ (1 / 4 : ℝ)) :
    (eigenvalueCountAt d (t ^ (1/8 : ℝ) * c) : ℝ) / n ≤ 2 * t ^ (1/8 : ℝ) := by
  classical
  let a := t ^ (1/8 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have ha₁ : a ≤ 1 := Real.rpow_le_one ht.le ht₁ (by norm_num)
  have hpow : t ^ (1/4 : ℝ) = a*a := by
    dsimp [a]
    rw [← Real.rpow_add ht]
    norm_num
  have hcount : a * eigenvalueCountAt d (a*c) ≤ 2 * effectiveDimension (diagonal d) c := by
    rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hc,
      trace_whitenedPopulation_diagonal d hd hc]
    have hcard : (eigenvalueCountAt d (a*c) : ℝ) =
        ∑ i, if a*c ≤ d i then (1 : ℝ) else 0 := by simp [eigenvalueCountAt, Finset.sum_boole]
    rw [hcard, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · rw [mul_one, ← mul_div_assoc, le_div_iff₀ (add_pos_of_nonneg_of_pos (hd i) hc)]
      nlinarith [mul_le_mul_of_nonneg_right ha₁ (hd i)]
    · simp only [mul_zero]
      positivity [hd i]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change (eigenvalueCountAt d (a*c) : ℝ) / n ≤ 2*a
  apply (div_le_iff₀ hn').mpr
  apply le_of_mul_le_mul_left (a := a) _ ha
  calc a * eigenvalueCountAt d (a*c) ≤ 2 * effectiveDimension (diagonal d) c := hcount
    _ ≤ 2 * ((n : ℝ) * t ^ (1/4 : ℝ)) := by gcongr
    _ = a * (2*a*n) := by rw [hpow]; ring

/-- Above the effective-dimension threshold, the measurement level is at most
a fixed multiple of `tₙ^(ν+3/4)`, uniformly over all positive levels at each
sample size. Only the clean dimension assumption at twice the crossover enters. -/
theorem instance_highDimension_eventually_scale_le {dim : ℕ → ℕ}
    (d : (n : ℕ) → Fin (dim n) → ℝ) {t : ℕ → ℝ} {ν E t₁ : ℝ} {σsq : ℝ≥0}
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) (hν : 1 ≤ ν) (hσ : 0 < σsq)
    (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (hdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ (n : ℕ) in atTop, ∀ c : ℝ, 0 < c →
      (n : ℝ) * (t n) ^ (1/4 : ℝ) < effectiveDimension (diagonal (d n)) c →
      c ≤ K * (t n) ^ (ν + 3/4) := by
  let A := E * ((2 : ℝ) ^ ν / σsq)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨4*A, by positivity, ?_⟩
  have h₂t : Tendsto (fun n => 2*t n) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  have hsmall : Tendsto (fun n => A*(t n)^(ν - 1/4)) atTop (𝓝 0) := by
    simpa using (hlim.rpow_const_nhds_zero (show 0 < ν - 1/4 by linarith)).const_mul A
  filter_upwards [hd, hdef, ht, heff, eventually_gt_atTop 0, h₂t.eventually_le_const ht₁,
    hsmall.eventually_le_const (show (0 : ℝ) <
      1/2 by norm_num)] with n hd hdef ht heff hn h₂t hsmall
  intro c hc hhigh
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmem : d n ∈ ({d n} : Set (Fin (dim n) → ℝ)) := Set.mem_singleton _
  have hclass := cleanCrossover_countRatio_lt hdef ht (show 0 < (σsq : ℝ) from hσ)
  have hcount : (eigenvalueCountAt (d n) (2*t n) : ℝ) ≤
      (classEigenvalueCount {d n} (2*t n) :
        ℝ) := by exact_mod_cast eigenvalueCountAt_le_class hmem _
  have hdim : effectiveDimension (diagonal (d n)) (2*t n) / n ≤ A * (t n)^ν := by
    calc
      _ ≤ (E * eigenvalueCountAt (d n) (2*t n)) / n :=
        div_le_div_of_nonneg_right (heff _ hmem _ (by positivity) h₂t) hn'.le
      _ ≤ E * ((classEigenvalueCount {d n} (2*t n) : ℝ) / n) := by rw [mul_div_assoc]; gcongr
      _ ≤ _ := by
        dsimp only [A]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hE
        simpa using hclass.le
  have hcomp := div_le_div_of_nonneg_right (scaled_effectiveDimension_compare (d n) hd hc
    (s := 2*t n) (by positivity)) hn'.le
  rw [mul_div_assoc, mul_div_assoc] at hcomp
  have hhigh' : (t n)^(1/4 : ℝ) ≤ effectiveDimension (diagonal (d n)) c / n :=
    (le_div_iff₀ hn').mpr (by simpa [mul_comm] using hhigh.le)
  have hbudget : A * (t n)^ν ≤ (t n)^(1/4 : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg ht.le (1/4))
    rw [mul_assoc, ← Real.rpow_add ht] at h
    convert h using 1 <;> ring_nf
  have hscale : c * (t n)^(1/4 : ℝ) ≤ (c + 2*t n) * (A * (t n)^ν) :=
    (mul_le_mul_of_nonneg_left hhigh' hc.le).trans
      (hcomp.trans (mul_le_mul_of_nonneg_left hdim (by positivity)))
  apply le_of_mul_le_mul_right (a := (t n) ^ (1/4 : ℝ)) _ (Real.rpow_pos_of_pos ht _)
  calc
    c * (t n)^(1/4 : ℝ) ≤ 4*A*(t n*(t n)^ν) := by
      linarith only [hscale, mul_le_mul_of_nonneg_left hbudget hc.le]
    _ = 4*A*(t n)^(ν+3/4)*(t n)^(1/4 : ℝ) := by
      rw [mul_assoc (4*A), ← Real.rpow_add ht, show ν + 3/4 + 1/4 = 1 + ν by ring,
        Real.rpow_add ht, Real.rpow_one]

end Papers.arxiv_2612_42617
