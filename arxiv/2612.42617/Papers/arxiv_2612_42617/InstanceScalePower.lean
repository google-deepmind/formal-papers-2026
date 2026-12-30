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

public import Papers.arxiv_2612_42617.InstanceSource
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Power bounds at the fixed-instance oracle scale -/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- The fixed-instance perturbation term is bounded by measurement variance times signal
energy, including at zero measurement variance and at zero eigenvalues. -/
theorem instancePerturbationRate_le_mul_norm_sq {p : ℕ} (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (θ : Feature p) (c : ℝ≥0) :
    instancePerturbationRate d θ c ≤ (c : ℝ) * ‖θ‖ ^ 2 := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  rw [instancePerturbationRate, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hpos : 0 < d i + (c : ℝ) := add_pos_of_nonneg_of_pos (hd i) hc
  have hfactor : (c : ℝ) * d i ^ 2 ≤ (d i + c) ^ 3 := by
    rw [pow_succ (d i + (c : ℝ)) 2, mul_comm ((d i + c) ^ 2)]
    exact mul_le_mul (le_add_of_nonneg_left (hd i))
      (pow_le_pow_left₀ (hd i) (le_add_of_nonneg_right c.val_nonneg) 2)
      (sq_nonneg _) hpos.le
  apply (div_le_iff₀ (pow_pos hpos 3)).2
  calc
    _ = ((c : ℝ) * (θ i) ^ 2) * ((c : ℝ) * d i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (mul_nonneg c.val_nonneg (sq_nonneg _))

/-- A nonnegative quantity bounded by a higher power of a vanishing positive scale
is negligible relative to any strictly lower power along the same filter. -/
theorem tendsto_div_rpow_zero_of_le {ι : Type*} {l : Filter ι} {t u : ι → ℝ}
    {K a b : ℝ} (hab : b < a) (ht : Tendsto t l (𝓝 0))
    (htpos : ∀ᶠ i in l, 0 < t i) (hu : ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ K * t i ^ a) :
    Tendsto (fun i => u i / t i ^ b) l (𝓝 0) := by
  have hexp := sub_pos.mpr hab
  have hpow : Tendsto (fun i => t i ^ (a - b)) l (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hexp.ne'] using
      ((Real.continuous_rpow_const hexp.le).tendsto 0).comp ht
  apply squeeze_zero' (g := fun i => K * t i ^ (a - b))
  · filter_upwards [htpos, hu] with i hi hui
    exact div_nonneg hui.1 (Real.rpow_nonneg hi.le _)
  · filter_upwards [htpos, hu] with i hi hui
    rw [Real.rpow_sub hi, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hui.2 (Real.rpow_nonneg hi.le _)
  · simpa using hpow.const_mul K

/-- On any set of sample sizes where the measurement level is at most a constant times
`t^(ν+3/4)`, the three small-noise remainders in the fixed-instance comparison vanish. -/
theorem instanceScalePower_limits {A : Set ℕ} {t c W : ℕ → ℝ} {K B ν : ℝ}
    (hK : 0 ≤ K) (hν : 1 ≤ ν)
    (ht : Tendsto t (atTop ⊓ 𝓟 A) (𝓝 0))
    (htpos : ∀ᶠ n in atTop ⊓ 𝓟 A, 0 < t n)
    (hc : ∀ᶠ n in atTop ⊓ 𝓟 A, 0 ≤ c n ∧ c n ≤ K * t n ^ (ν + 3 / 4))
    (hW : ∀ᶠ n in atTop ⊓ 𝓟 A, 0 ≤ W n ∧ W n ≤ B ^ 2 * c n) :
    Tendsto (fun n => W n / t n ^ ν) (atTop ⊓ 𝓟 A) (𝓝 0) ∧
    Tendsto (fun n => (c n / t n) ^ 2 / t n ^ ν) (atTop ⊓ 𝓟 A) (𝓝 0) ∧
    Tendsto (fun n => c n / t n) (atTop ⊓ 𝓟 A) (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · apply tendsto_div_rpow_zero_of_le (K := B ^ 2 * K) (a := ν + 3 / 4) (by linarith) ht htpos
    filter_upwards [hc, hW] with n hcn hWn
    rw [mul_assoc]
    exact ⟨hWn.1, hWn.2.trans (mul_le_mul_of_nonneg_left hcn.2 (sq_nonneg _))⟩
  · have hsquare : ∀ᶠ n in atTop ⊓ 𝓟 A,
        0 ≤ c n ^ 2 ∧ c n ^ 2 ≤ K ^ 2 * t n ^ ((ν + 3 / 4) * (2 : ℕ)) := by
      filter_upwards [hc, htpos] with n hcn htn
      rw [Real.rpow_mul_natCast htn.le, ← mul_pow, sq, sq]
      exact ⟨mul_self_nonneg _, mul_le_mul hcn.2 hcn.2 hcn.1
        (mul_nonneg hK (Real.rpow_nonneg htn.le _))⟩
    have h := tendsto_div_rpow_zero_of_le (b := ν + 2) (by push_cast; linarith) ht htpos hsquare
    apply h.congr'
    filter_upwards [htpos] with n htn
    rw [Real.rpow_add htn, Real.rpow_two, div_pow, div_div, mul_comm (t n ^ ν)]
  · simpa only [Real.rpow_one] using
      tendsto_div_rpow_zero_of_le (b := 1) (by linarith : (1 : ℝ) < ν + 3 / 4) ht htpos hc

end Papers.arxiv_2612_42617
