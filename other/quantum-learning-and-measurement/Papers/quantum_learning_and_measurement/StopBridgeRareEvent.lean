/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset Filter Topology
noncomputable section
namespace Phase.Radius.Rare

/-- Probability of one binary outcome at angle t. -/
def outcome (t : ℝ) (b : Bool) : ℝ := if b then Real.sin t ^ 2 else Real.cos t ^ 2

/-- Probability of a specified string of independent outcomes. -/
def trial (n : ℕ) (t : ℝ) (w : Fin n → Bool) := ∏ i, outcome t (w i)

/-- Total variation distance between the laws at t and at zero. -/
def variation (n : ℕ) (t : ℝ) :=
  (∑ w, |trial n t w - trial n 0 w|) / 2

theorem tangent (b : Bool) :
    HasDerivAt (fun t => outcome t b) 0 0 ∧ HasDerivAt (fun _ : ℝ => outcome 0 b) 0 0 := by
  refine ⟨?_,hasDerivAt_const _ _⟩
  cases b
  · simpa [outcome] using (Real.hasDerivAt_cos 0).fun_pow 2
  · simpa [outcome] using (Real.hasDerivAt_sin 0).fun_pow 2

theorem probability (n : ℕ) (t : ℝ) : ∑ w, trial n t w = 1 := by
  unfold trial
  rw [← Fintype.prod_sum (fun _ : Fin n => outcome t)]
  simp [outcome,Real.sin_sq_add_cos_sq]

theorem nonnegative (n : ℕ) (t : ℝ) (w : Fin n → Bool) : 0 ≤ trial n t w := by
  apply Finset.prod_nonneg
  intro i _
  unfold outcome
  split <;> exact sq_nonneg _

theorem missing (n : ℕ) (w : Fin n → Bool) (h : w ≠ (fun _ => false)) :
    trial n 0 w = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (mem_univ i)
  have h1 : w i = true := Bool.eq_true_of_not_eq_false hi
  simp [outcome,h1]

theorem variation_formula (n : ℕ) (t : ℝ) :
    variation n t = 1 - (Real.cos t ^ 2)^n := by
  let w : Fin n → Bool := fun _ => false
  have he (s : ℝ) : trial n s w = (Real.cos s ^ 2)^n := by simp [trial,w,outcome]
  have hz : trial n 0 w = 1 := by simp [he]
  have ha : ∑ v ∈ univ.erase w, |trial n t v - trial n 0 v| =
      ∑ v ∈ univ.erase w, trial n t v := by
    refine sum_congr rfl fun v hv => ?_
    rw [missing _ _ (mem_erase.mp hv).1,sub_zero,abs_of_nonneg (nonnegative _ _ _)]
  have hp := probability n t
  rw [← add_sum_erase _ _ (mem_univ w),he] at hp
  rw [variation,← add_sum_erase _ _ (mem_univ w),ha,hz,he,
    abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one t)))]
  linarith only [hp]

theorem variation_limit : Tendsto (fun n : ℕ => variation n (1/Real.sqrt n))
    atTop (𝓝 (1 - Real.exp (-1))) := by
  have h : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝[≠] 0) := by
    simp only [one_div]
    exact (tendsto_inv_atTop_nhdsGT_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mono_right (nhdsGT_le_nhdsNE _)
  have hb : Tendsto (fun n : ℕ => (n:ℝ) * (-(Real.sin (1/Real.sqrt n)^2)))
      atTop (𝓝 (-1)) := by
    have hh := ((Real.tendsto_sin_div_nhdsNE_zero.comp h).pow 2).neg
    rw [one_pow] at hh
    apply hh.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply,one_div,div_inv_eq_mul,mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hc := Real.tendsto_one_add_pow_exp_of_tendsto hb
  simp_rw [variation_formula,Real.cos_sq',sub_eq_add_neg]
  exact tendsto_const_nhds.add hc.neg

end Phase.Radius.Rare
end

end Papers.quantum_learning_and_measurement
