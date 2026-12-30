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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaBinomial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exponential bounds on either side of the mean

One choice of tilt gives the same decay factor on both sides. Above the
mean we bound the upper tail of the binomial law. Below the mean we use
only the discounted bounds, allowing arbitrary dependence among errors.
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

variable {e q : ℝ}

/-- The exponential factor is exp(−(q−e)²/4). -/
def tailBase (q e : ℝ) : ℝ := Real.exp (-((q-e)/2)^2)

theorem tailBase_mem (h : q ≠ e) : tailBase q e ∈ Set.Ioo (0:ℝ) 1 := by
  have hs : (q-e)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) (by norm_num)
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_ne_zero hs))⟩

private lemma mass_moment (n : ℕ) (e v : ℝ) :
    ∑ j ∈ range (n+1), v^j * mass n e j = (1-e+e*v)^n := by
  rw [add_comm (1-e),add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [mass,mul_pow]
  ring

private lemma tilt_cost (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    (1-e+e*Real.exp ((q-e)/2))^n ≤
      Real.exp ((n:ℝ)*q*((q-e)/2)) * tailBase q e ^ n := by
  let s := (q-e)/2
  have hs : |s| ≤ 1 := by
    unfold s
    exact abs_le.mpr ⟨by linarith only [hq.1,he.2],by linarith only [he.1,hq.2]⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2 he.1
  have h₂ := mul_le_of_le_one_left (sq_nonneg s) he.2
  have h₃ : 1-e+e*Real.exp s ≤ Real.exp (q*s-s^2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have heq : e*s+s^2 = q*s-s^2 := by unfold s; ring
    linarith only [h₁,h₂,heq]
  have h₀ : 0 ≤ 1-e+e*Real.exp s :=
    add_nonneg (sub_nonneg.mpr he.2) (mul_nonneg he.1 (Real.exp_nonneg _))
  refine (pow_le_pow_left₀ h₀ h₃ n).trans_eq ?_
  rw [tailBase,←Real.exp_natCast_mul,←Real.exp_natCast_mul,←Real.exp_add]
  unfold s
  congr 1
  ring

/-- Failure probability for the independent test when the allowance is
above its mean error. Errors exactly at the floor still count as success. -/
theorem upper_tail_le (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h : e < q) (n : ℕ) :
    1 - ∑ j ∈ range (⌊(n:ℝ)*q⌋₊ + 1), mass n e j ≤ tailBase q e ^ n := by
  let s := (q-e)/2
  let k := ⌊(n:ℝ)*q⌋₊
  have hs : 0 < s := div_pos (sub_pos.mpr h) (by norm_num)
  have hk : k ≤ n := Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg n) hq.2)
  have ht : 1 - ∑ j ∈ range (k+1), mass n e j =
      ∑ j ∈ range (n+1) with k+1 ≤ j, mass n e j := by
    rw [←mass_total n e,sum_range_sub_sum_range (Nat.succ_le_succ hk)]
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((n:ℝ)*q*s))
  rw [ht,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1) with k+1 ≤ j, Real.exp s ^ j * mass n e j := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (mass_nonneg he n j)
      have hj' : (k:ℝ) + 1 ≤ j := by exact_mod_cast (mem_filter.mp hj).2
      rw [←Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        ((Nat.lt_floor_add_one ((n:ℝ)*q)).le.trans hj') hs.le)
    _ ≤ ∑ j ∈ range (n+1), Real.exp s ^ j * mass n e j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (mass_nonneg he n j)
    _ = (1-e+e*Real.exp s)^n := mass_moment n e _
    _ ≤ _ := tilt_cost he hq n

/-- A discounted bound suffices below the mean, without any independence
assumption on the candidate strategy. -/
theorem lower_tail_le (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h : q < e) (n : ℕ) (x : ℝ)
    (hu : ∀ v ∈ Set.Ioc (0 : ℝ) 1, v ^ ⌊(n : ℝ) * q⌋₊ * x ≤ (1 - e + e * v) ^ n) :
    x ≤ tailBase q e ^ n := by
  let s := (q-e)/2
  have hs : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by norm_num)
  have hv : Real.exp s ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hs⟩
  apply le_of_mul_le_mul_left _ (pow_pos hv.1 ⌊(n:ℝ)*q⌋₊)
  refine (hu _ hv).trans ((tilt_cost he hq n).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_nonneg _) _)))
  rw [←Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hq.1)) hs)

theorem upper_tail (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h : e < q) :
    ∃ b ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ,
      1 - ∑ j ∈ range (⌊(n:ℝ)*q⌋₊ + 1), mass n e j ≤ b^n :=
  ⟨tailBase q e,tailBase_mem h.ne',upper_tail_le he hq h⟩

theorem lower_tail (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h : q < e) :
    ∃ b ∈ Set.Ioo (0:ℝ) 1, ∀ (n : ℕ) (x : ℝ),
      (∀ v ∈ Set.Ioc (0:ℝ) 1, v^⌊(n:ℝ)*q⌋₊ * x ≤ (1-e+e*v)^n) → x ≤ b^n :=
  ⟨tailBase q e,tailBase_mem h.ne,lower_tail_le he hq h⟩


end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
