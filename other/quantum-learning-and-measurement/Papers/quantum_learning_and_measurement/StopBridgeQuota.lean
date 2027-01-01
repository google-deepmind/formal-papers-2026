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

public import Papers.quantum_learning_and_measurement.StopBridgeBinomial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


/-- `Over` is given by `∃ j : Fin s.R, reserve m s j ≤ ResetInventory.count ω j`. -/
def Over (m : ℕ) (s : Schedule) (ω : Word (attempts m) s.R) :=
  ∃ j : Fin s.R, reserve m s j ≤ ResetInventory.count ω j

/-- `Near` is given by `∀ j, r j ≤ (1 + 1 / (2 * Real.log m)) * s.q j`. -/
def Near (m : ℕ) (s : Schedule) (r : Fin s.R → ℝ) :=
  ∀ j, r j ≤ (1 + 1 / (2 * Real.log m)) * s.q j

/-- `tailBound` is given by `Real.exp (-(Real.log m ^ 9 / 5120))`. -/
def tailBound (m : ℕ) := Real.exp (-(Real.log m ^ 9 / 5120))

variable {m : ℕ} {s : Schedule}

theorem Estimates.runout (h : Estimates m s) (hm : 20 ≤ m) (hl : 10 ≤ Real.log m)
    {r : Fin s.R → ℝ} (hr : Mass r) (hn : Near m s r) (j : Fin s.R) :
    chance r (fun ω : Word (attempts m) s.R => reserve m s j ≤ ResetInventory.count ω j) ≤
      Real.exp (-(Real.log m ^ 9 / 2560)) := by
  have hp : 0 < Real.log m := by linarith
  have hu : 1 / Real.log m ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hj : r j ≤ (1 + 1 / Real.log m / 2) * s.q j := by
    rw [div_div, mul_comm (Real.log m)]
    exact hn j
  apply le_trans (hr.high j (s.law.nonneg j j.isLt) (by positivity) hu hj
    (fun ω hw => (reserve_lower m s j).trans (Nat.cast_le.mpr hw)))
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  calc
    _ = Real.log m ^ 11 / 80 * (1 / Real.log m)^2 / 32 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.minimum_count hm hp j j.isLt) (sq_nonneg _))
      (by norm_num)

theorem Estimates.quota (h : Estimates m s) (hm : 20 ≤ m) (hl : 10 ≤ Real.log m)
    {r : Fin s.R → ℝ} (hr : Mass r) (hn : Near m s r) :
    chance r (Over m s) ≤ tailBound m := by
  have hp : 0 < Real.log m := by linarith
  have hc : (s.R : ℝ) ≤ Real.exp (Real.log m ^ 9 / 5120) := by
    have hx := pow_le_pow_left₀ (by norm_num) hl 7
    have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.log m))
    refine h.count.trans (le_trans ?_ (Real.add_one_le_exp _))
    nlinarith only [hh, sq_nonneg (Real.log m)]
  refine (hr.union_bound
    (fun j : Fin s.R => fun ω : Word (attempts m) s.R => reserve m s j ≤ ResetInventory.count ω
        j)).trans ?_
  calc
    _ ≤ ∑ _ : Fin s.R, Real.exp (-(Real.log m ^ 9 / 2560)) :=
      sum_le_sum fun j _ => h.runout hm hl hr hn j
    _ = (s.R : ℝ) * Real.exp (-(Real.log m ^ 9 / 2560)) := by simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,tailBound]
      congr 1
      ring

theorem Schedule.near (s : Schedule) (hl : 0 < Real.log m) :
    Near m s (fun j => s.q j) := by
  intro j
  rw [add_mul,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (s.law.nonneg j j.isLt))

theorem Sequence.quota (S : Sequence) :
    ∀ᶠ m in atTop, ∀ r : Fin (S.schedule m).R → ℝ,
      Mass r → Near m (S.schedule m) r → chance r (Over m (S.schedule m)) ≤ tailBound m := by
  filter_upwards [S.estimates, eventually_ge_atTop 20, log_limit.eventually_ge_atTop 10]
    with m h hm hl
  exact fun _ hr hn => h.quota hm hl hr hn

theorem Sequence.original_quota (S : Sequence) :
    ∀ᶠ m in atTop, chance (fun j => (S.schedule m).q j) (Over m (S.schedule m)) ≤ tailBound m := by
  filter_upwards [S.quota, log_limit.eventually (eventually_gt_atTop 0)] with m h hl
  exact h _ (S.schedule m).mass ((S.schedule m).near hl)

theorem tailBound_pow (hl : 10 ≤ Real.log m) : tailBound m ≤ ((m : ℝ)^8)⁻¹ := by
  have hm : (0 : ℝ) < m := by
    by_contra! hh
    have he := le_antisymm hh (Nat.cast_nonneg _)
    norm_num [he] at hl
  have hp : 0 < Real.log m := by linarith
  have hx := pow_le_pow_left₀ (by norm_num) hl 8
  have hh := mul_le_mul_of_nonneg_right hx hp.le
  rw [tailBound, Real.exp_neg, ← Real.exp_log (pow_pos hm 8), Real.log_pow]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  apply Real.exp_le_exp.mpr
  norm_num
  nlinarith only [hh,hp]

theorem tailBound_limit : Tendsto tailBound atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℕ => ((m : ℝ)^8)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => (Real.exp_pos _).le) ?_
  filter_upwards [log_limit.eventually_ge_atTop 10] with m hl
  exact tailBound_pow hl

end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
