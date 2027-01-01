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

public import Papers.quantum_learning_and_measurement.StopBridgeQuota

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


variable {m : ℕ} {s : Schedule}

/-- `Short` is given by `∃ j : Fin s.R, (count ω j : ℝ) ≤ (1 - 1 / Real.log m) * attempts m * s.q
j`. -/
def Short (m : ℕ) (s : Schedule) (ω : Word (attempts m) s.R) :=
  ∃ j : Fin s.R, (count ω j : ℝ) ≤ (1 - 1 / Real.log m) * attempts m * s.q j

/-- `Good` is given by `¬ Over m s ω ∧ ¬ Short m s ω`. -/
def Good (m : ℕ) (s : Schedule) (ω : Word (attempts m) s.R) := ¬ Over m s ω ∧ ¬ Short m s ω

theorem Mass.either {n k : ℕ} {r : Fin k → ℝ} (h : Mass r) (A B : Word n k → Prop) :
    chance r (fun ω => A ω ∨ B ω) ≤ chance r A + chance r B := by
  classical
  rw [chance,chance,chance,← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha,hb,h.weight_nonnegative ω]

theorem Estimates.short (h : Estimates m s) (hm : 20 ≤ m) (hl : 10 ≤ Real.log m) :
    chance (fun j => s.q j) (Short m s) ≤ tailBound m := by
  let r : Fin s.R → ℝ := fun j => s.q j
  let A := fun j : Fin s.R => fun ω : Word (attempts m) s.R =>
    (ResetInventory.count ω j : ℝ) ≤ (1-1/Real.log m) * attempts m * s.q j
  have hp : 0 < Real.log m := by linarith
  have hc : (s.R : ℝ) ≤ Real.exp (Real.log m ^ 9 / 5120) := by
    have hx := pow_le_pow_left₀ (by norm_num) hl 7
    have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.log m))
    refine h.count.trans (le_trans ?_ (Real.add_one_le_exp _))
    nlinarith only [hh,sq_nonneg (Real.log m)]
  have ht (j : Fin s.R) : chance r (A j) ≤ Real.exp (-(Real.log m ^ 9 / 2560)) := by
    refine (s.mass.low j (u := 1/Real.log m) (by positivity) (fun _ hh => hh)).trans ?_
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc
      _ ≤ Real.log m ^ 9 / 320 := by linarith [show 0 ≤ Real.log m ^ 9 by positivity]
      _ = Real.log m ^ 11 / 80 * (1 / Real.log m)^2 / 4 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.minimum_count hm hp j j.isLt) (sq_nonneg _))
        (by norm_num)
  refine (s.mass.union_bound A).trans ?_
  calc
    _ ≤ ∑ _ : Fin s.R, Real.exp (-(Real.log m ^ 9 / 2560)) := sum_le_sum fun j _ => ht j
    _ = (s.R : ℝ) * Real.exp (-(Real.log m ^ 9 / 2560)) := by simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,tailBound]
      congr 1
      ring

theorem Sequence.bad (S : Sequence) :
    ∀ᶠ m in atTop, chance (fun j => (S.schedule m).q j)
      (fun ω => ¬ Good m (S.schedule m) ω) ≤ 2 * tailBound m := by
  filter_upwards [S.estimates, S.original_quota, eventually_ge_atTop 20,
    log_limit.eventually_ge_atTop 10] with m h ho hm hl
  rw [two_mul]
  have hs := h.short hm hl
  have hr := (S.schedule m).mass
  refine (hr.chance_mono ?_).trans ((hr.either _ _).trans (add_le_add ho hs))
  intro ω hw
  unfold Good at hw
  tauto

theorem Estimates.accuracy (h : Estimates m s) (hm : 20 ≤ m) (hl : 10 ≤ Real.log m)
    {ω : Word (attempts m) s.R} (hw : Good m s ω) (j : Fin s.R) :
    |(ResetInventory.count ω j : ℝ) / ((attempts m : ℝ) * s.q j) - 1| ≤ 1 / Real.log m := by
  have hp : 0 < Real.log m := by linarith
  have hx : 0 < (attempts m : ℝ) * s.q j :=
    lt_of_lt_of_le (by positivity) (h.minimum_count hm hp j j.isLt)
  have hn : (1-1/Real.log m) * attempts m * s.q j < (ResetInventory.count ω j : ℝ) :=
    lt_of_not_ge fun he => hw.2 ⟨j,he⟩
  have ht : ResetInventory.count ω j < reserve m s j :=
    lt_of_not_ge fun he => hw.1 ⟨j,he⟩
  have hu : (ResetInventory.count ω j : ℝ) <
      (1+1/Real.log m) * attempts m * s.q j := Nat.lt_ceil.mp ht
  rw [abs_le]
  constructor
  · have hh := (lt_div_iff₀ hx).mpr (show (1-1/Real.log m) * ((attempts m : ℝ)*s.q j) <
      (ResetInventory.count ω j : ℝ) by rwa [←mul_assoc])
    linarith
  · have hh := (div_lt_iff₀ hx).mpr (show (ResetInventory.count ω j : ℝ) <
      (1+1/Real.log m) * ((attempts m : ℝ)*s.q j) by rwa [←mul_assoc])
    linarith

/-- `Schedule.terminal` in the companion construction. -/
def Schedule.terminal (s : Schedule) := (⟨s.R - 1,Nat.sub_lt s.law.pos (by decide)⟩ : Fin s.R)

theorem Sequence.accuracy (S : Sequence) :
    ∀ᶠ m in atTop, ∀ ω, Good m (S.schedule m) ω →
      |(count ω (S.schedule m).terminal : ℝ) /
        ((attempts m : ℝ) * (S.schedule m).pLast) - 1| ≤ 1 / Real.log m := by
  filter_upwards [S.estimates, eventually_ge_atTop 20, log_limit.eventually_ge_atTop 10]
    with m h hm hl
  exact fun _ hw => h.accuracy hm hl hw _

end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
