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

public import Papers.quantum_learning_and_measurement.StopCapBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The maximizing conditional law under a cap

With a remainder, the long duration receives probability (q/(q+1))².
With no remainder all the mass is at L.  No separate formula for a
budget below the cap is needed, since the long probability then vanishes.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail

variable {L m q r k j : ℕ}

/-- `point` is given by `if j + 1 = k then 1 else 0`. -/
def point (k j : ℕ) : ℝ := if j + 1 = k then 1 else 0

/-- `long` is given by `ratio q ^ 2`. -/
def long (q : ℕ) : ℝ := ratio q ^ 2

/-- `mix` is given by `(1 - long q) * point r j + long q * point L j`. -/
def mix (L q r j : ℕ) : ℝ := (1 - long q) * point r j + long q * point L j

/-- `policy` is given by `if r = 0 then point L else mix L q r`. -/
def policy (L q r : ℕ) : ℕ → ℝ := if r = 0 then point L else mix L q r

theorem point_nonneg (k j : ℕ) : 0 ≤ point k j := ite_nonneg zero_le_one le_rfl

theorem point_tail (hk : 0 < k) (hkL : k ≤ L) (i : ℕ) :
    tail L (point k) i = if i < k then 1 else 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have h : k < L := hkL
    simp [tail, point, mem_Ico, h]

theorem point_law (hk : 0 < k) (hkL : k ≤ L) : IsLaw L (point k) := by
  refine ⟨fun i _ => point_nonneg _ i, ?_⟩
  rw [range_eq_Ico]
  exact (point_tail hk hkL 0).trans (ite_eq_left hk)

theorem point_sum (hk : 0 < k) (hkL : k ≤ L) (f : ℕ → ℝ) :
    (∑ j ∈ range L, point k j * f (j + 1)) = f k := by
  cases k with
  | zero => omega
  | succ k =>
    have h : k < L := hkL
    simp [point, ite_mul, h]

theorem point_reward (hk : 0 < k) (hkL : k ≤ L) :
    reward L (point k) = (k : ℝ) ^ 2 := by
  have he (i : ℕ) : √(tail L (point k) i) = if i < k then 1 else 0 := by
    rw [point_tail hk hkL]
    split <;> simp
  simp only [reward, he, two_levels _ _ hkL, mul_one, mul_zero, add_zero]

theorem long_lt (q : ℕ) : long q < 1 := by
  simpa [long] using (sq_lt_sq₀ (ratio_nonneg q) zero_le_one).mpr (ratio_lt q)

theorem long_pos (hq : 0 < q) : 0 < long q := by unfold long ratio; positivity

theorem mix_nonneg (L q r j : ℕ) : 0 ≤ mix L q r j :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (long_lt q).le) (point_nonneg r j))
    (mul_nonneg (sq_nonneg _) (point_nonneg L j))

theorem mix_law (q : ℕ) (hr₀ : 0 < r) (hr : r < L) : IsLaw L (mix L q r) := by
  refine ⟨fun j _ => mix_nonneg _ _ _ j, ?_⟩
  have hL := hr₀.trans hr
  unfold mix
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (point_law hr₀ hr.le).mass, (point_law hL le_rfl).mass]
  ring

theorem mix_support (hp : 0 < mix L q r j) :
    j + 1 = r ∨ (0 < q ∧ j + 1 = L) := by
  by_cases hj : j + 1 = r
  · exact Or.inl hj
  right
  by_cases hk : j + 1 = L
  · refine ⟨?_, hk⟩
    by_contra! h
    simp [mix, point, hj, long, ratio, Nat.eq_zero_of_le_zero h] at hp
  · simp [mix, point, hj, hk] at hp

theorem mix_at_cap (q : ℕ) (hr : r < L) (hj : j + 1 = L) :
    mix L q r j = ((q : ℝ) / ((q : ℝ) + 1)) ^ 2 := by
  simp [mix, point, hj, hr.ne', long, ratio]

theorem mix_at_remainder (q : ℕ) (hr : r < L) (hj : j + 1 = r) :
    mix L q r j = 1 - ((q : ℝ) / ((q : ℝ) + 1)) ^ 2 := by
  simp [mix, point, hj, hr.ne, long, ratio]

theorem mix_tail (q : ℕ) (hr₀ : 0 < r) (hr : r < L) (hj : j < L) :
    tail L (mix L q r) j = if j < r then 1 else long q := by
  have hL := hr₀.trans hr
  unfold tail mix
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change (1 - long q) * tail L (point r) j + long q * tail L (point L) j = _
  rw [point_tail hr₀ hr.le, point_tail hL le_rfl, ite_eq_left hj]
  split <;> ring

theorem mix_reward (q : ℕ) (hr₀ : 0 < r) (hr : r < L) :
    reward L (mix L q r) = amplitude L q r ^ 2 := by
  rw [reward, ← sum_root q hr]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mix_tail q hr₀ hr (mem_range.mp hj), root]
  split
  · exact Real.sqrt_one
  · exact Real.sqrt_sq (ratio_nonneg q)

theorem mix_sum (q : ℕ) (hr₀ : 0 < r) (hr : r < L) (f : ℕ → ℝ) :
    (∑ j ∈ range L, mix L q r j * f (j + 1)) =
      (1 - long q) * f r + long q * f L := by
  simp only [mix, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
  rw [point_sum hr₀ hr.le, point_sum (hr₀.trans hr) le_rfl]

theorem policy_feasible (hr : r < L) (hm : 0 < q * L + r) :
    Feasible L (q * L + r) (policy L q r) := by
  by_cases hz : r = 0
  · subst r
    have hq : 0 < q := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hm
    rw [policy, ite_eq_left rfl]
    refine ⟨point_law hr le_rfl, fun j _ hp => ?_⟩
    have hj : j + 1 = L := by
      by_contra hn
      simp [point, hn] at hp
    rw [hj, Nat.add_zero]
    exact Nat.le_mul_of_pos_left _ hq
  · rw [policy, ite_eq_right hz]
    refine ⟨mix_law q (Nat.pos_of_ne_zero hz) hr, fun j _ hp => ?_⟩
    rcases mix_support hp with hj | ⟨hq, hj⟩
    · rw [hj]
      exact Nat.le_add_left _ _
    rw [hj]
    exact (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_add_right _ _)

/-- The two continuation values are for removing r or removing L. -/
theorem mix_step (q : ℕ) (hr₀ : 0 < r) (hr : r < L) :
    step L (q * L + r) (mix L q r) (stopped L) = stopped L (q * L + r) := by
  rw [step, mix_reward q hr₀ hr, mix_sum q hr₀ hr (fun k => stopped L (q * L + r - k))]
  have hs := small_gap q hr le_rfl
  rw [price_small _ _ le_rfl, sub_self, mul_zero, zero_div, sub_zero] at hs
  have hc : long q * (price L q r L + stopped L (q * L + r - L)) =
      long q * stopped L (q * L + r) := by
    cases q with
    | zero => simp [long, ratio]
    | succ q =>
      rw [large_gap (Nat.succ_pos q) hr hr le_rfl, sub_self, mul_zero, zero_div, sub_zero]
  have he : (1 - long q) * (amplitude L q r * r) + long q * price L q r L =
      amplitude L q r ^ 2 := by
    rw [price_large _ _ hr.le]
    cases q with
    | zero => simp [amplitude, long, ratio, sq]
    | succ q =>
      unfold amplitude long ratio
      push_cast
      field_simp
      ring
  rw [← he]
  linarith only [hc, congrArg (fun x => (1 - long q) * x) hs]

theorem cap_step (q : ℕ) (hL : 0 < L) :
    step L ((q + 1) * L) (point L) (stopped L) = stopped L ((q + 1) * L) := by
  rw [step, point_reward hL le_rfl, point_sum hL le_rfl (fun k => stopped L ((q + 1) * L - k))]
  have he (k : ℕ) : stopped L (k * L) = (k : ℝ) * (L : ℝ) ^ 2 := by
    simpa [sq, mul_assoc] using stopped_eq k hL
  rw [show (q + 1) * L - L = q * L by rw [Nat.succ_mul, Nat.add_sub_cancel], he, he]
  push_cast
  ring

theorem policy_step (hr : r < L) (hm : 0 < q * L + r) :
    step L (q * L + r) (policy L q r) (stopped L) = stopped L (q * L + r) := by
  by_cases hz : r = 0
  · subst r
    cases q with
    | zero => simp at hm
    | succ q => simpa [policy] using cap_step q hr
  · rw [policy, ite_eq_right hz]
    exact mix_step q (Nat.pos_of_ne_zero hz) hr

theorem bellman (hL : 0 < L) (hm : 0 < m) :
    IsGreatest {v | ∃ w, Feasible L m w ∧ v = step L m w (stopped L)} (stopped L m) := by
  constructor
  · rw [← decompose L m]
    have hv : 0 < m / L * L + m % L := by rwa [decompose]
    exact ⟨policy L (m / L) (m % L), policy_feasible (Nat.mod_lt m hL) hv,
      (policy_step (Nat.mod_lt m hL) hv).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact step_le hw


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
