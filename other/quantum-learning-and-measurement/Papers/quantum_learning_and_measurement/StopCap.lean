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

public import Papers.quantum_learning_and_measurement.StopTailBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed block cap and an exact total budget

For m = qL + r, with 0 ≤ r < L, the stopped and declared candidates
are defined on every natural budget. The one-step identities below
exhibit the losses at durations strictly between the equality cases.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail

variable {L m q r k : ℕ} {w : ℕ → ℝ}

/-- A law on positive lengths up to L, also respecting the remaining budget. -/
structure Feasible (L m : ℕ) (w : ℕ → ℝ) : Prop extends IsLaw L w where
  /-- `Feasible.budget` has type `∀ j < L, 0 < w j → j + 1 ≤ m`. -/
  budget : ∀ j < L, 0 < w j → j + 1 ≤ m

/-- `reward` is given by `(∑ j ∈ range L, √(tail L w j)) ^ 2`. -/
def reward (L : ℕ) (w : ℕ → ℝ) : ℝ := (∑ j ∈ range L, √(tail L w j)) ^ 2

/-- `step` is given by `reward L w + ∑ j ∈ range L, w j * V (m - (j + 1))`. -/
def step (L m : ℕ) (w : ℕ → ℝ) (V : ℕ → ℝ) : ℝ :=
  reward L w + ∑ j ∈ range L, w j * V (m - (j + 1))

/-- `stopped` is given by `(m : ℝ) * L - ((m % L : ℕ) : ℝ) * ((L : ℝ) - (m % L : ℕ)) / (((m / L :
ℕ) : ℝ) + 1)`. -/
def stopped (L m : ℕ) : ℝ :=
  (m : ℝ) * L - ((m % L : ℕ) : ℝ) * ((L : ℝ) - (m % L : ℕ)) / (((m / L : ℕ) : ℝ) + 1)

/-- `declared` is given by `((m / L : ℕ) : ℝ) * (L : ℝ) ^ 2 + ((m % L : ℕ) : ℝ) ^ 2`. -/
def declared (L m : ℕ) : ℝ :=
  ((m / L : ℕ) : ℝ) * (L : ℝ) ^ 2 + ((m % L : ℕ) : ℝ) ^ 2

theorem decompose (L m : ℕ) : m / L * L + m % L = m := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem stopped_eq (q : ℕ) (hr : r < L) :
    stopped L (q * L + r) = ((q : ℝ) * L + r) * L -
      (r : ℝ) * ((L : ℝ) - r) / ((q : ℝ) + 1) := by
  have hL := Nat.zero_lt_of_lt hr
  rw [stopped, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_comm]
  push_cast
  rfl

theorem declared_eq (q : ℕ) (hr : r < L) :
    declared L (q * L + r) = (q : ℝ) * (L : ℝ) ^ 2 + (r : ℝ) ^ 2 := by
  have hL := Nat.zero_lt_of_lt hr
  rw [declared, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem stopped_zero (L : ℕ) : stopped L 0 = 0 := by simp [stopped]

theorem declared_zero (L : ℕ) : declared L 0 = 0 := by simp [declared]

/-- Tangent coefficient at the candidate survival profile. -/
def slope (q r i : ℕ) : ℝ := if i < r then 1 else ((q : ℝ) + 1) / q

/-- `amplitude` is given by `((q : ℝ) * L + r) / ((q : ℝ) + 1)`. -/
def amplitude (L q r : ℕ) : ℝ := ((q : ℝ) * L + r) / ((q : ℝ) + 1)

/-- `price` is given by `amplitude L q r * ∑ i ∈ range k, slope q r i`. -/
def price (L q r k : ℕ) : ℝ := amplitude L q r * ∑ i ∈ range k, slope q r i

theorem two_levels (a b : ℝ) (hr : r ≤ k) :
    (∑ i ∈ range k, if i < r then a else b) =
      (r : ℝ) * a + ((k : ℝ) - r) * b := by
  rw [← sum_range_add_sum_Ico _ hr]
  have h₁ : (∑ i ∈ range r, if i < r then a else b) = ∑ _i ∈ range r, a :=
    sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)
  have h₂ : (∑ i ∈ Ico r k, if i < r then a else b) = ∑ _i ∈ Ico r k, b :=
    sum_congr rfl fun _ hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
  rw [h₁, h₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_range,
    Nat.card_Ico, Nat.cast_sub hr]

theorem price_small (L q : ℕ) (hk : k ≤ r) :
    price L q r k = amplitude L q r * k := by
  have he : (∑ i ∈ range k, slope q r i) = ∑ _i ∈ range k, (1 : ℝ) :=
    sum_congr rfl fun _ hi => ite_eq_left ((mem_range.mp hi).trans_le hk)
  rw [price, he, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem price_large (L q : ℕ) (hk : r ≤ k) :
    price L q r k = amplitude L q r *
      ((r : ℝ) + ((k : ℝ) - r) * (((q : ℝ) + 1) / q)) := by
  unfold price slope
  rw [two_levels _ _ hk, mul_one]

theorem subtract_small (q L : ℕ) (hk : k ≤ r) :
    q * L + r - k = q * L + (r - k) := (Nat.add_sub_assoc hk _)

theorem subtract_large (r : ℕ) (hq : 0 < q) (hkL : k ≤ L) :
    q * L + r - k = (q - 1) * L + (L - k + r) := by
  rw [Nat.sub_mul, Nat.one_mul]
  have h : L ≤ q * L := Nat.le_mul_of_pos_left L hq
  omega

theorem small_gap (q : ℕ) (hr : r < L) (hk : k ≤ r) :
    price L q r k + stopped L (q * L + r - k) =
      stopped L (q * L + r) - (k : ℝ) * ((r : ℝ) - k) / ((q : ℝ) + 1) := by
  rw [price_small _ _ hk, amplitude, subtract_small _ _ hk,
    stopped_eq q ((Nat.sub_le r k).trans_lt hr), stopped_eq q hr, Nat.cast_sub hk]
  field_simp
  ring

theorem large_gap (hq : 0 < q) (hr : r < L) (hk : r < k) (hkL : k ≤ L) :
    price L q r k + stopped L (q * L + r - k) =
      stopped L (q * L + r) - ((k : ℝ) - r) * ((L : ℝ) - k) / q := by
  have hr' : L - k + r < L := by omega
  rw [price_large _ _ hk.le, amplitude, subtract_large r hq hkL,
    stopped_eq _ hr', stopped_eq q hr, Nat.cast_sub hq, Nat.cast_one,
    Nat.cast_add, Nat.cast_sub hkL, sub_add_cancel]
  field_simp
  ring

theorem price_le (hr : r < L) (hkL : k ≤ L) (hkm : k ≤ q * L + r) :
    price L q r k + stopped L (q * L + r - k) ≤ stopped L (q * L + r) := by
  rcases le_or_gt k r with hk | hk
  · rw [small_gap q hr hk]
    exact sub_le_self _ (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hk))) (by positivity))
  · have hq : 0 < q := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hkm
      omega
    rw [large_gap hq hr hk hkL]
    exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk.le))
      (sub_nonneg.mpr (Nat.cast_le.mpr hkL))) (Nat.cast_nonneg _))

theorem declared_small_gap (q : ℕ) (hr : r < L) (hk : k ≤ r) :
    (k : ℝ) ^ 2 + declared L (q * L + r - k) =
      declared L (q * L + r) - 2 * k * ((r : ℝ) - k) := by
  rw [subtract_small _ _ hk, declared_eq q ((Nat.sub_le r k).trans_lt hr),
    declared_eq q hr, Nat.cast_sub hk]
  ring

theorem declared_large_gap (hq : 0 < q) (hr : r < L) (hk : r < k) (hkL : k ≤ L) :
    (k : ℝ) ^ 2 + declared L (q * L + r - k) =
      declared L (q * L + r) - 2 * ((k : ℝ) - r) * ((L : ℝ) - k) := by
  rw [subtract_large r hq hkL, declared_eq _ (by omega : L - k + r < L),
    declared_eq q hr, Nat.cast_sub hq, Nat.cast_one, Nat.cast_add, Nat.cast_sub hkL]
  ring

theorem declared_step (hL : 0 < L) (hkL : k ≤ L) (hkm : k ≤ m) :
    (k : ℝ) ^ 2 + declared L (m - k) ≤ declared L m := by
  have hr := Nat.mod_lt m hL
  rw [← decompose L m]
  rcases le_or_gt k (m % L) with hk | hk
  · rw [declared_small_gap _ hr hk]
    exact sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hk)))
  · have hq : 0 < m / L := by
      by_contra! h
      have hm := decompose L m
      simp [Nat.eq_zero_of_le_zero h] at hm
      omega
    rw [declared_large_gap hq hr hk hkL]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Nat.cast_le.mpr hk.le))) (sub_nonneg.mpr (Nat.cast_le.mpr hkL)))


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
