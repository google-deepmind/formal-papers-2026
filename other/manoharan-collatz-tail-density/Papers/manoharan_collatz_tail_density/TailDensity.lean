/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity

/-! # An odd-density criterion for Collatz convergence

Source: Ilakkuvaselvi Manoharan, An Odd-Density Criterion for Collatz
Convergence, v1, December 10, 2026 (CC BY 4.0).
https://sci-layer.vercel.app/articles/collatz-tail-density-equivalence
OpenAI Codex assisted the original formalization and this port.
-/

public section

namespace Papers.manoharan_collatz_tail_density

open Function

/-- Ordinary Collatz step. -/
def ordinary (x : ℕ) : ℕ := if Even x then x / 2 else 3 * x + 1

/-- Shortcut Collatz step, halving the odd branch. -/
def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Count odd inputs along a shortcut orbit prefix. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount t (shortcut x)

/-- Count even inputs along an ordinary orbit prefix. -/
def evenCount (m x : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => ordinary^[i] x % 2 = 0)).card

/-- A fixed positive rational slack below 17/27 at arbitrarily large times.
The denominator b scales the slack in the parity score to 1/b. -/
def DensitySlack (x : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
    b * (27 * oddCount t x) + t ≤ b * (17 * t)

theorem count_add (x a b : ℕ) :
    evenCount (a + b) x = evenCount a x + evenCount b (ordinary^[a] x) := by
  simp only [evenCount, Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a, Function.iterate_add_apply]

theorem count_one (x : ℕ) :
    evenCount 1 x = (if x % 2 = 0 then 1 else 0) := by
  rw [evenCount, Finset.card_filter, Finset.sum_range_one, Function.iterate_zero_apply]

theorem even_step (x : ℕ) (h : x % 2 = 0) : ordinary x = x / 2 :=
  ite_eq_left (Nat.even_iff.mpr h)

theorem odd_step (x : ℕ) (h : x % 2 ≠ 0) : ordinary x = 3 * x + 1 :=
  ite_eq_right (fun he => h (Nat.even_iff.mp he))

theorem shortcut_prefix (t x : ℕ) :
    ordinary^[t + oddCount t x] x = shortcut^[t] x ∧
      evenCount (t + oddCount t x) x = t := by
  induction t generalizing x with
  | zero => simp [oddCount, evenCount]
  | succ t ih =>
    by_cases hx : x % 2 = 0
    · have hs : ordinary x = shortcut x := by simp [shortcut, hx, even_step x hx]
      obtain ⟨hsuffix, hc⟩ := ih (shortcut x)
      have hm : t + 1 + oddCount (t + 1) x = 1 + (t + oddCount t (shortcut x)) := by
        simp only [oddCount, hx, ite_true, Nat.zero_add]
        omega
      rw [hm]
      constructor
      · rw [Nat.add_comm 1, Function.iterate_add_apply, Function.iterate_one, hs, hsuffix,
          Function.iterate_succ_apply]
      · rw [count_add, count_one, Function.iterate_one, hs, hc, ite_eq_left hx]
        omega
    · have he : (3 * x + 1) % 2 = 0 := by omega
      have hs : ordinary^[2] x = shortcut x := by
        rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply, Function.iterate_one,
          odd_step x hx, even_step _ he]
        simp [shortcut, hx]
      have hc2 : evenCount 2 x = 1 := by
        rw [show 2 = 1 + 1 by decide, count_add, count_one, count_one, Function.iterate_one,
          odd_step x hx, ite_eq_right hx, ite_eq_left he]
      obtain ⟨hsuffix, hc⟩ := ih (shortcut x)
      have hm : t + 1 + oddCount (t + 1) x = 2 + (t + oddCount t (shortcut x)) := by
        simp only [oddCount, hx, ite_false]
        omega
      rw [hm]
      constructor
      · rw [Nat.add_comm 2, Function.iterate_add_apply, hs, hsuffix, Function.iterate_succ_apply]
      · rw [count_add, hc2, hs, hc]
        omega

theorem densitySlack_pays (x D : ℕ) (h : DensitySlack x) :
    ∃ m, 27 * m + D ≤ 44 * evenCount m x := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨t, ht, hs⟩ := h (b * D)
  have scaled : b * (27 * oddCount t x + D) ≤ b * (17 * t) := by
    rw [Nat.mul_add]
    omega
  have unscaled : 27 * oddCount t x + D ≤ 17 * t :=
    Nat.le_of_mul_le_mul_left scaled hb
  refine ⟨t + oddCount t x, ?_⟩
  rw [(shortcut_prefix t x).2]
  omega

theorem residue27_residual (v k e : ℕ) (h : DensitySlack v) :
    ∃ m, 27 * m + 39 + 10 * k ≤ 44 * evenCount m v + 17 * e := by
  obtain ⟨m, hm⟩ := densitySlack_pays v (39 + 10 * k - 17 * e) h
  exact ⟨m, by omega⟩

/-- The product bound is valid while the prefix avoids the finite cutoff. -/
theorem product_above_cutoff (t x : ℕ)
    (h : ∀ i < t, 256 ≤ shortcut^[i] x) :
    (2 ^ t * 256 ^ oddCount t x) * shortcut^[t] x ≤ 769 ^ oddCount t x * x := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    let y := shortcut x
    have hx : 256 ≤ x := by simpa using h 0 (by omega)
    have htail : ∀ i < t, 256 ≤ shortcut^[i] y := by
      intro i hi
      simpa only [Function.iterate_succ_apply, y] using h (i + 1) (by omega)
    have hp := ih y htail
    let o := oddCount t y
    let z := shortcut^[t] y
    change (2 ^ t * 256 ^ o) * z ≤ 769 ^ o * y at hp
    rw [Function.iterate_succ_apply]
    change (2 ^ (t + 1) * 256 ^ oddCount (t + 1) x) * z ≤
      769 ^ oddCount (t + 1) x * x
    by_cases he : x % 2 = 0
    · have hcount : oddCount (t + 1) x = o := by simp [oddCount, he, o, y]
      have hy : 2 * y ≤ x := by dsimp [y, shortcut]; rw [ite_eq_left he]; omega
      rw [hcount, Nat.pow_succ]
      calc
        (2 ^ t * 2 * 256 ^ o) * z = 2 * ((2 ^ t * 256 ^ o) * z) := by ac_rfl
        _ ≤ 2 * (769 ^ o * y) := Nat.mul_le_mul_left _ hp
        _ = 769 ^ o * (2 * y) := by ac_rfl
        _ ≤ 769 ^ o * x := Nat.mul_le_mul_left _ hy
    · have hcount : oddCount (t + 1) x = o + 1 := by
        simp [oddCount, he, o, y, Nat.add_comm]
      have hy : 512 * y ≤ 769 * x := by
        dsimp [y, shortcut]
        rw [ite_eq_right he]
        omega
      rw [hcount, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      calc
        (2 ^ t * 2 * (256 ^ o * 256)) * z =
            (2 * 256) * ((2 ^ t * 256 ^ o) * z) := by ac_rfl
        _ ≤ 512 * (769 ^ o * y) := Nat.mul_le_mul_left _ hp
        _ = 769 ^ o * (512 * y) := by ac_rfl
        _ ≤ 769 ^ o * (769 * x) := Nat.mul_le_mul_left _ hy
        _ = 769 ^ o * 769 * x := by ac_rfl

theorem densitySlack_hits_cutoff (x : ℕ) (hs : DensitySlack x) :
    ∃ t, shortcut^[t] x < 256 := by
  by_cases found : ∃ t, shortcut^[t] x < 256
  · exact found
  exfalso
  have h (t : ℕ) : 256 ≤ shortcut^[t] x :=
    Nat.le_of_not_gt (fun ht => found ⟨t, ht⟩)
  obtain ⟨b, hb, hslack⟩ := hs
  let D := x ^ 17
  obtain ⟨t, ht, hscaled⟩ := hslack (b * D)
  let o := oddCount t x
  let y := shortcut^[t] x
  have hm : b * (27 * o + D) ≤ b * (17 * t) := by
    rw [Nat.mul_add]
    change b * (27 * o) + t ≤ b * (17 * t) at hscaled
    omega
  have htime : 27 * o + D ≤ 17 * t := Nat.le_of_mul_le_mul_left hm hb
  have hy : 1 ≤ y := by have := h t; dsimp [y]; omega
  have hp : (2 ^ t * 256 ^ o) * y ≤ 769 ^ o * x :=
    product_above_cutoff t x (fun i _ => h i)
  have hpow := Nat.pow_le_pow_left hp 17
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hconstant : 769 ^ 17 ≤ 2 ^ 27 * 256 ^ 17 := by decide
  have hbound : 769 ^ (o * 17) ≤ 2 ^ (27 * o) * 256 ^ (o * 17) := by
    have hh := Nat.pow_le_pow_left hconstant o
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 17 o] using hh
  have hscale : 2 ^ (27 * o + D) ≤ 2 ^ (t * 17) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hlower : 2 ^ (27 * o + D) * 256 ^ (o * 17) ≤
      (2 ^ (t * 17) * 256 ^ (o * 17)) * y ^ 17 := by
    calc
      _ ≤ 2 ^ (t * 17) * 256 ^ (o * 17) := Nat.mul_le_mul_right _ hscale
      _ ≤ _ := by
        have hyy : 1 ≤ y ^ 17 := Nat.pow_pos hy
        simpa using Nat.mul_le_mul_left (2 ^ (t * 17) * 256 ^ (o * 17)) hyy
  have combined : (2 ^ (27 * o) * 256 ^ (o * 17)) * 2 ^ D ≤
      (2 ^ (27 * o) * 256 ^ (o * 17)) * D := by
    rw [← show 2 ^ (27 * o + D) * 256 ^ (o * 17) =
      (2 ^ (27 * o) * 256 ^ (o * 17)) * 2 ^ D by
        simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm]]
    exact hlower.trans (hpow.trans (Nat.mul_le_mul_right _ hbound))
  have hf : 0 < 2 ^ (27 * o) * 256 ^ (o * 17) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hcontra : 2 ^ D ≤ D := Nat.le_of_mul_le_mul_left combined hf
  exact (Nat.not_le_of_gt (Nat.lt_two_pow_self)) hcontra

theorem shortcut_pos (x : ℕ) (hx : 0 < x) : 0 < shortcut x := by
  unfold shortcut
  split <;> omega

theorem shortcut_iterate_pos (x t : ℕ) (hx : 0 < x) : 0 < shortcut^[t] x := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (shortcut x) (shortcut_pos x hx)

-- Kernel checking the finite orbit table evaluates up to 255 × 150 shortcut steps.
private theorem short_orbit_table :
    (List.range 255).all (fun i => decide
      (shortcut^[150] (i + 1) = 1 ∨ shortcut^[150] (i + 1) = 2)) = true := by
  decide

theorem small_seed_hits_one (x : ℕ) (hx : 0 < x) (hsmall : x < 256) :
    ∃ t, shortcut^[t] x = 1 := by
  have hmem : x - 1 ∈ List.range 255 := List.mem_range.mpr (by omega)
  have hcase := of_decide_eq_true (List.all_eq_true.mp short_orbit_table _ hmem)
  rw [show x - 1 + 1 = x by omega] at hcase
  rcases hcase with h1 | h2
  · exact ⟨150, h1⟩
  · refine ⟨151, ?_⟩
    rw [show 151 = 1 + 150 by decide, Function.iterate_add_apply, h2]
    decide

theorem densitySlack_hits_one (x : ℕ) (hx : 0 < x) (hs : DensitySlack x) :
    ∃ t, shortcut^[t] x = 1 := by
  obtain ⟨i, hi⟩ := densitySlack_hits_cutoff x hs
  obtain ⟨j, hj⟩ := small_seed_hits_one (shortcut^[i] x) (shortcut_iterate_pos x i hx) hi
  exact ⟨j + i, by rw [Function.iterate_add_apply, hj]⟩

theorem oddCount_add (a b x : ℕ) :
    oddCount (a + b) x = oddCount a x + oddCount b (shortcut^[a] x) := by
  induction a generalizing x with
  | zero => simp [oddCount]
  | succ a ih =>
    rw [Nat.succ_add, oddCount, oddCount, Function.iterate_succ_apply, ih]
    omega

theorem oddCount_le (t x : ℕ) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    have ht := ih (shortcut x)
    rw [oddCount]
    split <;> omega

theorem oddCount_one_cycle (s : ℕ) : oddCount (2 * s) 1 = s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 + 2 * s by omega, oddCount_add,
      show shortcut^[2] 1 = 1 by decide, show oddCount 2 1 = 1 by decide, ih]
    omega

theorem hits_one_densitySlack (x i : ℕ) (hi : shortcut^[i] x = 1) :
    DensitySlack x := by
  refine ⟨1, by decide, fun N => ⟨i + 2 * (N + 11 * i), by omega, ?_⟩⟩
  rw [oddCount_add, hi, oddCount_one_cycle]
  have h := oddCount_le i x
  omega

theorem densitySlack_iff_hits_one (x : ℕ) (hx : 0 < x) :
    DensitySlack x ↔ ∃ t, shortcut^[t] x = 1 := by
  exact ⟨densitySlack_hits_one x hx, fun ⟨i, hi⟩ => hits_one_densitySlack x i hi⟩

theorem small_tail_densitySlack (v : ℕ) (hv : 0 < v) (hsmall : v < 256) :
    DensitySlack v :=
  (densitySlack_iff_hits_one v hv).mpr (small_seed_hits_one v hv hsmall)

theorem small_tail_residual (v k e : ℕ) (hv : 0 < v) (hsmall : v < 256) :
    ∃ m, 27 * m + 39 + 10 * k ≤ 44 * evenCount m v + 17 * e :=
  residue27_residual v k e (small_tail_densitySlack v hv hsmall)

-- q = 9 gives the eligible seed 36,891, with k = 0, e = 2 and positive debt 5.
theorem residue27_q9_densitySlack : DensitySlack 44321 :=
  hits_one_densitySlack 44321 49 (by decide)


/-- The criterion is nonvacuous: the positive seed 1 satisfies it. -/
theorem densitySlack_one : DensitySlack 1 :=
  hits_one_densitySlack 1 0 rfl

end Papers.manoharan_collatz_tail_density
