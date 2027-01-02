module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A finite double count for paired interval covers.
    Rows are projected sites. Columns are pairs of windows.
    The geometry that supplies the incidence hypotheses is separate. -/

namespace Papers.circle_search

@[expose] public section

open Finset
namespace PairedCover

/-- Each column hits a row at most twice. If each row needs q hits and
    a column touches at most L rows, at least N * ceil(q/2) touches are needed. -/
theorem projection (N b q L : ℕ) (hits : ℕ → ℕ → ℕ)
    (cover : ∀ x < N, q ≤ ∑ j ∈ range b, hits x j)
    (pair : ∀ x < N, ∀ j < b, hits x j ≤ 2)
    (support : ∀ j < b, ((range N).filter (fun x => 0 < hits x j)).card ≤ L) :
    N * ((q+1)/2) ≤ b * L := by
  let a (x j : ℕ) : ℕ := if 0 < hits x j then 1 else 0
  have row : ∀ x ∈ range N, (q+1)/2 ≤ ∑ j ∈ range b, a x j := by
    intro x hx
    have h := cover x (mem_range.mp hx)
    have h2 : (∑ j ∈ range b, hits x j) ≤ 2 * ∑ j ∈ range b, a x j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hh := pair x (mem_range.mp hx) j (mem_range.mp hj)
      unfold a
      split <;> omega
    omega
  have col : ∀ j ∈ range b, (∑ x ∈ range N, a x j) ≤ L := by
    intro j hj
    simpa [a, ← sum_filter] using support j (mem_range.mp hj)
  calc
    N * ((q+1)/2) = ∑ _x ∈ range N, (q+1)/2 := by simp
    _ ≤ ∑ x ∈ range N, ∑ j ∈ range b, a x j := sum_le_sum row
    _ = ∑ j ∈ range b, ∑ x ∈ range N, a x j := sum_comm
    _ ≤ ∑ _j ∈ range b, L := sum_le_sum col
    _ = b * L := by simp

/-- The extra charge at odd q, with a possible displacement E in each pair. -/
theorem odd_charge (N b k h E : ℕ) (hits : ℕ → ℕ → ℕ)
    (cover : ∀ x < N, 2 * k + 1 ≤ ∑ j ∈ range b, hits x j)
    (pair : ∀ x < N, ∀ j < b, hits x j ≤ 2)
    (support : ∀ j < b, ((range N).filter (fun x => 0 < hits x j)).card ≤ (2 * k + 1) * h + E) :
    N * (k + 1) ≤ b * ((2 * k + 1) * h + E) := by
  have hs := projection N b (2 * k + 1) ((2 * k + 1) * h + E) hits cover pair support
  rwa [show (2 * k + 1 + 1) / 2 = k + 1 by omega] at hs
/-- At the polygon sizes N = q k H, H = ceil(q/2) k, the incidence
    bound rules out all two-batch budgets strictly below 2H-1. -/
theorem two_batches (q k b s : ℕ) (hq : 0 < q)
    (H : ℕ) (hH : H = (q + 1) / 2 * k)
    (hits : ℕ → ℕ → ℕ)
    (cover : ∀ x < q * k * H, q ≤ ∑ j ∈ range b, hits x j)
    (pair : ∀ x < q * k * H, ∀ j < b, hits x j ≤ 2)
    (support : ∀ j < b,
      ((range (q * k * H)).filter (fun x => 0 < hits x j)).card ≤ q * (s + 1)) :
    2 * H ≤ b + s + 1 := by
  have hp := projection (q * k * H) b q (q * (s + 1)) hits cover pair support
  have ha : H ^ 2 ≤ b * (s + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      q * H ^ 2 = q * k * H * ((q + 1) / 2) := by rw [hH]; ring
      _ ≤ b * (q * (s + 1)) := hp
      _ = q * (b * (s + 1)) := by ring
  have ha' : (H : ℤ) ^ 2 ≤ (b : ℤ) * (s + 1) := by exact_mod_cast ha
  have hb : (2 : ℤ) * H ≤ b + s + 1 := by
    have hc : ((2 : ℤ) * H) ^ 2 ≤ ((b : ℤ) + s + 1) ^ 2 := by
      nlinarith [sq_nonneg ((b : ℤ) - (s + 1))]
    nlinarith [show (0 : ℤ) ≤ b + s + 1 by positivity]
  exact_mod_cast hb
end PairedCover


end

end Papers.circle_search
