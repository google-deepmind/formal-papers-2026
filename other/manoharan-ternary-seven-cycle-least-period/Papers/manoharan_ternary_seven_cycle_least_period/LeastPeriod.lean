/-
Copyright 2026 Ilakkuvaselvi Manoharan.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

/- Source paper attribution (adapted work):
A Lean Formalization of the Ternary Seven-Cycle's Least Period,
Ilakkuvaselvi Manoharan, December 10, 2026, CC BY 4.0.
https://sci-layer.vercel.app/articles/ternary-seven-cycle-least-period
OpenAI Codex assisted with the port of the author's existing proof.
-/

public import Mathlib.Data.Nat.ModEq

/-!
# The least period of the ternary seven-cycle

The map, the orbit trace from 4, and the first positive return from the paper's theorem.
-/

public section

namespace Papers.manoharan_ternary_seven_cycle_least_period

open Function

/-- The paper's ternary Collatz-type update. -/
@[expose] def step (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then (4 * n + 8) / 3 else (4 * n + 1) / 3

/-- The division on each branch has no remainder. -/
theorem branch_divisibility (n : ℕ) :
    (n % 3 = 0 → 3 ∣ n) ∧ (n % 3 = 1 → 3 ∣ 4 * n + 8) ∧ (n % 3 = 2 → 3 ∣ 4 * n + 1) := by
  refine ⟨Nat.dvd_of_mod_eq_zero, ?_, ?_⟩
  · intro hn
    apply Nat.dvd_of_mod_eq_zero
    omega
  · intro hn
    apply Nat.dvd_of_mod_eq_zero
    omega

/-- The successive states through the return to 4. -/
theorem cycle_trace : (List.range 8).map (fun k => step^[k] 4) = [4, 8, 11, 15, 5, 7, 12, 4] := by
  decide

/-- Starting from 4, the first strictly positive return time is 7. -/
theorem least_period :
    step^[7] 4 = 4 ∧ ∀ k : ℕ, 0 < k → k < 7 → step^[k] 4 ≠ 4 := by
  refine ⟨by decide, ?_⟩
  intro k hk hk7
  have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with h | h | h | h | h | h <;> subst k <;> decide

end Papers.manoharan_ternary_seven_cycle_least_period
