module

/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

/- Source paper attribution:
Brian Mingus, "Enormous Finite Numbers in Lean",
Zenodo 25637764 (2026), DOI 10.83249/s0ay-7c70, https://zenodo.org/records/25637764, CC BY 4.0.
Adapted from https://github.com/mingusb/enormous-numbers
-/

public import Papers.enormous_finite_numbers_lean.Number104

/-!
# Worked Examples for Record 104
-/

namespace Papers.enormous_finite_numbers_lean.Record104

@[expose] public section

/-! Worked examples for the tree in record 104. The tests use the actual
definitions of run and visit from record 104. -/

namespace Canopy.Examples

/-- Unfold only the top-level abbreviations in the final number. -/
theorem finalForm :
    TreeColors.hundredFourthEntry =
      finish (invest fuel (core fuel)) (invest fuel (core fuel) 0) := rfl

/-- A fork with the same incrementing leaf at each child. -/
theorem increments (n : Nat) :
    run (fun x => x + 1) (.fork fun _ => .tip) n = 2^(2*n+2) := by
  have iter (m : Nat) : batch (fun _ x => x+1) n m = n+m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [batch, ih, Nat.add_assoc]
  change 2^(batch (fun _ x => x+1) n (n+1)+1) = _
  rw [iter, Nat.two_mul, ← Nat.add_assoc n n 1]

example : run (fun n => n+1) (.fork fun _ => .tip) 2 = 64 := by decide +kernel

/-- Child zero supplies the count. Then the loop starts at zero again. -/
def inOrder (i x : Nat) := match i with
   | 0 => x + 1
   | 1 => 2*x
   | _ => x+5

/-- Definition of `swapped`. -/
def swapped (i x : Nat) := match i with
   | 0 => x + 1
   | 1 => x+5
   | _ => 2*x

theorem originalOrder : visit inOrder 2 = 4096 := by decide +kernel
theorem exchangedOrder : visit swapped 2 = 131072 := by decide +kernel
theorem orderMatters : visit inOrder 2 ≠ visit swapped 2 := by decide +kernel


end Canopy.Examples

end

end Papers.enormous_finite_numbers_lean.Record104
