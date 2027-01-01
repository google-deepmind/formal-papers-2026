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

public import Papers.enormous_finite_numbers_lean.Number107

/-!
# Worked Examples for Record 107
-/

namespace Papers.enormous_finite_numbers_lean.Record107

@[expose] public section

/-! Small fair walks. Run this file after compiling Number107. The tiny cases
are kernel proofs. The larger checks enumerate their decks with #guard. -/

namespace ReturnLaw.Examples

/-- Definition of `finish`. -/
def finish (x : Ticket) : Bool :=
  x.all fun w => w.getLast?.getD true

theorem empty :
    pool [] = [[]] ∧ pool [0] = [[[]]] ∧ hits (pool [0]) finish = 1 := by
  decide +kernel

theorem twoSteps :
    pool [1] = [[[false]],[[true]],[[true]],[[false]]] ∧
    hits (pool [1]) finish = 2 := by
  decide +kernel

theorem observations :
    report 3 [true,true,false,false,true,false] = [false,true,true] ∧
    report 3 [false,true,false,false,false,true] = [true,false,false] := by
  decide +kernel

/-- For small pools, measure the common divisor directly from all the bins. -/
def compressed (p : List Ticket) : List Ticket :=
  let rows := p.eraseDups.map fun t => (t, hits p (· == t))
  let d := rows.foldl (fun v r => Nat.gcd v r.2) 0
  rows.flatMap fun (t,k) => List.replicate (k/d) t

/-- Definition of `checkDeck`. -/
def checkDeck (p q : List Ticket) : Bool :=
  !q.isEmpty && (p ++ q).eraseDups.all fun t =>
    hits p (· == t) * q.length == hits q (· == t) * p.length

/-- Definition of `counts`. -/
def counts (ns : List Nat) : Nat × Nat × Nat × Nat :=
  let p := pool ns
  let q := compressed p
  (p.length, hits p finish, q.length, hits q finish)


end ReturnLaw.Examples

end

end Papers.enormous_finite_numbers_lean.Record107
