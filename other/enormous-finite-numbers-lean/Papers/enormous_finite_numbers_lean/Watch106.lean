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

public import Papers.enormous_finite_numbers_lean.Number106

/-!
# Single-Job Dovetailer Watcher for Record 106
-/

namespace Papers.enormous_finite_numbers_lean.Record106

@[expose] public section

/-!
Inspect a single slot without materializing the other runs. With no
arguments, compute three full snapshots and test every slot. With a
round, binary input and pairs of instructions, evaluate just the one job.
The only time bound is the supplied round. No stopping oracle is used.
-/

namespace Dovetail.Watch

/-- Return the first observed halt. A job that halts costs no more work
after its first halt, even when the requested round is enormous. -/
def scan (m : Machine) (now : Nat) (head : Head) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    match step m (some head) with
    | none => some (now+1)
    | some next => scan m (now+1) next fuel

/-- Definition of `first`. -/
def first (p : Job) (steps : Nat) :=
  scan p.code 0 ⟨0,[],p.input⟩ steps

theorem agrees (p : Job) (fuel now : Nat) (x : Head) (h : run p now = some x) :
    match scan p.code now x fuel with
    | none => run p (now+fuel) ≠ none
    | some t => now < t ∧ t ≤ now+fuel ∧ run p t = none ∧
        ∀ j, now < j → j < t → run p j ≠ none := by
  induction fuel generalizing now x with
  | zero => simp [scan,h]
  | succ k ih =>
    have e : run p (now+1) = step p.code (some x) := by rw [run,h]
    cases a : step p.code (some x) with
    | none =>
      simp only [scan,a]
      exact ⟨by omega,by omega,e.trans a,fun j u v => by omega⟩
    | some y =>
      have u := ih (now+1) y (e.trans a)
      simp only [scan,a,show now+(k+1) = (now+1)+k by omega]
      cases b : scan p.code (now+1) y k with
      | none => rw [b] at u;exact u
      | some t =>
        rw [b] at u
        obtain ⟨f,g,i,l⟩ := u
        refine ⟨by omega,g,i,fun j lo hi => ?_⟩
        by_cases q : j = now+1
        · rw [q,e,a];simp
        · exact l j (by omega) hi

theorem firstSpec (p : Job) (steps : Nat) :
    match first p steps with
    | none => run p steps ≠ none
    | some t => 0 < t ∧ t ≤ steps ∧ run p t = none ∧
        ∀ j, j < t → run p j ≠ none := by
  have u := agrees p steps 0 ⟨0,[],p.input⟩ rfl
  unfold first
  rw [Nat.zero_add] at u
  cases a : scan p.code 0 ⟨0,[],p.input⟩ steps with
  | none => rw [a] at u;exact u
  | some t =>
    rw [a] at u
    obtain ⟨f,g,i,l⟩ := u
    refine ⟨f,g,i,fun j v => ?_⟩
    cases j with
    | zero => simp [run,start]
    | succ j => exact l _ (Nat.zero_lt_succ j) v

instance (a : Action) (q : Nat) : Decidable (a.legal q) := by
  cases a <;> unfold Action.legal <;> infer_instance

instance (p : Job) : Decidable p.valid := by unfold Job.valid; infer_instance

/-- Definition of `bit`. -/
def bit : Char → Option Bool
  | '0' => some false
  | '1' => some true
  | _ => none

/-- Definition of `parseAction`. -/
def parseAction (s : String) : Option Action := do
  match s.toList with
  | ['H'] => return .halt
  | x :: d :: dst =>
    let w ← bit x
    guard (d == 'R' || d == 'L')
    return .go w (d == 'R') (← (String.ofList dst).toNat?)
  | _ => none

/-- Definition of `parseTable`. -/
def parseTable : List String → Option Machine
  | [] => some []
  | [_] => none
  | a :: b :: tail => do
    return (← parseAction a, ← parseAction b) :: (← parseTable tail)

/-- Definition of `parse`. -/
def parse (args : List String) : Option (Nat × Job) := do
  let n :: w :: ds := args | none
  let p : Job := ⟨← parseTable ds, ← w.toList.mapM bit⟩
  if p.valid then return (← n.toNat?,p)
  else none

/-- Definition of `query`. -/
def query (r : Nat) (p : Job) : String :=
  let i := locate p
  let heading := s!"Round {r}, slot {i}, cost {p.cost}. "
  if r ≤ p.cost then heading ++ s!"No bit yet. The job joins at round {p.cost+1}."
  else
    match first p (r-p.cost) with
    | some t => heading ++ s!"Bit 1. First halt at step {t}, round {p.cost+t}."
    | none => heading ++ s!"Bit 0. Still running at step {r-p.cost}."

/-- Check the projection against complete histories, including the
arithmetic address calculation and the first-halt decoder. -/
def demo : IO Unit := do
  for r in [1,2,3] do
    let z := output r
    let row := roster r
    let mut count := 0
    for (p,i) in row.zipIdx do
      let seen := first p (r-p.cost)
      unless locate p == i && z.testBit i == seen.isSome && decode z p == seen do
        throw <| IO.userError s!"Slot {i} disagrees at round {r}"
      if seen.isSome then count := count+1
    IO.println (s!"Round {r}. Verified {row.length} slots, {count} halted, " ++
      s!"{z.log2+1} bits in the history.")
    if r == 2 then IO.println s!"The 29-bit example is {z}."
  let p : Job := ⟨[(.go false false 1,.go true true 0),(.halt,.go false true 0)],
    [true,true,true]⟩
  IO.println "Projecting the two-state example on input 111."
  for r in [5,11,12] do IO.println (query r p)

end Dovetail.Watch

open Dovetail.Watch

/-- Definition of `main`. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    demo
    return 0
  if let some (r,p) := parse args then
    IO.println (query r p)
    return 0
  IO.eprintln "Expected ROUND INPUT and two actions per state, for reading 0 then 1."
  IO.eprintln ("Use binary input or an empty string. " ++
    "An action is H or e.g. 1R0 (write 1, move right, enter state 0).")
  IO.eprintln "Example arguments for the two-state machine on input 111 are 12 111 0L1 1R0 H 0R0"
  return 2

end

end Papers.enormous_finite_numbers_lean.Record106
