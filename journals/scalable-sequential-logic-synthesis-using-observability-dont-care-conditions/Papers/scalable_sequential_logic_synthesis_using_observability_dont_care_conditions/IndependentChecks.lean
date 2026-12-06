/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
Adapted from “Scalable Sequential Logic Synthesis Using Observability Don’t Care Conditions”
by Dewmini Sudara Marakkalage, Eleonora Testa, Giulia Meuli, Walter Lau Neto, Alan Mishchenko,
Giovanni De Micheli and Luca Amarù (2026), https://doi.org/10.1109/TCAD.2025.3583206.
Source licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
This Lean formalization adapts the definitions and supplies machine-checked proofs.
-/

public import Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions.Main

public section

namespace Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions

open Std.Tactic.BVDecide

/-- Each trial edits exactly one frame and compares the entire base unrolling at its
Definition 1 output ports. All other frames are restored to their original versions. -/
def IsolatedCheck {I O Q : Type} (k : Nat) (n m : Frame I O Q) (q : Q) : Prop :=
  ∀ j < k, ∀ x, baseView k (fun _ => n) q x =
    baseView k (fun t => if t = j then m else n) q x

namespace IsolatedExample

/-- Two phase bits and a flag sampled in the first cycle. -/
inductive Cell where
  | first | second | flag
  deriving DecidableEq

/-- A shared gate drives both an RI cone and a PO cone. Its last fanin is tied low by the edit. -/
def circuit (tieLow : Bool) : Netlist Unit Unit Cell :=
  let ro (r : Cell) : BoolExpr (Unit ⊕ Cell) := .literal (.inr r)
  let masked := if tieLow then .const false else .not (.gate .and (ro .first) (ro .second))
  let enable := BoolExpr.gate .and (.gate .or (ro .first) (ro .second)) masked
  let observed := BoolExpr.gate .and (ro .second) (.gate .and (.not (ro .flag)) (.not enable))
  { po := fun _ => .gate .xor (.literal (.inl ())) observed
    ri := fun
      | .first => .const false
      | .second => ro .first
      | .flag => .gate .and (ro .first) enable }

/-- Only the first phase bit is high at reset. -/
def reset : Cell → Bool
  | .first => true
  | _ => false

/-- On the whole-unrolling, independent-trial reading of Algorithm 1 line 6, every
individual trial and the inductive miter pass. Applying the edit throughout changes a PO. -/
theorem independent_trials_fail :
    IsolatedCheck 2 (circuit false).frame (circuit true).frame reset ∧
    LastCheck 2 (circuit false).frame (circuit false).frame (circuit true).frame ∧
    ¬ BaseCheck 2 (circuit false).frame (circuit true).frame reset ∧
    ¬ SeqEquiv (circuit false).frame reset (circuit true).frame reset := by
  have differs : let x : Nat → Unit → Bool := fun _ _ => false
                 (observe (fun _ => (circuit false).frame) reset x 1).1 () ≠
                   (observe (fun _ => (circuit true).frame) reset x 1).1 () := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj x
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> apply Prod.ext
    all_goals first
      | funext (i : Fin 2) o
        obtain ⟨i, hi⟩ := i
        have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl <;> rfl
      | funext (r : Cell)
        cases r <;> rfl
  · intro s x
    apply Prod.ext
    · funext o
      rfl
    · funext r
      cases r <;> rfl
  · intro h
    exact differs (congrArg (fun v => v.1 (1 : Fin 2) ()) (h (fun _ _ => false)))
  · intro h
    exact differs (congrFun (h (fun _ _ => false) 1) ())

end IsolatedExample

end Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions
