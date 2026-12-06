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

namespace Pulse

/-- A pulse generator, a one-cycle phase marker and an unused feedback register. -/
inductive Cell where
  | phase | pulse | unused
  deriving DecidableEq

/-- Tying the phase-to-pulse wire low removes a transient pulse. -/
@[expose] def circuit (tieLow : Bool) : Netlist Unit Unit Cell where
  po _ := .gate .xor (.literal (.inl ()))
    (.gate .and (.literal (.inr .pulse)) (.literal (.inr .phase)))
  ri
    | .phase => .const false
    | .pulse => if tieLow then .const false else .literal (.inr .phase)
    | .unused => .not (.literal (.inr .unused))

/-- Reset sets just the phase marker. -/
@[expose] def reset : Cell → Bool
  | .phase => true
  | _ => false

private theorem view_two (f : Nat → Frame (Unit → Bool) (Unit → Bool) (Cell → Bool))
    (g : Nat → Frame (Unit → Bool) (Unit → Bool) (Cell → Bool))
    (x : Nat → Unit → Bool)
    (early : ∀ i : Fin 2, ∀ o, (observe f reset x i).1 o = (observe g reset x i).1 o)
    (late : ∀ r, stateAt f reset x 2 r = stateAt g reset x 2 r) :
    baseView 2 f reset x = baseView 2 g reset x :=
  Prod.ext (funext (fun i => funext (early i))) (funext late)

private theorem all_edits (f g : Nat → Bool) (x : Nat → Unit → Bool) :
    baseView 2 (fun i => (circuit (f i)).frame) reset x =
      baseView 2 (fun i => (circuit (g i)).frame) reset x := by
  apply view_two
  · intro i o
    obtain ⟨i, hi⟩ := i
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · rfl
    · cases h : f 0 <;> cases h' : g 0 <;>
        simp [observe, stateAt, Netlist.frame, circuit, reset, Gate.eval, h, h']
  · intro r
    cases r <;> cases h : f 1 <;> cases h' : g 1 <;>
      simp [stateAt, Netlist.frame, circuit, reset, h, h']

private theorem last_two (b : Bool) :
    LastCheck 2 (circuit b).frame (circuit false).frame (circuit true).frame := by
  intro s x
  apply Prod.ext
  · rfl
  · funext r
    cases r <;> rfl

/-- A genuine single-wire edit passes both algorithms and changes a register after one edge.
The PO varies with the primary input. -/
theorem accepted_transient :
    accepts .original 2 (circuit false).frame (circuit true).frame reset ∧
    accepts .assumed 2 (circuit false).frame (circuit true).frame reset ∧
    ¬ StrongEquiv (circuit false).frame (circuit true).frame reset ∧
    ((circuit false).frame (fun _ => false) reset).1 ≠
      ((circuit false).frame (fun _ => true) reset).1 := by
  refine ⟨⟨all_edits (fun _ => false) (fun _ => true), last_two false⟩, ⟨?_, last_two true⟩,
    ?_, ?_⟩
  · intro j _ x
    have stage (l t : Nat) :
        staged l (circuit false).frame (circuit true).frame t =
          (circuit (decide (t < l))).frame := by
      by_cases h : t < l <;> simp [staged, h]
    simp only [funext (stage j), funext (stage (j + 1))]
    exact all_edits _ _ x
  · intro h
    exact Bool.noConfusion (congrArg (fun v => v.2 Cell.pulse) (h (fun _ _ => false) 0))
  · intro h
    exact Bool.noConfusion (congrArg (fun v => v ()) h)

/-- The syntactically live pulse and the genuinely dangling feedback register coexist. -/
theorem live_and_dangling (b : Bool) :
    (circuit b).Live .pulse ∧ ¬ (circuit b).Live .unused := by
  constructor
  · exact .output () (.inr (.inl rfl))
  · intro h
    have noUnused {r : Cell} (hr : (circuit b).Live r) : r ≠ .unused := by
      induction hr with
      | @output r o path =>
        intro he
        subst r
        simp [circuit, Netlist.reads] at path
      | @register r j path _ ih =>
        intro he
        subst r
        cases j with
        | phase => exact path.elim
        | pulse => cases b <;> simp [circuit, Netlist.reads] at path
        | unused => exact ih rfl
    exact noUnused h rfl

/-- An accepted change goes through the candidate loop and its dangling register is pruned. -/
theorem edited_and_pruned :
    sweep .assumed 2 reset (circuit false) [fun _ => circuit true] = circuit true ∧
    ¬ (circuit true).Live .unused ∧
    SeqEquiv (circuit false).frame reset (circuit true).prune.frame (fun r => reset r.val) := by
  have installed := sweep_singleton .assumed 2 reset (circuit false) (fun _ => circuit true)
    accepted_transient.2.1
  refine ⟨installed, (live_and_dangling true).2, ?_⟩
  have eqv := synthesis_equiv .assumed 2 reset (circuit false) [fun _ => circuit true]
  exact (congrArg (fun n : Netlist Unit Unit Cell =>
    SeqEquiv (circuit false).frame reset n.prune.frame (fun r => reset r.val)) installed).mp eqv

end Pulse

end Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions
