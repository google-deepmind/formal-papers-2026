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

variable {I O R : Type}

private theorem eval_of_agree (e : BoolExpr (I ⊕ R)) (x : I → Bool) (s z : R → Bool)
    (h : ∀ r, Netlist.reads r e → s r = z r) :
    e.eval (Sum.elim x s) = e.eval (Sum.elim x z) := by
  induction e with
  | literal a => cases a with
    | inl => rfl
    | inr r => exact h r rfl
  | const => rfl
  | not a ih => exact congrArg Bool.not (ih h)
  | gate g a b ha hb =>
    simp only [BoolExpr.eval_gate, ha (fun r hr => h r (.inl hr)), hb (fun r hr => h r (.inr hr))]
  | ite a b c ha hb hc =>
    simp only [BoolExpr.eval_ite, ha (fun r hr => h r (.inl hr)),
      hb (fun r hr => h r (.inr (.inl hr))), hc (fun r hr => h r (.inr (.inr hr)))]

/-- Section III-G.1. A register at level `l` forgets its arbitrary initial contents
and those of its fan-in cone after `l + 1` frames of a feedforward netlist. -/
theorem state_forgets (n : Netlist I O R) (level : R → Nat)
    (acyclic : ∀ j r, Netlist.reads j (n.ri r) → level j < level r)
    (s z : R → Bool) (x : Nat → I → Bool) (t : Nat) (r : R) (ht : level r < t) :
    stateAt (fun _ => n.frame) s x t r = stateAt (fun _ => n.frame) z x t r := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
    apply eval_of_agree
    intro j path
    exact ih j (Nat.lt_of_lt_of_le (acyclic j r path) (Nat.le_of_lt_succ ht))

/-- At the sequential depth of a feedforward network, a candidate valid on the
reachable PO and RI interface passes both no-assumptions checks. Levels are zero-based. -/
theorem feedforward_accepts (n m : Netlist I O R) (q : R → Bool) (level : R → Nat) (d : Nat)
    (acyclic : ∀ j r, Netlist.reads j (n.ri r) → level j < level r)
    (depth : ∀ r, level r < d)
    (valid : ∀ x t a, let s := stateAt (fun _ => n.frame) q x t
                      n.frame a s = m.frame a s) : accepts .original d n.frame m.frame q := by
  refine ⟨baseCheck_of_frame_checks _ _ _ _ (fun x t _ => valid x t (x t)), ?_⟩
  intro s x
  have same : stateAt (fun _ => n.frame) s x d = stateAt (fun _ => n.frame) q x d :=
    funext (fun r => state_forgets n level acyclic s q x d r (depth r))
  rw [same]
  exact valid x d (x d)

namespace Feedback

/-- Primary inputs of the three-register circuit in Figure 5. -/
inductive Pin where
  | a | b | c | en

/-- Two enabled registers and the register sampling input `c`. -/
inductive Reg where
  | first | second | third

/-- Figure 5 with the optional candidate of replacing the output by zero. -/
def circuit (tieLow : Bool) : Netlist Pin Unit Reg :=
  let pi (i : Pin) : BoolExpr (Pin ⊕ Reg) := .literal (.inl i)
  let ro (r : Reg) : BoolExpr (Pin ⊕ Reg) := .literal (.inr r)
  { po := fun _ => if tieLow then .const false else
        .gate .and (.gate .and (ro .first) (ro .second)) (ro .third)
    ri := fun
      | .first => .ite (pi .en) (.gate .and (pi .a) (.not (pi .b))) (ro .first)
      | .second => .ite (pi .en) (.gate .and (.not (pi .a)) (pi .b)) (ro .second)
      | .third => pi .c }

private theorem exclusive (x : Nat → Pin → Bool) (t : Nat) :
    let s := stateAt (fun _ => (circuit false).frame) (fun _ => false) x t
    (s .first && s .second) = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases he : x t .en <;> cases ha : x t .a <;> cases hb : x t .b <;>
      simp only [stateAt, Netlist.frame, circuit, BoolExpr.eval_ite, BoolExpr.eval_literal,
        Sum.elim_inl, he, BoolExpr.eval_gate, Gate.eval, BoolExpr.eval_not, ha, hb,
        Sum.elim_inr, Bool.cond_false, Bool.cond_true] <;> first | rfl | exact ih

private def hold : Pin → Bool
  | .c => true
  | _ => false

private theorem held (b : Bool) (k : Nat) :
    stateAt (fun _ => (circuit b).frame) (fun _ => true) (fun _ => hold) k = fun _ => true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r
    simp only [stateAt, ih]
    cases r <;> rfl

/-- Section III-G.2. Figure 5 has an identically zero PO after reset. At every depth
an arbitrary all-high initial state survives the prefix with the enable low. -/
theorem missed_at_every_depth :
    StrongEquiv (circuit false).frame (circuit true).frame (fun _ => false) ∧
      ∀ k b, ¬ LastCheck k (circuit b).frame (circuit false).frame (circuit true).frame := by
  constructor
  · apply strongEquiv_of_reachable
    intro s ⟨x, t, hs⟩ a
    subst s
    apply Prod.ext
    · funext o
      change ((_ && _) && _) = false
      simp only [BoolExpr.eval_literal, Sum.elim_inr]
      rw [exclusive x t]
      rfl
    · rfl
  · intro k b h
    have obs := h (fun _ => true) (fun _ => hold)
    dsimp only at obs
    rw [held] at obs
    exact Bool.noConfusion (congrArg (fun v => v.1 ()) obs)

end Feedback

end Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions
