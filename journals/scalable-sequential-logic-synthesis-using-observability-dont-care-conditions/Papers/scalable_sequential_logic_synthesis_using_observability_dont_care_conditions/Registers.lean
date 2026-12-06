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

public import Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions.Semantics
public import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic

public section

namespace Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions

open Std.Tactic.BVDecide

/-- Combinational fan-in cones for each PO and RI, with PI and RO leaves.
Shared combinational gates may occur in the expressions for several roots. -/
structure Netlist (I O R : Type) where
  /-- Cones driving the primary outputs. -/
  po : O → BoolExpr (I ⊕ R)
  /-- Cones driving the register inputs. -/
  ri : R → BoolExpr (I ⊕ R)

namespace Netlist

variable {I O R : Type}

/-- One positive-edge clock cycle of the netlist. -/
@[expose] def frame (n : Netlist I O R) : Frame (I → Bool) (O → Bool) (R → Bool) :=
  fun x s => (fun o => (n.po o).eval (Sum.elim x s), fun r => (n.ri r).eval (Sum.elim x s))

/-- A combinational path from an RO to the root of a gate expression. -/
@[expose] def reads (r : R) : BoolExpr (I ⊕ R) → Prop
  | .literal (.inr j) => r = j
  | .literal (.inl _) | .const _ => False
  | .not a => reads r a
  | .gate _ a b => reads r a ∨ reads r b
  | .ite a b c => reads r a ∨ reads r b ∨ reads r c

/-- Definition 2. Least closure of RO-to-PO paths under RO-to-live-RI paths. -/
inductive Live (n : Netlist I O R) : R → Prop where
  /-- The register feeds a PO through combinational logic. -/
  | output {r} (o : O) (path : reads r (n.po o)) : Live n r
  /-- The register feeds another register that can reach a PO. -/
  | register {r j} (path : reads r (n.ri j)) (next : Live n j) : Live n r

/-- Reindex the RO leaves of a retained cone by their path to a PO. -/
private def restrictCone (n : Netlist I O R) (e : BoolExpr (I ⊕ R))
    (live : ∀ r, reads r e → n.Live r) : BoolExpr (I ⊕ {r // n.Live r}) :=
  match e with
  | .literal (.inl i) => .literal (.inl i)
  | .literal (.inr r) => .literal (.inr ⟨r, live r rfl⟩)
  | .const b => .const b
  | .not a => .not (restrictCone n a live)
  | .gate g a b => .gate g (restrictCone n a (fun r h => live r (.inl h)))
      (restrictCone n b (fun r h => live r (.inr h)))
  | .ite a b c => .ite (restrictCone n a (fun r h => live r (.inl h)))
      (restrictCone n b (fun r h => live r (.inr (.inl h))))
      (restrictCone n c (fun r h => live r (.inr (.inr h))))

private theorem eval_restrictCone (n : Netlist I O R) (e : BoolExpr (I ⊕ R))
    (live : ∀ r, reads r e → n.Live r) (x : I → Bool) (s : R → Bool) :
    (restrictCone n e live).eval (Sum.elim x (fun r => s r.val)) = e.eval (Sum.elim x s) := by
  induction e with
  | literal a => cases a <;> rfl
  | const => rfl
  | not a ih => exact congrArg Bool.not (ih live)
  | gate g a b ih₁ ih₂ => simp only [restrictCone, BoolExpr.eval_gate, ih₁, ih₂]
  | ite a b c ih₁ ih₂ ih₃ => simp only [restrictCone, BoolExpr.eval_ite, ih₁, ih₂, ih₃]

/-- Keep precisely the live registers and the cones of surviving RI and PO roots. -/
def prune (n : Netlist I O R) : Netlist I O {r // n.Live r} where
  po o := restrictCone n (n.po o) (fun _ h => .output o h)
  ri j := restrictCone n (n.ri j.val) (fun _ h => .register h j.property)

/-- Deleting dangling registers preserves every PO after projecting the initial state. -/
theorem prune_equiv (n : Netlist I O R) (q : R → Bool) :
    SeqEquiv n.frame q n.prune.frame (fun r => q r.val) := by
  intro x t
  have states (i : Nat) :
      stateAt (fun _ => n.prune.frame) (fun r => q r.val) x i =
      fun r => stateAt (fun _ => n.frame) q x i r.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext r
      change (n.prune.ri r).eval (Sum.elim (x i) _) = (n.ri r.val).eval (Sum.elim (x i) _)
      rw [ih]
      exact eval_restrictCone _ _ _ _ _
  funext o
  unfold observe
  rw [states]
  exact (eval_restrictCone _ _ _ _ _).symm

end Netlist

end Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions
