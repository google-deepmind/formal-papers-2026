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

public import Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions.Registers

public section

namespace Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions

variable {I O R Q : Type}

/-- The base unrolling after the first `j` frames have been edited. -/
@[expose] def staged (j : Nat) (n m : Frame I O Q) (t : Nat) : Frame I O Q :=
  if t < j then m else n

private theorem baseView_congr (k : Nat) (f g : Nat → Frame I O Q) (q : Q)
    (x : Nat → I) (h : ∀ t < k, f t = g t) : baseView k f q x = baseView k g q x := by
  have states (t : Nat) (ht : t ≤ k) : stateAt f q x t = stateAt g q x t := by
    induction t with
    | zero => rfl
    | succ i ih => simp only [stateAt, h i (by omega), ih (by omega)]
  apply Prod.ext
  · funext t
    change (f t (x t) _).1 = (g t (x t) _).1
    rw [h t t.isLt, states t (Nat.le_of_lt t.isLt)]
  · exact states k (Nat.le_refl _)

/-- A checker whose observation window ends at the current RIs and POs gives the
joint base premise even when it checks the original base frames independently. -/
theorem baseCheck_of_frame_checks (k : Nat) (n m : Frame I O Q) (q : Q)
    (localChecks : ∀ x t, t < k → let s := stateAt (fun _ => n) q x t
                                  n (x t) s = m (x t) s) : BaseCheck k n m q := by
  intro x
  have states (t : Nat) (ht : t ≤ k) :
      stateAt (fun _ => n) q x t = stateAt (fun _ => m) q x t := by
    induction t with
    | zero => rfl
    | succ i ih =>
      exact congrArg Prod.snd ((localChecks x i (by omega)).trans
        (congrArg (m (x i)) (ih (by omega))))
  apply Prod.ext
  · funext t
    exact congrArg Prod.fst ((localChecks x t t.isLt).trans
      (congrArg (m (x t)) (states t (Nat.le_of_lt t.isLt))))
  · exact states k (Nat.le_refl _)

/-- Algorithm 2 tests each base frame with all earlier edits in place. -/
@[expose] def StagedCheck (k : Nat) (n m : Frame I O Q) (q : Q) : Prop :=
  ∀ j < k, ∀ x, baseView k (staged j n m) q x = baseView k (staged (j + 1) n m) q x

/-- Composing successful adjacent miter checks gives the all-frame base premise of Lemma 2. -/
theorem baseCheck_of_staged (k : Nat) (n m : Frame I O Q) (q : Q)
    (h : StagedCheck k n m q) : BaseCheck k n m q := by
  intro x
  have chain (j : Nat) (hj : j ≤ k) :
      baseView k (staged 0 n m) q x = baseView k (staged j n m) q x := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (h j (by omega) x)
  calc
    _ = baseView k (staged 0 n m) q x := baseView_congr _ _ _ _ _ (by simp [staged])
    _ = baseView k (staged k n m) q x := chain k (Nat.le_refl _)
    _ = _ := baseView_congr _ _ _ _ _ (fun t ht => by simp [staged, ht])

/-- Base observation ports and inductive-prefix choices used to validate a candidate. -/
inductive Mode where
  /-- Lemma 2 tests the last frame following the original network. -/
  | original
  /-- Check each original base frame at its own PO and RI ports. -/
  | withinFrame
  /-- Algorithm 2 first installs the proposed candidate throughout the inductive prefix. -/
  | assumed
  deriving DecidableEq

/-- Acceptance conditions for a candidate. Each check uses the current netlist. -/
@[expose] def accepts (mode : Mode) (k : Nat) (n m : Frame I O Q) (q : Q) : Prop :=
  match mode with
  | .original => BaseCheck k n m q ∧ LastCheck k n n m
  | .withinFrame =>
    (∀ x t, t < k → let s := stateAt (fun _ => n) q x t
                    n (x t) s = m (x t) s) ∧ LastCheck k n n m
  | .assumed => StagedCheck k n m q ∧ LastCheck k m n m

/-- A successful candidate preserves all future primary outputs. -/
theorem accepts_equiv (mode : Mode) (k : Nat) (n m : Frame I O Q) (q : Q)
    (h : accepts mode k n m q) : SeqEquiv n q m q := by
  cases mode with
  | original => exact seqEquiv_of_unroll k n m q h.1 h.2
  | withinFrame =>
    exact seqEquiv_of_unroll k n m q (baseCheck_of_frame_checks k n m q h.1) h.2
  | assumed => exact seqEquiv_of_assumed_unroll k n m q (baseCheck_of_staged k n m q h.1) h.2

/-- Candidate loop, with gate order flattened into candidate order. Rejected trial edits
are discarded. A candidate constructs its proposed replacement from the current netlist. -/
noncomputable def sweep (mode : Mode) (k : Nat) (q : R → Bool)
    (n : Netlist I O R) (edits : List (Netlist I O R → Netlist I O R)) : Netlist I O R := by
  classical
  exact match edits with
    | [] => n
    | edit :: rest =>
      let m := edit n
      let next := if accepts mode k n.frame m.frame q then m else n
      sweep mode k q next rest

/-- A successful singleton trial installs the edit in the result netlist. -/
theorem sweep_singleton (mode : Mode) (k : Nat) (q : R → Bool)
    (n : Netlist I O R) (edit : Netlist I O R → Netlist I O R)
    (h : accepts mode k n.frame (edit n).frame q) : sweep mode k q n [edit] = edit n := by
  classical
  simp [sweep, h]

private theorem sweep_equiv (mode : Mode) (k : Nat) (q : R → Bool)
    (n : Netlist I O R) (edits : List (Netlist I O R → Netlist I O R)) :
    SeqEquiv n.frame q (sweep mode k q n edits).frame q := by
  classical
  induction edits generalizing n with
  | nil => intro x t; rfl
  | cons edit rest ih =>
    rw [sweep]
    split
    next h =>
      intro x t
      exact (accepts_equiv mode k _ _ q h x t).trans (ih (edit n) x t)
    next => exact ih n

/-- Theorem 1. From their respective reset states, the input and the pruned result
of the candidate sweep emit equal PO vectors on every input sequence at every clock edge. -/
theorem synthesis_equiv (mode : Mode) (k : Nat) (q : R → Bool)
    (n : Netlist I O R) (edits : List (Netlist I O R → Netlist I O R)) :
    let result := sweep mode k q n edits
    SeqEquiv n.frame q result.prune.frame (fun r => q r.val) := by
  intro result x t
  exact (sweep_equiv mode k q n edits x t).trans (result.prune_equiv q x t)

end Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions
