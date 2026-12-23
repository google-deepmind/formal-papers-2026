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

public import Init

public section

namespace Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions

variable {I O Q R : Type}

/-- Combinational PO and RI functions for one clock cycle, with the current ROs as state. -/
abbrev Frame (I O Q : Type) := I → StateM Q O

/-- ROs at the start of cycle `t` of an unrolling whose frames can be edited independently. -/
@[expose] def stateAt (frames : Nat → Frame I O Q) (reset : Q) (x : Nat → I) : Nat → Q
  | 0 => reset
  | t + 1 => (frames t (x t) (stateAt frames reset x t)).2

/-- PO vector and RI vector observed just before the positive edge. -/
@[expose] def observe (frames : Nat → Frame I O Q) (reset : Q) (x : Nat → I) (t : Nat) : O × Q :=
  frames t (x t) (stateAt frames reset x t)

/-- Definition 1. All frame POs and the final RIs of a base unrolling. -/
@[expose] def baseView (k : Nat) (frames : Nat → Frame I O Q) (q : Q) (x : Nat → I) :
    (Fin k → O) × Q :=
  (fun t => (observe frames q x t).1, stateAt frames q x k)

/-- Definition 3. The two circuits start in their respective reset states. -/
@[expose] def SeqEquiv (n : Frame I O Q) (q : Q) (m : Frame I O R) (r : R) : Prop :=
  ∀ x t, (observe (fun _ => n) q x t).1 = (observe (fun _ => m) r x t).1

/-- Definition 3, strong form, with the same register interface and initial state. -/
@[expose] def StrongEquiv (n m : Frame I O Q) (q : Q) : Prop :=
  ∀ x t, observe (fun _ => n) q x t = observe (fun _ => m) q x t

/-- Lemma 1. Agreement of PO and RI functions on reachable states suffices. -/
theorem strongEquiv_of_reachable (n m : Frame I O Q) (q : Q)
    (h : ∀ (s : Q), (∃ x t, stateAt (fun _ => n) q x t = s) → ∀ a, n a s = m a s) :
    StrongEquiv n m q := by
  intro x t
  have hs (i : Nat) : stateAt (fun _ => n) q x i = stateAt (fun _ => m) q x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact congrArg Prod.snd ((h _ ⟨x, i, rfl⟩ (x i)).trans (congrArg (m (x i)) ih))
  exact (h _ ⟨x, t, rfl⟩ (x t)).trans (congrArg _ (hs t))

/-- State obtained by starting a suffix of a run at its actual boundary state. -/
theorem stateAt_add (n : Frame I O Q) (q : Q) (x : Nat → I) (a b : Nat) :
    stateAt (fun _ => n) q x (a + b) =
      stateAt (fun _ => n) (stateAt (fun _ => n) q x a) (fun i => x (a + i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun s => (n (x (a + b)) s).2) ih

/-- Base miter with the candidate applied in all frames, as stated in Lemma 2. -/
@[expose] def BaseCheck (k : Nat) (n m : Frame I O Q) (q : Q) : Prop :=
  ∀ x, baseView k (fun _ => n) q x = baseView k (fun _ => m) q x

/-- Last-frame miter with arbitrary first-frame ROs. The prefix is shared by both sides. -/
@[expose] def LastCheck (k : Nat) (pre n m : Frame I O Q) : Prop :=
  ∀ q x, let s := stateAt (fun _ => pre) q x k
         n (x k) s = m (x k) s

private theorem agree_after (k : Nat) (pre n m : Frame I O Q) (q : Q)
    (last : LastCheck k pre n m) (x : Nat → I) (t : Nat) (ht : k ≤ t) :
    n (x t) (stateAt (fun _ => pre) q x t) = m (x t) (stateAt (fun _ => pre) q x t) := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a + k := ⟨t - k, by omega⟩
  rw [stateAt_add]
  exact last (stateAt (fun _ => pre) q x a) (fun i => x (a + i))

private theorem equiv_from_boundary (k : Nat) (n m : Frame I O Q) (q : Q)
    (base : BaseCheck k n m q)
    (last : LastCheck k n n m ∨ LastCheck k m n m) : SeqEquiv n q m q := by
  intro x t
  by_cases early : t < k
  · exact congrArg (fun v => v.1 ⟨t, early⟩) (base x)
  have boundary : stateAt (fun _ => n) q x k = stateAt (fun _ => m) q x k :=
    congrArg Prod.snd (base x)
  have advance (i : Nat) (hi : k ≤ i)
      (same : stateAt (fun _ => n) q x i = stateAt (fun _ => m) q x i) :
      observe (fun _ => n) q x i = observe (fun _ => m) q x i := by
    unfold observe
    rcases last with hn | hm
    · exact (agree_after k n n m q hn x i hi).trans (congrArg _ same)
    · exact (congrArg (n (x i)) same).trans (agree_after k m n m q hm x i hi)
  have states (j : Nat) :
      stateAt (fun _ => n) q x (k + j) = stateAt (fun _ => m) q x (k + j) := by
    induction j with
    | zero => exact boundary
    | succ j ih => exact congrArg Prod.snd (advance (k + j) (Nat.le_add_right k j) ih)
  obtain ⟨j, rfl⟩ : ∃ j, t = k + j := ⟨t - k, by omega⟩
  exact congrArg Prod.fst (advance _ (by omega) (states j))

/-- Lemma 2. The last frame is edited after an unmodified inductive prefix. -/
theorem seqEquiv_of_unroll (k : Nat) (n m : Frame I O Q) (q : Q)
    (base : BaseCheck k n m q) (last : LastCheck k n n m) : SeqEquiv n q m q :=
  equiv_from_boundary k n m q base (.inl last)

/-- The corresponding result for the modified prefix of Algorithm 2, lines 11–12. -/
theorem seqEquiv_of_assumed_unroll (k : Nat) (n m : Frame I O Q) (q : Q)
    (base : BaseCheck k n m q) (last : LastCheck k m n m) : SeqEquiv n q m q :=
  equiv_from_boundary k n m q base (.inr last)

/-- Exact extra condition for the stronger intermediate claim in the proof of Theorem 1.
Definition 1 already checks the final RIs, leaving only the internal RI boundaries. -/
theorem strongEquiv_iff_internal_states (k : Nat) (n m : Frame I O Q) (q : Q)
    (base : BaseCheck k n m q) (last : LastCheck k n n m) :
    StrongEquiv n m q ↔ ∀ x t, t < k →
      stateAt (fun _ => n) q x t = stateAt (fun _ => m) q x t := by
  constructor
  · intro h x t _
    cases t with
    | zero => rfl
    | succ t => exact congrArg Prod.snd (h x t)
  · intro internal x t
    have states (j : Nat) : stateAt (fun _ => n) q x j = stateAt (fun _ => m) q x j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rcases Nat.lt_trichotomy (j + 1) k with h | h | h
        · exact internal x _ h
        · rw [h]
          exact congrArg Prod.snd (base x)
        · exact congrArg Prod.snd ((agree_after k n n m q last x j (by omega)).trans
            (congrArg (m (x j)) ih))
    exact Prod.ext (seqEquiv_of_unroll k n m q base last x t) (states (t + 1))

end Papers.scalable_sequential_logic_synthesis_using_observability_dont_care_conditions
