/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Computability.TuringMachine.StackTuringMachine
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Papers.HeineShephard.Decidability.Machines.CockeMinsky
public import Papers.HeineShephard.Decidability.Machines.Computability

namespace Papers.HeineShephard

@[expose] public section Tm0ToRead

/-!
# Binary TM0 normalization

Mathlib's `TM0` machine may either move or write during one transition.  The read-state machine
used by the Cocke–Minsky compiler always writes and then moves.  This file implements the exact
normalization: moves take one read-state transition, while writes take a right-left excursion of
two transitions.

The two finite tape halves are encoded as natural numbers with the nearest cell in the low binary
digit.  Trailing blank cells therefore disappear canonically.
-/

open Turing

namespace Machines
namespace Undecidability
namespace TM0ToRead

/-- Interpret a low-bit-first Boolean list as a natural number. -/
def bitsNatList : List Bool → Nat
  | [] => 0
  | bit :: bits => Nat.bit bit (bitsNatList bits)

/-- The low-bit-first numeral interpretation is primitive recursive. -/
theorem bitsNatList_primrec : Primrec bitsNatList := by
  exact
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      ((Machines.Primrec.nat_bit).comp
        (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun bits => by
          induction bits with
          | nil => rfl
          | cons bit bits ih =>
              simpa only [List.foldr_cons, id_eq, bitsNatList] using
                congrArg (Nat.bit bit) ih

theorem bitsNatList_append_false (bits : List Bool) (count : Nat) :
    bitsNatList (bits ++ List.replicate count false) = bitsNatList bits := by
  induction bits with
  | nil =>
      induction count with
      | zero => rfl
      | succ count ih => simpa [bitsNatList, List.replicate_succ] using ih
  | cons bit bits ih =>
      simp [bitsNatList, ih]

/-- Interpret a blank-extended Boolean half-tape as a natural number. -/
def bitsNat (bits : ListBlank Bool) : Nat :=
  bits.liftOn bitsNatList fun before after extension => by
    obtain ⟨count, rfl⟩ := extension
    simpa using (bitsNatList_append_false before count).symm

@[simp]
theorem bitsNat_mk (bits : List Bool) :
    bitsNat (ListBlank.mk bits) = bitsNatList bits := rfl

@[simp]
theorem bitsNat_cons (bit : Bool) (bits : ListBlank Bool) :
    bitsNat (bits.cons bit) = Nat.bit bit (bitsNat bits) := by
  induction bits using ListBlank.induction_on with
  | _ bits => rfl

@[simp]
theorem bodd_bitsNat (bits : ListBlank Bool) :
    (bitsNat bits).bodd = bits.head := by
  induction bits using ListBlank.induction_on with
  | _ bits =>
      cases bits with
      | nil => rfl
      | cons bit bits => exact Nat.bodd_bit bit (bitsNatList bits)

@[simp]
theorem div2_bitsNat (bits : ListBlank Bool) :
    (bitsNat bits).div2 = bitsNat bits.tail := by
  induction bits using ListBlank.induction_on with
  | _ bits =>
      cases bits with
      | nil => rfl
      | cons bit bits => exact Nat.div2_bit bit (bitsNatList bits)

@[simp]
theorem bitsNat_div_two (bits : ListBlank Bool) :
    bitsNat bits / 2 = bitsNat bits.tail := by
  rw [← Nat.div2_val, div2_bitsNat]

@[simp]
theorem bit_head_tail_bitsNat (bits : ListBlank Bool) :
    Nat.bit bits.head (bitsNat bits.tail) = bitsNat bits := by
  rw [← bitsNat_cons, ListBlank.cons_head_tail]

/-- Finite control for the write-then-move normal form. -/
inductive State (label : Type*)
  | normal : label → Bool → State label
  | restore : label → Bool → State label
  deriving DecidableEq, Fintype

/-- Translate a binary `TM0` machine into read-state normal form. -/
def machine {label : Type*} [Inhabited label] (source : TM0.Machine Bool label) :
    CockeMinsky.Machine (State label)
  | .normal q scanned =>
      match source q scanned with
      | none => none
      | some (q', .move direction) =>
          some
            { write := scanned
              direction
              next := State.normal q' }
      | some (q', .write bit) =>
          some
            { write := bit
              direction := .right
              next := State.restore q' }
  | .restore q scanned =>
      some
        { write := scanned
          direction := .left
          next := State.normal q }

/-- Translate a binary `TM0` configuration into the two-counter read-state representation. -/
def config {label : Type*} (source : TM0.Cfg Bool label) :
    CockeMinsky.Config (State label) where
  state := .normal source.q source.Tape.head
  left := bitsNat source.Tape.left
  right := bitsNat source.Tape.right

/-- The read-state normal form refines every `TM0` transition by one or two transitions. -/
theorem respects {label : Type*} [Inhabited label] (source : TM0.Machine Bool label) :
    StateTransition.Respects (TM0.step source) (CockeMinsky.next (machine source))
      fun sourceConfig readConfig => config sourceConfig = readConfig := by
  rw [StateTransition.fun_respects]
  rintro ⟨q, ⟨head, left, right⟩⟩
  cases transition : source q head with
  | none =>
      simp [StateTransition.FRespects, TM0.step, CockeMinsky.next, machine, config, transition]
  | some command =>
      obtain ⟨q', statement⟩ := command
      cases statement with
      | move moveDirection =>
          simp only [TM0.step, transition, Option.map_some, StateTransition.FRespects]
          cases moveDirection
          · apply Relation.TransGen.single
            simp [CockeMinsky.next, machine, config, transition, Tape.move]
          · apply Relation.TransGen.single
            simp [CockeMinsky.next, machine, config, transition, Tape.move]
      | write bit =>
          simp only [TM0.step, transition, Option.map_some, StateTransition.FRespects]
          let middle : CockeMinsky.Config (State label) :=
            { state := .restore q' right.head
              left := Nat.bit bit (bitsNat left)
              right := (bitsNat right).div2 }
          have first :
              middle ∈ CockeMinsky.next (machine source)
                (config ⟨q, ⟨head, left, right⟩⟩) := by
            simp [middle, CockeMinsky.next, machine, config, transition]
          have second :
              config ⟨q', (⟨head, left, right⟩ : Tape Bool).write bit⟩ ∈
                CockeMinsky.next (machine source) middle := by
            simp [middle, CockeMinsky.next, machine, config, Tape.write, Nat.bodd_bit,
              Nat.div2_val]
          exact Relation.TransGen.head first (Relation.TransGen.single second)

/-- The normalized read-state machine halts exactly when the source `TM0` machine halts. -/
theorem halts_iff_eval_dom {label : Type*} [Inhabited label]
    (source : TM0.Machine Bool label) (initial : TM0.Cfg Bool label) :
    CockeMinsky.Halts (machine source) (config initial) ↔
      (StateTransition.eval (TM0.step source) initial).Dom := by
  rw [CockeMinsky.halts_iff_eval_dom]
  exact StateTransition.tr_eval_dom (respects source) rfl

end TM0ToRead
end Undecidability
end Machines

end Tm0ToRead

@[expose] public section FiniteTm0

/-!
# Finite restriction of supported TM0 machines

Mathlib permits infinite program-state types and records effective finiteness by a support
finset.  The downstream tag compiler needs an actual `Fintype`.  This file replaces a supported
machine by a finite state type with one canonical root state and one state for each supported
label.  The duplicate representation of the default label is harmless and keeps the construction
inhabited without choosing an element of a subtype.
-/

open Turing

namespace Machines
namespace Undecidability
namespace FiniteTM0

/-- A canonical initial state plus the labels in a finite support. -/
abbrev State {label : Type*} (support : Finset label) :=
  Unit ⊕ { q // q ∈ support }

instance {label : Type*} {support : Finset label} : Inhabited (State support) :=
  Sum.inhabitedLeft

/-- Erase the finite wrapper back to the source label type. -/
def State.value {label : Type*} [Inhabited label]
    {support : Finset label} : State support → label
  | .inl _ => default
  | .inr q => q

/-- Every wrapped state denotes a member of the support. -/
theorem State.value_mem {label : Type*} [Inhabited label]
    {source : TM0.Machine Bool label} {support : Finset label}
    (supported : TM0.Supports source ↑support) (q : State support) :
    q.value ∈ support := by
  cases q with
  | inl _ => exact supported.1
  | inr q => exact q.property

/-- Restrict a supported binary machine to an actual finite state type. -/
def machine {label : Type*} [Inhabited label] [DecidableEq label]
    (source : TM0.Machine Bool label) (support : Finset label) :
    TM0.Machine Bool (State support)
  | q, bit =>
      (source q.value bit).bind fun command =>
        if command_supported : command.1 ∈ support then
          some (.inr ⟨command.1, command_supported⟩, command.2)
        else
          none

theorem machine_eq_none {label : Type*} [Inhabited label] [DecidableEq label]
    (source : TM0.Machine Bool label) (support : Finset label)
    (q : State support) (bit : Bool)
    (transition : source q.value bit = none) :
    machine source support q bit = none := by
  simp [machine, transition]

theorem machine_eq_some {label : Type*} [Inhabited label] [DecidableEq label]
    (source : TM0.Machine Bool label) (support : Finset label)
    (supported : TM0.Supports source ↑support) (q : State support) (bit : Bool)
    (q' : label) (statement : TM0.Stmt Bool)
    (transition : source q.value bit = some (q', statement)) :
    machine source support q bit =
      some
        (.inr ⟨q', supported.2 (show (q', statement) ∈ source q.value bit by simp [transition])
          (q.value_mem supported)⟩,
          statement) := by
  have q'_supported : q' ∈ support :=
    supported.2 (show (q', statement) ∈ source q.value bit by simp [transition])
      (q.value_mem supported)
  simp [machine, transition, q'_supported]

/-- Erase a finite-state configuration back to the source machine. -/
def config {label : Type*} [Inhabited label]
    {support : Finset label} (source : TM0.Cfg Bool (State support)) :
    TM0.Cfg Bool label where
  q := source.q.value
  Tape := source.Tape

/-- The finite restriction and source machine have identical transition behavior. -/
theorem respects {label : Type*} [Inhabited label] [DecidableEq label]
    (source : TM0.Machine Bool label) (support : Finset label)
    (supported : TM0.Supports source ↑support) :
    StateTransition.Respects (TM0.step (machine source support)) (TM0.step source)
      fun finiteConfig sourceConfig => config finiteConfig = sourceConfig := by
  rw [StateTransition.fun_respects]
  rintro ⟨q, tape⟩
  cases transition : source q.value tape.head with
  | none =>
      have restricted_none := machine_eq_none source support q tape.head transition
      simp [StateTransition.FRespects, TM0.step, restricted_none, config, transition]
  | some command =>
      obtain ⟨q', statement⟩ := command
      have restricted_some :=
        machine_eq_some source support supported q tape.head q' statement transition
      cases statement with
      | move direction =>
        simp only [TM0.step, restricted_some, Option.map_some, StateTransition.FRespects]
        apply Relation.TransGen.single
        simp [TM0.step, transition, config]
        rfl
      | write symbol =>
        simp only [TM0.step, restricted_some, Option.map_some, StateTransition.FRespects]
        apply Relation.TransGen.single
        simp [TM0.step, transition, config]
        rfl

/-- The wrapped initial configuration erases to the original initial configuration. -/
theorem config_init {label : Type*} [Inhabited label]
    (support : Finset label) (input : List Bool) :
    config (TM0.init input : TM0.Cfg Bool (State support)) =
      (TM0.init input : TM0.Cfg Bool label) := rfl

/-- Finite restriction preserves and reflects halting from every input. -/
theorem eval_dom_iff {label : Type*} [Inhabited label] [DecidableEq label]
    (source : TM0.Machine Bool label) (support : Finset label)
    (supported : TM0.Supports source ↑support) (input : List Bool) :
    (StateTransition.eval (TM0.step (machine source support))
        (TM0.init input : TM0.Cfg Bool (State support))).Dom ↔
      (StateTransition.eval (TM0.step source) (TM0.init input)).Dom := by
  exact StateTransition.tr_eval_dom (respects source support supported) (config_init support input)
    |>.symm

end FiniteTM0
end Undecidability
end Machines

end FiniteTm0

@[expose] public section SeededTm2

/-!
# Rooting a TM2 machine at an arbitrary label

Mathlib's `TM2.init` starts at the default label.  A fixed universal program instead needs an
instance-selected root without replacing the ambient `Inhabited` instance.  This construction
adds one canonical root state and otherwise embeds the source labels.  The root executes the
source root statement directly, so the refinement is step-for-step rather than stuttering.
-/

open Turing

namespace Machines
namespace Undecidability
namespace SeededTM2

/-- One canonical root plus an embedded source label. -/
inductive Label (source : Type*)
  | root
  | source : source → Label source
  deriving DecidableEq

instance {source : Type*} : Inhabited (Label source) := ⟨.root⟩

/-- Erase the added root to its selected source label. -/
def Label.value {source : Type*} (root : source) : Label source → source
  | .root => root
  | .source q => q

/-- Relabel every jump in a `TM2` statement. -/
def liftStmt {stack : Type*} {symbol : stack → Type*} {source target store : Type*}
    (embed : source → target) :
    TM2.Stmt symbol source store → TM2.Stmt symbol target store
  | .push k write continuation => .push k write (liftStmt embed continuation)
  | .peek k read continuation => .peek k read (liftStmt embed continuation)
  | .pop k read continuation => .pop k read (liftStmt embed continuation)
  | .load update continuation => .load update (liftStmt embed continuation)
  | .branch test yes no => .branch test (liftStmt embed yes) (liftStmt embed no)
  | .goto next => .goto fun store => embed (next store)
  | .halt => .halt

/-- Execute a source machine from the selected root. -/
def machine {stack : Type*} {symbol : stack → Type*} {source store : Type*}
    (sourceMachine : source → TM2.Stmt symbol source store) (root : source) :
    Label source → TM2.Stmt symbol (Label source) store :=
  fun q => liftStmt .source (sourceMachine (q.value root))

/-- Erase a rooted configuration to the source configuration. -/
def config {stack : Type*} {symbol : stack → Type*} {source store : Type*}
    (root : source) :
    TM2.Cfg symbol (Label source) store → TM2.Cfg symbol source store
  | ⟨label, storeValue, tapes⟩ => ⟨label.map (Label.value root), storeValue, tapes⟩

theorem config_stepAux_liftStmt {stack : Type*} [DecidableEq stack]
    {symbol : stack → Type*} {source store : Type*}
    (embed : source → Label source) (root : source)
    (embed_value : ∀ q, Label.value root (embed q) = q)
    (statement : TM2.Stmt symbol source store) (storeValue : store)
    (tapes : ∀ k, List (symbol k)) :
    config root (TM2.stepAux (liftStmt embed statement) storeValue tapes) =
      TM2.stepAux statement storeValue tapes := by
  induction statement generalizing storeValue tapes with
  | push k write _continuation ih =>
      exact ih _ _
  | peek k read _continuation ih =>
      exact ih _ _
  | pop k read _continuation ih =>
      exact ih _ _
  | load update _continuation ih =>
      exact ih _ _
  | branch test yes no yes_ih no_ih =>
      by_cases test_true : test storeValue
      · simpa [liftStmt, TM2.stepAux, test_true] using yes_ih storeValue tapes
      · simpa [liftStmt, TM2.stepAux, test_true] using no_ih storeValue tapes
  | goto next =>
      simp [liftStmt, config, embed_value]
  | halt =>
      rfl

/-- Rooting preserves and reflects every machine transition. -/
theorem respects {stack : Type*} [DecidableEq stack]
    {symbol : stack → Type*} {source store : Type*}
    (sourceMachine : source → TM2.Stmt symbol source store) (root : source) :
    StateTransition.Respects (TM2.step (machine sourceMachine root)) (TM2.step sourceMachine)
      fun rooted sourceConfig => config root rooted = sourceConfig := by
  rw [StateTransition.fun_respects]
  rintro ⟨label, storeValue, tapes⟩
  cases label with
  | none =>
      rfl
  | some label =>
      simp only [TM2.step, machine, StateTransition.FRespects]
      apply Relation.TransGen.single
      simp only [Option.mem_def]
      simpa [TM2.step, config] using congrArg some
        (config_stepAux_liftStmt Label.source root (fun _ => rfl)
          (sourceMachine (label.value root)) storeValue tapes).symm

theorem supportsStmt_liftStmt {stack : Type*} {symbol : stack → Type*}
    {source store : Type*} [DecidableEq source] (support : Finset source)
    (statement : TM2.Stmt symbol source store)
    (supported : TM2.SupportsStmt support statement) :
    TM2.SupportsStmt (insert .root (support.image Label.source))
      (liftStmt Label.source statement) := by
  induction statement with
  | push k write continuation ih | peek k write continuation ih
  | pop k write continuation ih | load write continuation ih =>
      exact ih supported
  | branch test yes no yes_ih no_ih =>
      exact ⟨yes_ih supported.1, no_ih supported.2⟩
  | goto next =>
      intro storeValue
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨next storeValue,
        supported storeValue, rfl⟩)
  | halt =>
      trivial

/-- A finite source support lifts to a finite support containing the added root. -/
theorem supports {stack : Type*} {symbol : stack → Type*}
    {source store : Type*} [DecidableEq source] [Inhabited source]
    (sourceMachine : source → TM2.Stmt symbol source store) (root : source)
    (support : Finset source) (supported : TM2.Supports sourceMachine support)
    (root_supported : root ∈ support) :
    TM2.Supports (machine sourceMachine root)
      (insert .root (support.image Label.source)) := by
  constructor
  · change Label.root ∈ insert Label.root (support.image Label.source)
    simp
  · intro label label_mem
    apply supportsStmt_liftStmt support
    apply supported.2
    cases label with
    | root => exact root_supported
    | source q =>
        simp only [Finset.mem_insert, Label.source.injEq, reduceCtorEq, false_or,
          Finset.mem_image] at label_mem
        obtain ⟨sourceLabel, source_mem, source_eq⟩ := label_mem
        exact source_eq ▸ source_mem

end SeededTM2
end Undecidability
end Machines

end SeededTm2

@[expose] public section UniversalMachine

/-!
# A finite-state universal source machine

Mathlib proves both that `Nat.Partrec.Code.eval` is universal and that every partially recursive
function is evaluated by a verified four-stack `TM2` program.  This file composes those results
without choosing a program noncomputably: the universal interpreter remains under an existential
until a reduction proof fixes it once and for all.
-/

open Turing

namespace Machines.Undecidability

private def universalEval (v : List.Vector ℕ 2) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code v.head) v.tail.head

private theorem universalEval_partrec : Nat.Partrec' universalEval := by
  change Nat.Partrec' fun v : List.Vector ℕ 2 =>
    Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code v.head) v.tail.head
  exact Nat.Partrec'.part_iff₂.mpr
    (Nat.Partrec.Code.eval_part.comp₂
      ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst).to₂
      Computable.snd.to₂)

/-- A single `ToPartrec.Code` interprets every encoded `Nat.Partrec.Code`. -/
theorem exists_universalToPartrecCode :
    ∃ interpreter : ToPartrec.Code, ∀ source input,
      interpreter.eval [Encodable.encode source, input] =
        ((fun output => [output]) <$> Nat.Partrec.Code.eval source input) := by
  obtain ⟨interpreter, hinterpreter⟩ := ToPartrec.Code.exists_code universalEval_partrec
  refine ⟨interpreter, fun source input => ?_⟩
  have h := hinterpreter
    (⟨[Encodable.encode source, input], by simp⟩ : List.Vector ℕ 2)
  change interpreter.eval [Encodable.encode source, input] =
    ((fun output => [output]) <$>
      Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode source)) input)
    at h
  simpa using h

/-- Halting of mathlib's verified `TM2` interpreter from a concrete configuration. -/
def UniversalTM2Halts (cfg : PartrecToTM2.Cfg') : Prop :=
  (StateTransition.eval (TM2.step PartrecToTM2.tr) cfg).Dom

/-- One fixed, effectively finite `TM2` program recognizes universal code halting. -/
theorem exists_universalTM2 :
    ∃ interpreter : ToPartrec.Code, ∀ source input,
      UniversalTM2Halts
          (PartrecToTM2.init interpreter [Encodable.encode source, input]) ↔
        (Nat.Partrec.Code.eval source input).Dom := by
  obtain ⟨interpreter, hinterpreter⟩ := exists_universalToPartrecCode
  refine ⟨interpreter, fun source input => ?_⟩
  simp only [UniversalTM2Halts, PartrecToTM2.tr_eval, hinterpreter]
  simp

/-- The labels accessible to the fixed interpreter lie in an explicit finite support. -/
theorem universalTM2_finiteSupport (interpreter : ToPartrec.Code) :
    @TM2.Supports PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') PartrecToTM2.Λ'
      (Option PartrecToTM2.Γ')
      ⟨PartrecToTM2.trNormal interpreter PartrecToTM2.Cont'.halt⟩
      PartrecToTM2.tr
      (PartrecToTM2.codeSupp interpreter PartrecToTM2.Cont'.halt) :=
  PartrecToTM2.tr_supports interpreter PartrecToTM2.Cont'.halt

end Machines.Undecidability

end UniversalMachine

end Papers.HeineShephard
