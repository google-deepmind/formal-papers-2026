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

public import Papers.HeineShephard.Decidability.Machines.CockeMinsky
public import Papers.HeineShephard.Decidability.Machines.CockeMinskyAvoidance
public import Papers.HeineShephard.Decidability.Machines.Computability
public import Papers.HeineShephard.Decidability.Machines.Halting
public import Papers.HeineShephard.Decidability.Machines.TwoTagSource
public import Papers.HeineShephard.Decidability.Machines.UniversalMachine
public import TauCeti.Computability.Primrec.List

namespace Papers.HeineShephard

@[expose] public section UniversalTm0

/-!
# A fixed universal binary TM0 machine

Mathlib's verified universal interpreter is translated through its `TM2 → TM1`, finite-alphabet
`TM1 → TM1`, and `TM1 → TM0` compilers.  The final support restriction replaces mathlib's
finitely supported label type by an actual finite type.
-/

open Turing

namespace Machines
namespace Undecidability
namespace UniversalTM0

/-- The four stack names used by the partial-recursive-function compiler. -/
scoped instance partrecToTM2KPrimeFintype : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete index := by cases index <;> simp

/-- The alphabet emitted by the four-stack-to-one-tape compiler. -/
abbrev StackAlphabet :=
  @TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

/-- Labels of the rooted four-stack interpreter after one-tape translation. -/
abbrev StackLabel :=
  @TM2to1.Λ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
    (SeededTM2.Label PartrecToTM2.Λ') (Option PartrecToTM2.Γ')

/-- Labels of the fixed-alphabet binary translation. -/
abbrev BinaryLabel :=
  @TM1to1.Λ' StackAlphabet StackLabel (Option PartrecToTM2.Γ')

/-- Fixed-width binary alphabet coding chosen once for the universal interpreter. -/
noncomputable def binaryWidth : Nat :=
  (TM1to1.exists_enc_dec (Γ := StackAlphabet)).choose

/-- Fixed-width binary encoder for the stack alphabet. -/
noncomputable def binaryEncode : StackAlphabet → List.Vector Bool binaryWidth :=
  (TM1to1.exists_enc_dec (Γ := StackAlphabet)).choose_spec.choose

/-- Decoder inverse to `binaryEncode` on encoded stack symbols. -/
noncomputable def binaryDecode : List.Vector Bool binaryWidth → StackAlphabet :=
  (TM1to1.exists_enc_dec (Γ := StackAlphabet)).choose_spec.choose_spec.choose

theorem binaryEncode_blank :
    binaryEncode default = List.Vector.replicate binaryWidth false :=
  (TM1to1.exists_enc_dec (Γ := StackAlphabet)).choose_spec.choose_spec.choose_spec.1

theorem binaryDecode_encode (symbol : StackAlphabet) :
    binaryDecode (binaryEncode symbol) = symbol :=
  (TM1to1.exists_enc_dec (Γ := StackAlphabet)).choose_spec.choose_spec.choose_spec.2 symbol

/-- The `TM1` tape emitted from the universal interpreter's four-stack input. -/
def stackInput (input : List ℕ) : List StackAlphabet :=
  TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList input)

/-- Fixed-width binary spelling of `stackInput`. -/
noncomputable def binaryInput (input : List ℕ) : List Bool :=
  (stackInput input).flatMap fun symbol => (binaryEncode symbol).toList

private def bitSymbol : Bool → PartrecToTM2.Γ'
  | false => .bit0
  | true => .bit1

private theorem trNum_bit1 (number : Num) :
    PartrecToTM2.trNum number.bit1 =
      PartrecToTM2.Γ'.bit1 :: PartrecToTM2.trNum number := by
  cases number <;> rfl

private theorem trNum_bit0 {number : Num} (nonzero : number ≠ 0) :
    PartrecToTM2.trNum number.bit0 =
      PartrecToTM2.Γ'.bit0 :: PartrecToTM2.trNum number := by
  cases number
  · exact False.elim (nonzero rfl)
  · rfl

private theorem trNat_eq_bits (number : Nat) :
    PartrecToTM2.trNat number = number.bits.map bitSymbol := by
  refine Nat.binaryRec' (motive := fun n =>
    PartrecToTM2.trNat n = n.bits.map bitSymbol) (by rfl) (fun bit n canonical ih => ?_)
    number
  unfold PartrecToTM2.trNat
  change PartrecToTM2.trNum (Num.ofNat' (Nat.bit bit n)) =
    List.map bitSymbol (Nat.bits (Nat.bit bit n))
  have ih' :
      PartrecToTM2.trNum (Num.ofNat' n) = List.map bitSymbol (Nat.bits n) := by
    simpa [PartrecToTM2.trNat] using ih
  rw [Num.ofNat'_bit, Nat.bits_append_bit n bit canonical, List.map_cons]
  cases bit
  · simp only [Bool.cond_false]
    rw [trNum_bit0]
    · simpa [bitSymbol] using congrArg (PartrecToTM2.Γ'.bit0 :: ·) ih'
    · intro zero
      have cast_zero : (n : Num) = 0 := by
        simpa [Num.ofNat'_eq] using zero
      have n_zero : n = 0 := by exact_mod_cast cast_zero
      exact Bool.false_ne_true (canonical n_zero)
  · simp only [Bool.cond_true]
    rw [trNum_bit1]
    simpa [bitSymbol] using congrArg (PartrecToTM2.Γ'.bit1 :: ·) ih'

private def stackSymbol (symbol : PartrecToTM2.Γ') : StackAlphabet :=
  (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some symbol))

private def markStackHead (symbol : StackAlphabet) : StackAlphabet :=
  (true, symbol.2)

/-- The variable input of the fixed universal binary machine is primitive recursive. -/
theorem binaryInput_primrec : Primrec binaryInput := by
  let : Primcodable PartrecToTM2.Γ' := finitePrimcodable PartrecToTM2.Γ'
  let : Primcodable StackAlphabet := finitePrimcodable StackAlphabet
  have bitSymbol_primrec : Primrec bitSymbol := Primrec.dom_bool bitSymbol
  have trNat_primrec : Primrec PartrecToTM2.trNat :=
    (Primrec.list_map Machines.Primrec.nat_bits
      (bitSymbol_primrec.comp₂ Primrec₂.right)).of_eq fun number =>
        (trNat_eq_bits number).symm
  have trListLetter :
      Primrec₂ (fun (_ : List Nat) number =>
        PartrecToTM2.trNat number ++ [PartrecToTM2.Γ'.cons]) :=
    Primrec₂.mk <|
      Primrec.list_append.comp (trNat_primrec.comp Primrec.snd)
        (Primrec.const [PartrecToTM2.Γ'.cons])
  have trList_primrec : Primrec PartrecToTM2.trList :=
    (Primrec.list_flatMap Primrec.id trListLetter).of_eq fun numbers => by
      induction numbers with
      | nil => rfl
      | cons number numbers ih =>
          simp only [PartrecToTM2.trList]
          simpa using ih
  have stackSymbol_primrec : Primrec stackSymbol :=
    Primrec.dom_finite stackSymbol
  have reversed_primrec :
      Primrec fun input => (PartrecToTM2.trList input).reverse :=
    Primrec.list_reverse.comp trList_primrec
  have stackSymbols_primrec :
      Primrec fun input =>
        (PartrecToTM2.trList input).reverse.map stackSymbol :=
    Primrec.list_map reversed_primrec (stackSymbol_primrec.comp₂ Primrec₂.right)
  have markStackHead_primrec : Primrec markStackHead :=
    Primrec.dom_finite markStackHead
  have stackInput_primrec : Primrec stackInput :=
    (Primrec.list_cons.comp
      (markStackHead_primrec.comp (Primrec.list_headI.comp stackSymbols_primrec))
      (Primrec.list_tail.comp stackSymbols_primrec)).of_eq fun input => by
        rfl
  have binarySpell_primrec :
      Primrec fun symbol : StackAlphabet => (binaryEncode symbol).toList :=
    Primrec.dom_finite _
  exact
    Primrec.list_flatMap stackInput_primrec
      (binarySpell_primrec.comp₂ Primrec₂.right)

/-- The root label that specializes the fixed interpreter while leaving its input variable. -/
def rootLabel (interpreter : ToPartrec.Code) : PartrecToTM2.Λ' :=
  PartrecToTM2.trNormal interpreter PartrecToTM2.Cont'.halt

/-- Mathlib's four-stack interpreter with a canonical initial label. -/
def seededMachine (interpreter : ToPartrec.Code) :
    SeededTM2.Label PartrecToTM2.Λ' →
      TM2.Stmt (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
        (SeededTM2.Label PartrecToTM2.Λ') (Option PartrecToTM2.Γ') :=
  SeededTM2.machine PartrecToTM2.tr (rootLabel interpreter)

/-- The finite labels visited by the rooted four-stack interpreter. -/
noncomputable def seededSupport (interpreter : ToPartrec.Code) :
    Finset (SeededTM2.Label PartrecToTM2.Λ') :=
  insert .root
    ((PartrecToTM2.codeSupp interpreter PartrecToTM2.Cont'.halt).image
      SeededTM2.Label.source)

/-- Mathlib's rooted four-stack interpreter after translation to a one-tape machine. -/
def stackMachine (interpreter : ToPartrec.Code) :
    StackLabel → TM1.Stmt StackAlphabet StackLabel (Option PartrecToTM2.Γ') :=
  TM2to1.tr (seededMachine interpreter)

/-- Fixed binary-alphabet translation of `stackMachine`. -/
noncomputable def binaryMachine (interpreter : ToPartrec.Code) :
    BinaryLabel → TM1.Stmt Bool BinaryLabel (Option PartrecToTM2.Γ') :=
  TM1to1.tr binaryEncode binaryDecode (stackMachine interpreter)

/-- Finite support of the one-tape stack interpreter. -/
noncomputable def stackSupport (interpreter : ToPartrec.Code) : Finset StackLabel :=
  TM2to1.trSupp (seededMachine interpreter) (seededSupport interpreter)

/-- Finite support after binary alphabet translation. -/
noncomputable def binarySupport (interpreter : ToPartrec.Code) : Finset BinaryLabel :=
  TM1to1.trSupp (stackMachine interpreter) (stackSupport interpreter)

/-- Label type emitted by mathlib's `TM1 → TM0` compiler. -/
abbrev PostLabel (interpreter : ToPartrec.Code) :=
  TM1to0.Λ' (binaryMachine interpreter)

/-- Binary `TM0` interpreter before restricting its finitely supported label type. -/
noncomputable def postMachine (interpreter : ToPartrec.Code) :
    TM0.Machine Bool (PostLabel interpreter) :=
  TM1to0.tr (binaryMachine interpreter)

/-- Finite support of the binary `TM0` interpreter. -/
noncomputable def postSupport (interpreter : ToPartrec.Code) :
    Finset (PostLabel interpreter) :=
  TM1to0.trStmts (binaryMachine interpreter) (binarySupport interpreter)

theorem seeded_init_eq (interpreter : ToPartrec.Code) (input : List ℕ) :
    SeededTM2.config (rootLabel interpreter)
        (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList input) :
          TM2.Cfg (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
            (SeededTM2.Label PartrecToTM2.Λ') (Option PartrecToTM2.Γ')) =
      PartrecToTM2.init interpreter input := by
  simp only [TM2.init, PartrecToTM2.init, SeededTM2.config, rootLabel, default]
  congr 1
  funext index
  cases index <;> simp

theorem binary_trCfg_init (input : List ℕ) :
    TM1to1.trCfg binaryEncode binaryEncode_blank
        (TM1.init (stackInput input) :
          TM1.Cfg StackAlphabet StackLabel (Option PartrecToTM2.Γ')) =
      (TM1.init (binaryInput input) :
        TM1.Cfg Bool
          (@TM1to1.Λ' StackAlphabet StackLabel (Option PartrecToTM2.Γ'))
          (Option PartrecToTM2.Γ')) := by
  simp only [TM1to1.trCfg, TM1.init]
  congr 1

/-- The rooted four-stack interpreter remains inside its explicit finite support. -/
theorem seeded_supported (interpreter : ToPartrec.Code) :
    TM2.Supports (seededMachine interpreter) (seededSupport interpreter) := by
  let : Inhabited PartrecToTM2.Λ' := ⟨rootLabel interpreter⟩
  exact SeededTM2.supports PartrecToTM2.tr (rootLabel interpreter)
    (PartrecToTM2.codeSupp interpreter PartrecToTM2.Cont'.halt)
    (universalTM2_finiteSupport interpreter)
    (universalTM2_finiteSupport interpreter).1

theorem stack_supported (interpreter : ToPartrec.Code) :
    TM1.Supports (stackMachine interpreter) (stackSupport interpreter) := by
  apply TM2to1.tr_supports
  exact seeded_supported interpreter

theorem binary_supported (interpreter : ToPartrec.Code) :
    TM1.Supports (binaryMachine interpreter) (binarySupport interpreter) := by
  exact TM1to1.tr_supports binaryEncode binaryDecode (stackMachine interpreter)
    (stack_supported interpreter)

theorem post_supported (interpreter : ToPartrec.Code) :
    TM0.Supports (postMachine interpreter) ↑(postSupport interpreter) := by
  exact TM1to0.tr_supports (binaryMachine interpreter) (binary_supported interpreter)

open scoped Classical in
/-- The finite binary `TM0` restriction halts exactly when the fixed four-stack interpreter
halts on the same input. -/
theorem eval_dom_iff_tm2 (interpreter : ToPartrec.Code) (input : List ℕ) :
    (StateTransition.eval
        (TM0.step
          (FiniteTM0.machine (postMachine interpreter) (postSupport interpreter)))
        (TM0.init (binaryInput input) :
          TM0.Cfg Bool (FiniteTM0.State (postSupport interpreter)))).Dom ↔
      UniversalTM2Halts (PartrecToTM2.init interpreter input) := by
  rw [FiniteTM0.eval_dom_iff (postMachine interpreter) (postSupport interpreter)
    (post_supported interpreter) (binaryInput input)]
  change
    (StateTransition.eval (TM0.step (TM1to0.tr (binaryMachine interpreter)))
      (TM0.init (binaryInput input))).Dom ↔
        UniversalTM2Halts (PartrecToTM2.init interpreter input)
  rw [StateTransition.tr_eval_dom
    (a₁ := TM1.init (binaryInput input))
    (a₂ := TM0.init (binaryInput input))
    (TM1to0.tr_respects (binaryMachine interpreter)) rfl]
  change
    (StateTransition.eval
      (TM1.step (TM1to1.tr binaryEncode binaryDecode (stackMachine interpreter)))
      (TM1.init (binaryInput input))).Dom ↔
        UniversalTM2Halts (PartrecToTM2.init interpreter input)
  rw [StateTransition.tr_eval_dom
    (TM1to1.tr_respects binaryDecode (stackMachine interpreter) binaryDecode_encode)
    (binary_trCfg_init input)]
  have translated :=
    TM2to1.tr_eval_dom (seededMachine interpreter) PartrecToTM2.K'.main
      (PartrecToTM2.trList input)
  change
    (StateTransition.eval
      (TM1.step (TM2to1.tr (seededMachine interpreter)))
      (TM1.init
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList input)))).Dom ↔
      (StateTransition.eval
        (TM2.step (seededMachine interpreter))
        (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList input))).Dom
    at translated
  change
    (StateTransition.eval
      (TM1.step (TM2to1.tr (seededMachine interpreter)))
      (TM1.init
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList input)))).Dom ↔
        UniversalTM2Halts (PartrecToTM2.init interpreter input)
  rw [translated]
  change
    (StateTransition.eval
      (TM2.step (seededMachine interpreter))
      (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList input))).Dom ↔
        (StateTransition.eval (TM2.step PartrecToTM2.tr)
          (PartrecToTM2.init interpreter input)).Dom
  rw [StateTransition.tr_eval_dom
    (SeededTM2.respects PartrecToTM2.tr (rootLabel interpreter))
    (seeded_init_eq interpreter input)]
  rfl

end UniversalTM0
end Undecidability
end Machines

end UniversalTm0

@[expose] public section UniversalTwoTag

/-!
# A fixed universal two-tag system

The fixed universal binary `TM0` machine is normalized to a read-state machine and then compiled
by the Cocke–Minsky construction.  A final finite relabelling places the unique halt symbol last
in a canonical `Fin` alphabet.  Exact reachability of that symbol is therefore equivalent to
halting of the source code.
-/

open Turing

namespace Machines
namespace Undecidability
namespace UniversalTwoTag

namespace Construction

/-- A fixed mathlib interpreter for every encoded source program. -/
noncomputable def interpreter : ToPartrec.Code :=
  exists_universalTM2.choose

/-- Specification of the fixed universal interpreter. -/
theorem interpreter_spec (source : Nat.Partrec.Code) (input : Nat) :
    UniversalTM2Halts
        (PartrecToTM2.init interpreter [Encodable.encode source, input]) ↔
      (Nat.Partrec.Code.eval source input).Dom :=
  exists_universalTM2.choose_spec source input

/-- Finite labels of the fixed universal binary `TM0` machine. -/
abbrev BinaryState :=
  FiniteTM0.State (UniversalTM0.postSupport interpreter)

open scoped Classical in
/-- The fixed finite-state universal binary `TM0` machine. -/
noncomputable def binaryMachine : TM0.Machine Bool BinaryState :=
  FiniteTM0.machine (UniversalTM0.postMachine interpreter)
    (UniversalTM0.postSupport interpreter)

/-- Control states after write-then-move normalization. -/
abbrev ReadState := TM0ToRead.State BinaryState

/-- The fixed universal read-state machine. -/
noncomputable def readMachine : CockeMinsky.Machine ReadState :=
  TM0ToRead.machine binaryMachine

/-- Initial read-state configuration for a source code at input zero. -/
noncomputable def initialConfig (source : Nat.Partrec.Code) :
    CockeMinsky.Config ReadState :=
  TM0ToRead.config
    (TM0.init
      (UniversalTM0.binaryInput [Encodable.encode source, 0]) :
      TM0.Cfg Bool BinaryState)

private noncomputable def sourceInput (source : Nat.Partrec.Code) : List Bool :=
  UniversalTM0.binaryInput [Encodable.encode source, 0]

private noncomputable def sourceState (source : Nat.Partrec.Code) : ReadState :=
  .normal default (sourceInput source).headI

private noncomputable def sourceRight (source : Nat.Partrec.Code) : Nat :=
  TM0ToRead.bitsNatList (sourceInput source).tail

private noncomputable def sourceCounters (source : Nat.Partrec.Code) : Nat × Nat :=
  match CockeMinsky.direction readMachine (sourceState source) with
  | .right => (0, sourceRight source)
  | .left => (sourceRight source, 0)

private theorem initialConfig_eq (source : Nat.Partrec.Code) :
    initialConfig source =
      { state := sourceState source
        left := 0
        right := sourceRight source } := by
  simp [initialConfig, sourceInput, sourceState, sourceRight, TM0.init, TM0ToRead.config,
    Tape.mk₁, Tape.mk₂, Tape.mk', TM0ToRead.bitsNatList]

open scoped Classical in
/-- The fixed read-state machine halts exactly on source codes halting at input zero. -/
theorem readMachine_halts_iff (source : Nat.Partrec.Code) :
    CockeMinsky.Halts readMachine (initialConfig source) ↔ CodeHalts source := by
  change
    CockeMinsky.Halts
        (TM0ToRead.machine
          (FiniteTM0.machine (UniversalTM0.postMachine interpreter)
            (UniversalTM0.postSupport interpreter)))
        (TM0ToRead.config
          (TM0.init
            (UniversalTM0.binaryInput [Encodable.encode source, 0]) :
            TM0.Cfg Bool BinaryState)) ↔
      (source.eval 0).Dom
  rw [TM0ToRead.halts_iff_eval_dom]
  rw [UniversalTM0.eval_dom_iff_tm2]
  exact interpreter_spec source 0

/-- Cardinality of the Cocke–Minsky tag alphabet. -/
noncomputable def alphabet : Nat :=
  Fintype.card (CockeMinsky.Symbol ReadState)

theorem alphabet_one_lt : 1 < alphabet := by
  rw [alphabet, Fintype.one_lt_card_iff]
  exact ⟨.halt, .pad (.normal (.inl ()) false), by simp⟩

/-- Last alphabet label, reserved for the unique Cocke–Minsky halt symbol. -/
noncomputable def haltLabel : Fin alphabet :=
  ⟨alphabet - 1, by have := alphabet_one_lt; omega⟩

/-- First alphabet label, reserved for a production that is always nonempty. -/
noncomputable def zeroLabel : Fin alphabet :=
  ⟨0, by have := alphabet_one_lt; omega⟩

theorem haltLabel_nonzero : haltLabel.val ≠ 0 := by
  simp only [haltLabel, Fin.val_mk]
  have := alphabet_one_lt
  omega

theorem haltLabel_last : haltLabel.val + 1 = alphabet := by
  simp only [haltLabel, Fin.val_mk]
  have := alphabet_one_lt
  omega

/-- A concrete read-state used only to select an always-live tag production. -/
def liveState : ReadState :=
  .normal (.inl ()) false

/-- This symbol has an unconditional two-symbol production. -/
def liveSymbol : CockeMinsky.Symbol ReadState :=
  .doubledAnchor liveState

/-- A finite relabelling that sends the halt symbol to the last alphabet position. -/
noncomputable def symbolEquiv : CockeMinsky.Symbol ReadState ≃ Fin alphabet :=
  let raw := Fintype.equivFin (CockeMinsky.Symbol ReadState)
  let exposeLive := Equiv.swap (raw liveSymbol) zeroLabel
  raw.trans <| exposeLive.trans <| Equiv.swap (exposeLive (raw .halt)) haltLabel

@[simp]
theorem symbolEquiv_halt :
    symbolEquiv (.halt : CockeMinsky.Symbol ReadState) = haltLabel := by
  simp only [symbolEquiv, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

@[simp]
theorem symbolEquiv_symm_haltLabel :
    symbolEquiv.symm haltLabel = (.halt : CockeMinsky.Symbol ReadState) :=
  symbolEquiv.symm_apply_eq.mpr symbolEquiv_halt.symm

@[simp]
theorem symbolEquiv_live : symbolEquiv liveSymbol = zeroLabel := by
  let raw : CockeMinsky.Symbol ReadState ≃ Fin alphabet :=
    Fintype.equivFin (CockeMinsky.Symbol ReadState)
  let exposeLive := Equiv.swap (raw liveSymbol) zeroLabel
  change
    (Equiv.swap (exposeLive (raw (.halt : CockeMinsky.Symbol ReadState))) haltLabel)
        (exposeLive (raw liveSymbol)) = zeroLabel
  rw [show exposeLive (raw liveSymbol) = zeroLabel by
    exact Equiv.swap_apply_left _ _]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro equality
    have exposed_eq :
        exposeLive (raw liveSymbol) =
          exposeLive (raw (.halt : CockeMinsky.Symbol ReadState)) := by
      rw [show exposeLive (raw liveSymbol) = zeroLabel by
        exact Equiv.swap_apply_left _ _]
      exact equality
    have halt_eq_live := exposeLive.injective exposed_eq
    have := raw.injective halt_eq_live
    simp [liveSymbol] at this
  · intro equality
    apply haltLabel_nonzero
    simpa [zeroLabel] using congrArg Fin.val equality.symm

/-- Relabel a Cocke–Minsky queue by `symbolEquiv`. -/
noncomputable def encodeWord (word : List (CockeMinsky.Symbol ReadState)) :
    List (Fin alphabet) :=
  word.map symbolEquiv

/-- Canonical two-tag queue encoding one source program. -/
noncomputable def initialWord (source : Nat.Partrec.Code) :
    List (Fin alphabet) :=
  encodeWord (CockeMinsky.encode readMachine (initialConfig source))

/-- A compiled source program always begins with the two-symbol anchor cell. -/
theorem initialWord_nonempty (source : Nat.Partrec.Code) :
    initialWord source ≠ [] := by
  simp [initialWord, encodeWord, CockeMinsky.encode, CockeMinsky.cell]

private theorem initialWord_eq_frame (source : Nat.Partrec.Code) :
    initialWord source =
      encodeWord
        (CockeMinsky.frame (sourceState source) (sourceCounters source).1
          (sourceCounters source).2) := by
  rw [initialWord, CockeMinsky.encode_eq_frame, initialConfig_eq]
  simp [CockeMinsky.orientedCounters, sourceCounters]
  rfl

/-- The fixed two-tag input compiler is primitive recursive in the source code. -/
theorem initialWord_primrec : Primrec initialWord := by
  let _ : Primcodable ReadState := finitePrimcodable ReadState
  let _ : Primcodable (CockeMinsky.Symbol ReadState) :=
    finitePrimcodable (CockeMinsky.Symbol ReadState)
  have encodedSource :
      Primrec fun source : Nat.Partrec.Code => [Encodable.encode source, 0] :=
    Primrec.list_cons.comp Primrec.encode (Primrec.const [0])
  have inputRec : Primrec sourceInput :=
    UniversalTM0.binaryInput_primrec.comp encodedSource
  have stateOfBit :
      Primrec fun bit : Bool => (TM0ToRead.State.normal default bit : ReadState) :=
    Primrec.dom_finite _
  have stateRec : Primrec sourceState :=
    stateOfBit.comp (Primrec.list_headI.comp inputRec)
  have rightRec : Primrec sourceRight :=
    TM0ToRead.bitsNatList_primrec.comp (Primrec.list_tail.comp inputRec)
  have movesRight :
      Primrec fun state : ReadState =>
        match CockeMinsky.direction readMachine state with
        | .right => true
        | .left => false :=
    Primrec.dom_finite _
  have movesRightSource :
      Primrec fun source =>
        match CockeMinsky.direction readMachine (sourceState source) with
        | .right => true
        | .left => false :=
    movesRight.comp stateRec
  have countersRec : Primrec sourceCounters :=
    (Primrec.cond movesRightSource
      (Primrec.pair (Primrec.const 0) rightRec)
      (Primrec.pair rightRec (Primrec.const 0))).of_eq fun source => by
        simp only [sourceCounters]
        split <;> rfl
  have anchorCell :
      Primrec fun state : ReadState =>
        CockeMinsky.cell (CockeMinsky.Symbol.anchor state) (CockeMinsky.Symbol.pad state) :=
    Primrec.dom_finite _
  have digitCell :
      Primrec fun state : ReadState =>
        CockeMinsky.cell (CockeMinsky.Symbol.digit state) (CockeMinsky.Symbol.pad state) :=
    Primrec.dom_finite _
  have boundaryCell :
      Primrec fun state : ReadState =>
        CockeMinsky.cell (CockeMinsky.Symbol.boundary state) (CockeMinsky.Symbol.pad state) :=
    Primrec.dom_finite _
  have boundaryDigitCell :
      Primrec fun state : ReadState =>
        CockeMinsky.cell
          (CockeMinsky.Symbol.boundaryDigit state) (CockeMinsky.Symbol.pad state) :=
    Primrec.dom_finite _
  have digitCells :
      Primrec fun source =>
        (List.replicate (sourceCounters source).1
          (CockeMinsky.cell
            (CockeMinsky.Symbol.digit (sourceState source))
            (CockeMinsky.Symbol.pad (sourceState source)))).flatten :=
    Primrec.list_flatten.comp <|
      Primrec.list_replicate.comp
        (Primrec.fst.comp countersRec) (digitCell.comp stateRec)
  have boundaryDigitCells :
      Primrec fun source =>
        (List.replicate (sourceCounters source).2
          (CockeMinsky.cell
            (CockeMinsky.Symbol.boundaryDigit (sourceState source))
            (CockeMinsky.Symbol.pad (sourceState source)))).flatten :=
    Primrec.list_flatten.comp <|
      Primrec.list_replicate.comp
        (Primrec.snd.comp countersRec) (boundaryDigitCell.comp stateRec)
  have frameRec :
      Primrec fun source =>
        CockeMinsky.frame (sourceState source) (sourceCounters source).1
          (sourceCounters source).2 :=
    (Primrec.list_append.comp (anchorCell.comp stateRec)
      (Primrec.list_append.comp digitCells
        (Primrec.list_append.comp (boundaryCell.comp stateRec)
          boundaryDigitCells))).of_eq fun source => by
            simp only [CockeMinsky.frame, CockeMinsky.cells, List.append_assoc]
  have symbolRec :
      Primrec fun symbol : CockeMinsky.Symbol ReadState => symbolEquiv symbol :=
    Primrec.dom_finite _
  exact
    (Primrec.list_map frameRec (symbolRec.comp₂ Primrec₂.right)).of_eq fun source =>
      (initialWord_eq_frame source).symm

/-- The fixed universal two-tag system on its canonical finite alphabet. -/
noncomputable def system : TwoTag alphabet where
  production := relabelTagOutput symbolEquiv (CockeMinsky.production readMachine)

@[simp]
theorem system_production_encode (symbol : CockeMinsky.Symbol ReadState) :
    system.production (symbolEquiv symbol) =
      encodeWord (CockeMinsky.production readMachine symbol) := by
  simp [system, encodeWord]

theorem system_production_zero_nonempty :
    system.production zeroLabel ≠ [] := by
  rw [← symbolEquiv_live, system_production_encode]
  simp [CockeMinsky.production, liveSymbol, encodeWord]

/-- Source-code halting reaches the singleton halt label without reading that label earlier. -/
theorem halts_implies_halt_avoiding (source : Nat.Partrec.Code) (halts : CodeHalts source) :
    system.HeadAvoidingReaches haltLabel
      (encodeWord (CockeMinsky.encode readMachine (initialConfig source))) [haltLabel] := by
  rw [show [haltLabel] =
      encodeWord ([.halt] : List (CockeMinsky.Symbol ReadState)) by
    simp [encodeWord]]
  rw [← readMachine_halts_iff] at halts
  have sourceReach :=
    CockeMinsky.halts_implies_halt_avoiding readMachine (initialConfig source) halts
  simpa [TwoTag.HeadAvoidingReaches, system, encodeWord,
    CockeMinsky.HaltHeadAvoidingReaches] using
    sourceReach.relabel symbolEquiv

/-- Any terminating execution from the universal two-tag encoding reflects source-code
halting. -/
theorem tagHaltsFrom_implies_halts (source : Nat.Partrec.Code)
    (halts :
      TagHaltsFrom 2 system.production
        (encodeWord (CockeMinsky.encode readMachine (initialConfig source)))) :
    CodeHalts source := by
  have decoded :
      TagHaltsFrom 2 (CockeMinsky.production readMachine)
        (CockeMinsky.encode readMachine (initialConfig source)) :=
    (tagHaltsFrom_relabel_iff symbolEquiv (CockeMinsky.production readMachine)
      (CockeMinsky.encode readMachine (initialConfig source))).mp <| by
        simpa [system, encodeWord] using halts
  obtain ⟨steps, indexed⟩ := tagHaltsFrom_iff_exists_tagHaltsIn.mp decoded
  apply (readMachine_halts_iff source).mp
  exact
    CockeMinsky.tagHaltsIn_encode_implies_halts readMachine steps (initialConfig source) indexed

/-- Reaching any queue headed by the universal halt label reflects source-code halting. -/
theorem reachesHead_halt_implies_halts (source : Nat.Partrec.Code)
    (reach :
      system.CanReachHead
        (encodeWord (CockeMinsky.encode readMachine (initialConfig source))) haltLabel) :
    CodeHalts source := by
  obtain ⟨tail, execution⟩ := reach
  have raw :
      TagReaches 2 (relabelTagOutput symbolEquiv (CockeMinsky.production readMachine))
        (encodeWord (CockeMinsky.encode readMachine (initialConfig source)))
        (haltLabel :: tail) := by
    simpa [TwoTag.QueueReaches, TwoTag.Step, system] using execution
  have decoded := raw.relabel symbolEquiv.symm
  apply (readMachine_halts_iff source).mp
  apply CockeMinsky.tag_reaches_head_halt_implies_halts readMachine (initialConfig source)
    (tail.map symbolEquiv.symm)
  simpa [relabelTagOutput, encodeWord] using decoded

end Construction

/-- Fixed finite two-tag source recognizing mathlib code halting. -/
noncomputable def source : TwoTagSource Nat.Partrec.Code CodeHalts where
  alphabet := Construction.alphabet
  alphabet_one_lt := Construction.alphabet_one_lt
  system := Construction.system
  haltLabel := Construction.haltLabel
  liveLabel := Construction.zeroLabel
  liveLabel_zero := rfl
  haltLabel_last := Construction.haltLabel_last
  liveProduction_nonempty := Construction.system_production_zero_nonempty
  input := Construction.initialWord
  input_primrec := Construction.initialWord_primrec
  input_nonempty := Construction.initialWord_nonempty
  accepts_implies_avoidingHalt := Construction.halts_implies_halt_avoiding
  accepts_of_tagTermination := Construction.tagHaltsFrom_implies_halts
  accepts_of_haltHead := Construction.reachesHead_halt_implies_halts

/-- Exact reachability of the last alphabet label recognizes code halting. -/
theorem reaches_halt_iff (index : Nat.Partrec.Code) :
    source.system.QueueReaches (source.input index) [source.haltLabel] ↔
      CodeHalts index :=
  source.reachesHalt_iff index

end UniversalTwoTag
end Undecidability
end Machines

end UniversalTwoTag

end Papers.HeineShephard
