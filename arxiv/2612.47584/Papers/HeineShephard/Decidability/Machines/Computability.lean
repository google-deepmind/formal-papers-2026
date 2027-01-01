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

public import Mathlib.Computability.Partrec
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Lemmas
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise

namespace Papers.HeineShephard

@[expose] public section Computability

/-!
# Primitive-recursive closure lemmas

Mathlib's computability library deliberately exposes a small basis. This file records the list
and binary-numeration operations used by the explicit undecidability compilers.
-/

namespace Machines

/-- Canonical primitive-recursive coding for a finite type. Keep it local when an imported type
does not already own a `Primcodable` instance. -/
@[instance_reducible]
noncomputable def finitePrimcodable (α : Type*) [Fintype α] : Primcodable α :=
  Primcodable.ofEquiv (Fin (Fintype.card α)) (Fintype.equivFin α)

namespace Primrec

variable {α : Type*} [Primcodable α]

/-- Appending one low binary digit is primitive recursive. -/
theorem nat_bit : _root_.Primrec₂ Nat.bit := by
  have digit : _root_.Primrec fun bit : Bool => if bit then 1 else 0 :=
    _root_.Primrec.dom_bool _
  exact
    (_root_.Primrec.nat_add.comp
      (_root_.Primrec.nat_mul.comp (_root_.Primrec.const 2) _root_.Primrec.snd)
      (digit.comp _root_.Primrec.fst)).to₂.of_eq fun bit number => by
        cases bit <;> simp [Nat.bit]

/-- Natural exponentiation is primitive recursive in its base and exponent. -/
theorem nat_pow : _root_.Primrec₂ Nat.pow :=
  _root_.Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Removing the last list element is primitive recursive. -/
theorem list_dropLast : _root_.Primrec (@List.dropLast α) := by
  exact
    (_root_.Primrec.list_reverse.comp
      (_root_.Primrec.list_tail.comp _root_.Primrec.list_reverse)).of_eq fun list => by
        rw [List.tail_reverse, List.reverse_reverse]

/-- A finite function-valued map is primitive recursive when each component is. -/
theorem fin_function {β : Type*} [Primcodable β] {n : Nat}
    {f : α → Fin n → β} (components : ∀ index, _root_.Primrec fun input => f input index) :
    _root_.Primrec f :=
  _root_.Primrec.fin_curry.mpr
    (_root_.Primrec₂.swap <| _root_.Primrec.fin_curry₁.mpr components)

private def bitsStep (_ : Unit) (history : List (List Bool)) : Option (List Bool) :=
  if history = [] then
    some []
  else
    some (history.length.bodd :: history.getI history.length.div2)

private theorem bitsStep_primrec : _root_.Primrec₂ bitsStep := by
  apply _root_.Primrec₂.mk
  unfold bitsStep
  apply _root_.Primrec.ite
  · exact
      _root_.Primrec.eq.comp _root_.Primrec.snd (_root_.Primrec.const [])
  · exact _root_.Primrec.const (some [])
  · apply _root_.Primrec.option_some.comp
    apply _root_.Primrec.list_cons.comp
    · exact
        _root_.Primrec.nat_bodd.comp
          (_root_.Primrec.list_length.comp _root_.Primrec.snd)
    · exact
        _root_.Primrec.list_getI.comp _root_.Primrec.snd
          (_root_.Primrec.nat_div2.comp
            (_root_.Primrec.list_length.comp _root_.Primrec.snd))

/-- Little-endian binary digits are primitive recursive. -/
theorem nat_bits : _root_.Primrec Nat.bits := by
  have strong :
      _root_.Primrec₂ (fun (_ : Unit) number => Nat.bits number) :=
    _root_.Primrec.nat_strong_rec (fun (_ : Unit) number => Nat.bits number)
      bitsStep_primrec fun _ number => by
        cases number with
        | zero => simp [bitsStep, Nat.bits]
        | succ number =>
            have positive : number + 1 ≠ 0 := Nat.succ_ne_zero number
            have half_lt : (number + 1).div2 < number + 1 :=
              Nat.binaryRec_decreasing positive
            have history_ne :
                List.map Nat.bits (List.range (number + 1)) ≠ [] := by simp
            have half_lt_history :
                (number + 1).div2 <
                  (List.map Nat.bits (List.range (number + 1))).length := by
              simpa using half_lt
            rw [bitsStep, ite_eq_right history_ne]
            simp only [List.length_map, List.length_range, Option.some.injEq]
            rw [List.getI_eq_getElem
              (List.map Nat.bits (List.range (number + 1))) half_lt_history]
            simp only [List.getElem_map, List.getElem_range]
            conv_rhs => rw [Nat.bits]
            rw [Nat.binaryRec_of_ne_zero [] (fun bit _ digits => bit :: digits) positive]
            simp only [Nat.bodd_succ, Nat.div2_succ, Nat.succ_eq_add_one, cond_eq_ite,
              eq_rec_constant, List.cons.injEq, true_and]
            rw [Nat.bits]
  exact (strong.comp (_root_.Primrec.const ()) _root_.Primrec.id)

end Primrec

end Machines

end Computability

end Papers.HeineShephard
