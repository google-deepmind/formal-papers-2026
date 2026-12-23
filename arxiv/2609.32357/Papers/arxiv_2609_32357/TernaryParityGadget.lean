/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Encoding a parity equation using distinct ternary tests

Use one running parity per argument and four zero coordinates. Four tests on distinct
triples of the zero coordinates force the entire zero block. This also handles equations
on one or two arguments without repeating a queried coordinate.
-/

namespace Papers.arxiv_2609_32357

public section

open scoped BigOperators

namespace TernaryParityGadget

/-- Variables of one gadget. Original variables, accumulators, and zero coordinates are disjoint. -/
abbrev Variable (V : Type) (r : ℕ) := V ⊕ (Fin r ⊕ Fin 4)

/-- One test per accumulator, a final parity test, and four tests for the zero block. -/
abbrev Test (r : ℕ) := Fin r ⊕ (Unit ⊕ Fin 4)

variable {V : Type} {r : ℕ}

/-- An original coordinate. -/
@[expose] def original (v : V) : Variable V r := Sum.inl v

/-- The running parity ending at coordinate `i`. -/
@[expose] def accumulator (i : Fin r) : Variable V r := Sum.inr (Sum.inl i)

/-- One of the forced-zero coordinates. -/
@[expose] def zeroCoordinate (i : Fin 4) : Variable V r := Sum.inr (Sum.inr i)

private def triple {α : Type} (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fin 3 ↪ α where
  toFun := ![x, y, z]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

private def previous (i : Fin (r + 1)) : Variable V (r + 1) :=
  if h : 0 < i.val then accumulator ⟨i.val - 1, by omega⟩ else zeroCoordinate 0

private theorem previous_ne_original (i : Fin (r + 1)) (v : V) : previous i ≠ original v := by
  unfold previous
  split <;> simp [accumulator, original, zeroCoordinate]

private theorem previous_ne_accumulator (i : Fin (r + 1)) :
    previous (V := V) i ≠ accumulator i := by
  unfold previous
  split
  next h =>
    simp only [accumulator, ne_eq, Sum.inr.injEq, Sum.inl.injEq]
    intro he
    have he' := congrArg (fun j : Fin (r + 1) => j.val) he
    simp only at he'
    omega
  next => simp [accumulator, zeroCoordinate]

private def zerosEmbedding (V : Type) (r : ℕ) : Fin 4 ↪ Variable V r :=
  ⟨zeroCoordinate, fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

/-- Each query has three distinct coordinates. The `Fin 4` tests omit one zero coordinate each. -/
def test (scope : Fin (r + 1) ↪ V) : Test (r + 1) → Fin 3 ↪ Variable V (r + 1)
  | .inl i => triple (previous i) (original (scope i)) (accumulator i)
      (previous_ne_original i _) (previous_ne_accumulator i) (by simp [original, accumulator])
  | .inr (.inl _) => triple (accumulator (Fin.last r)) (zeroCoordinate 0) (zeroCoordinate 1)
      (by simp [accumulator, zeroCoordinate]) (by simp [accumulator, zeroCoordinate])
      (by simp [zeroCoordinate])
  | .inr (.inr j) => j.succAboveEmb.trans (zerosEmbedding V (r + 1))

/-- A test can query an original variable only if it occurs in the original parity check. -/
theorem mem_scope_of_original_query (scope : Fin (r + 1) ↪ V) (t : Test (r + 1))
    (j : Fin 3) (v : V) (h : test scope t j = original v) : ∃ i, scope i = v := by
  rcases t with i | (_ | i)
  · fin_cases j
    · exact (previous_ne_original i v h).elim
    · exact ⟨i, Sum.inl.inj h⟩
    · cases h
  · fin_cases j <;> cases h
  · cases h

/-- All of the homogeneous ternary parity equations are satisfied. -/
@[expose] def Passes (scope : Fin (r + 1) ↪ V) (y : Variable V (r + 1) → Bool) : Prop :=
  ∀ t, (y (test scope t 0) ^^ y (test scope t 1) ^^ y (test scope t 2)) = false

private def foldParity (x : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => foldParity x k ^^ x k

private def scopedWord (scope : Fin (r + 1) ↪ V) (x : V → Bool) (i : ℕ) : Bool :=
  if h : i < r + 1 then x (scope ⟨i, h⟩) else false

/-- The XOR of all coordinates of the original equation. -/
def parity (scope : Fin (r + 1) ↪ V) (x : V → Bool) : Bool :=
  foldParity (scopedWord scope x) (r + 1)

/-- The canonical auxiliary values are running parities and zeros. -/
def extend (scope : Fin (r + 1) ↪ V) (x : V → Bool) : Variable V (r + 1) → Bool :=
  Sum.elim x (Sum.elim (fun i => foldParity (scopedWord scope x) (i.val + 1)) (fun _ => false))

@[simp]
theorem extend_original (scope : Fin (r + 1) ↪ V) (x : V → Bool) (v : V) :
    extend scope x (original v) = x v := by simp [extend, original]

/-- Auxiliary coordinates depend only on the original coordinates of this row. -/
theorem extend_auxiliary_eq (scope : Fin (r + 1) ↪ V) (x y : V → Bool)
    (h : ∀ i, x (scope i) = y (scope i)) (v : Fin (r + 1) ⊕ Fin 4) :
    extend scope x (Sum.inr v) = extend scope y (Sum.inr v) := by
  have hh : scopedWord scope x = scopedWord scope y := by
    funext j
    unfold scopedWord
    split
    · apply h
    · rfl
  cases v <;> simp [extend, hh]

private def fieldBit (v : Bool) : ZMod 2 := if v then 1 else 0

private theorem fieldBit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

private theorem foldParity_fieldBit (x : ℕ → Bool) (j : ℕ) :
    fieldBit (foldParity x j) = ∑ i ∈ Finset.range j, fieldBit (x i) := by
  induction j with
  | zero => simp [fieldBit, foldParity]
  | succ j ih => rw [foldParity, fieldBit_xor, ih, Finset.sum_range_succ]

/-- The Boolean fold tests the homogeneous linear equation over `ZMod 2`. -/
theorem parity_eq_false_iff (scope : Fin (r + 1) ↪ V) (x : V → Bool) :
    parity scope x = false ↔ ∑ i, (if x (scope i) then (1 : ZMod 2) else 0) = 0 := by
  have h0 (b : Bool) : b = false ↔ fieldBit b = 0 := by cases b <;> decide
  rw [h0, parity, foldParity_fieldBit, ← Fin.sum_univ_eq_sum_range]
  have heq : (∑ i : Fin (r + 1), fieldBit (scopedWord scope x i.val)) =
      ∑ i : Fin (r + 1), (if x (scope i) then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [fieldBit, scopedWord, i.isLt]
  rw [heq]

private theorem xor_eq_false (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem forcedZeroPattern : ∀ a b c d : Bool,
    (b ^^ c ^^ d) = false → (a ^^ c ^^ d) = false → (a ^^ b ^^ d) = false →
      (a ^^ b ^^ c) = false → a = false ∧ b = false ∧ c = false ∧ d = false := by decide

private theorem all_zeros_of_passes {scope : Fin (r + 1) ↪ V}
    {y : Variable V (r + 1) → Bool} (h : Passes scope y) :
    ∀ j : Fin 4, y (zeroCoordinate j) = false := by
  let z := fun j : Fin 4 => y (zeroCoordinate j)
  have h0 : (z 1 ^^ z 2 ^^ z 3) = false := h (.inr (.inr 0))
  have h1 : (z 0 ^^ z 2 ^^ z 3) = false := h (.inr (.inr 1))
  have h2 : (z 0 ^^ z 1 ^^ z 3) = false := h (.inr (.inr 2))
  have h3 : (z 0 ^^ z 1 ^^ z 2) = false := h (.inr (.inr 3))
  obtain ⟨hz0, hz1, hz2, hz3⟩ := forcedZeroPattern _ _ _ _ h0 h1 h2 h3
  intro j
  fin_cases j
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3

private theorem all_accumulators_of_passes {scope : Fin (r + 1) ↪ V}
    {y : Variable V (r + 1) → Bool} (h : Passes scope y) :
    ∀ i : Fin (r + 1),
      y (accumulator i) = foldParity (scopedWord scope (y ∘ original)) (i.val + 1) := by
  have hz := all_zeros_of_passes h 0
  have heq (j : ℕ) (hj : j < r + 1) :
      y (accumulator ⟨j, hj⟩) = foldParity (scopedWord scope (y ∘ original)) (j + 1) := by
    induction j with
    | zero =>
      have htest := h (.inl ⟨0, hj⟩)
      change ((y (zeroCoordinate 0) ^^ y (original (scope ⟨0, hj⟩))) ^^
        y (accumulator ⟨0, hj⟩)) = false at htest
      rw [hz, Bool.false_xor, xor_eq_false] at htest
      simpa only [foldParity, Bool.false_xor, scopedWord, dite_eq_left hj, Function.comp_apply]
        using htest.symm
    | succ j ih =>
      have hj' : j < r + 1 := by omega
      have htest := h (.inl ⟨j + 1, hj⟩)
      change ((y (previous ⟨j + 1, hj⟩) ^^ y (original (scope ⟨j + 1, hj⟩))) ^^
        y (accumulator ⟨j + 1, hj⟩)) = false at htest
      have hprev : previous (V := V) (⟨j + 1, hj⟩ : Fin (r + 1)) =
          accumulator ⟨j, hj'⟩ := by
        simp [previous]
      rw [hprev, ih hj', xor_eq_false] at htest
      simpa only [foldParity, scopedWord, dite_eq_left hj, Function.comp_apply] using htest.symm
  exact fun i => heq i.val i.isLt

/-- Passing all ternary tests forces the original parity equation and the unique extension. -/
theorem parity_and_extend_of_passes {scope : Fin (r + 1) ↪ V}
    {y : Variable V (r + 1) → Bool} (h : Passes scope y) :
    parity scope (y ∘ original) = false ∧ y = extend scope (y ∘ original) := by
  have hz := all_zeros_of_passes h
  have hp := all_accumulators_of_passes h
  constructor
  · have hlast := h (.inr (.inl ()))
    change (y (accumulator (Fin.last r)) ^^ y (zeroCoordinate 0) ^^ y (zeroCoordinate 1)) =
      false at hlast
    rw [hz 0, hz 1, Bool.xor_false, Bool.xor_false, hp] at hlast
    exact hlast
  · funext v
    rcases v with v | (i | i)
    · rfl
    · exact hp i
    · exact hz i

/-- Any word satisfying the original parity equation has a satisfying extension. -/
theorem passes_extend_of_parity {scope : Fin (r + 1) ↪ V} {x : V → Bool}
    (h : parity scope x = false) : Passes scope (extend scope x) := by
  rintro (i | (_ | j))
  · change ((extend scope x (previous i) ^^ x (scope i)) ^^
      foldParity (scopedWord scope x) (i.val + 1)) = false
    have hprev : extend scope x (previous i) = foldParity (scopedWord scope x) i.val := by
      by_cases hi : 0 < i.val
      · simp only [previous, dite_eq_left hi, extend, accumulator, Sum.elim_inr, Sum.elim_inl]
        rw [Nat.sub_add_cancel hi]
      · have hi0 : i.val = 0 := by omega
        simp [previous, hi0, extend, zeroCoordinate, foldParity]
    rw [hprev]
    simp [foldParity, scopedWord, i.isLt]
  · change (parity scope x ^^ false ^^ false) = false
    simp [h]
  · rfl

end TernaryParityGadget

end

end Papers.arxiv_2609_32357
