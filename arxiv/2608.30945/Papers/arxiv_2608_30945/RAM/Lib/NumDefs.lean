/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListArray
public import Papers.arxiv_2608_30945.Statement.MinCostFlow
public import Papers.arxiv_2608_30945.Statement.RunningTime

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Multiword number representations and memory frames on the word RAM

This file defines the memory predicates `HoldsInt` and `HoldsNum` for integers and natural numbers
written in base `2 ^ ℓ` (`MinCostFlow.encodeInt` and `encodeNum`), together with frame predicates
(`MemUnchangedOutside`, `ZeroAbove`) and pure arithmetic lemmas on base-`2 ^ ℓ` digits, bit
lengths, and carry sums used by the word-RAM routines in `RAM/Lib/`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

/-! ## Memory frames and frontier discipline -/

/-- Memory `mem` agrees with `mem₀` at every address outside `[lo, hi)`. -/
@[expose] def MemUnchangedOutside (mem₀ mem : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ a, ¬(lo ≤ a ∧ a < hi) → mem a = mem₀ a

/-- Every memory cell at or above `fr` holds `0`. -/
@[expose] def ZeroAbove (mem : ℕ → ℕ) (fr : ℕ) : Prop :=
  ∀ a, fr ≤ a → mem a = 0

theorem MemUnchangedOutside.refl (mem : ℕ → ℕ) (lo hi : ℕ) :
    MemUnchangedOutside mem mem lo hi :=
  fun _ _ => rfl

theorem MemUnchangedOutside.eq_of_lt {mem₀ mem : ℕ → ℕ} {lo hi a : ℕ}
    (h : MemUnchangedOutside mem₀ mem lo hi) (ha : a < lo) : mem a = mem₀ a :=
  h a (by omega)

theorem MemUnchangedOutside.eq_of_ge {mem₀ mem : ℕ → ℕ} {lo hi a : ℕ}
    (h : MemUnchangedOutside mem₀ mem lo hi) (ha : hi ≤ a) : mem a = mem₀ a :=
  h a (by omega)

theorem MemUnchangedOutside.mono {mem₀ mem : ℕ → ℕ} {lo hi lo' hi' : ℕ}
    (h : MemUnchangedOutside mem₀ mem lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemUnchangedOutside mem₀ mem lo' hi' :=
  fun a ha => h a (by omega)

theorem MemUnchangedOutside.trans {mem₀ mem₁ mem₂ : ℕ → ℕ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : MemUnchangedOutside mem₀ mem₁ lo₁ hi₁)
    (h₂ : MemUnchangedOutside mem₁ mem₂ lo₂ hi₂) :
    MemUnchangedOutside mem₀ mem₂ (min lo₁ lo₂) (max hi₁ hi₂) :=
  fun a ha => (h₂ a (by omega)).trans (h₁ a (by omega))

theorem MemUnchangedOutside.trans_adj {mem₀ mem₁ mem₂ : ℕ → ℕ} {lo mid hi : ℕ}
    (h₁ : MemUnchangedOutside mem₀ mem₁ lo mid)
    (h₂ : MemUnchangedOutside mem₁ mem₂ mid hi)
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    MemUnchangedOutside mem₀ mem₂ lo hi := by
  have h := h₁.trans h₂
  rwa [min_eq_left hlm, max_eq_right hmh] at h

theorem MemUnchangedOutside.update {mem₀ mem : ℕ → ℕ} {lo hi p v : ℕ}
    (h : MemUnchangedOutside mem₀ mem lo hi) (hlo : lo ≤ p) (hhi : p < hi) :
    MemUnchangedOutside mem₀ (Function.update mem p v) lo hi := by
  intro a ha
  rw [Function.update_of_ne (by omega)]
  exact h a ha

theorem ZeroAbove.mono {mem : ℕ → ℕ} {fr fr' : ℕ} (h : ZeroAbove mem fr) (hle : fr ≤ fr') :
    ZeroAbove mem fr' :=
  fun a ha => h a (hle.trans ha)

theorem ZeroAbove.of_memUnchangedOutside {mem₀ mem : ℕ → ℕ} {lo hi fr : ℕ}
    (hz : ZeroAbove mem₀ fr) (hf : MemUnchangedOutside mem₀ mem lo hi) (hhi : hi ≤ fr) :
    ZeroAbove mem fr :=
  fun a ha => (hf.eq_of_ge (hhi.trans ha)).trans (hz a ha)

theorem ZeroAbove.of_frontier_step {mem₀ mem : ℕ → ℕ} {fr fr' : ℕ}
    (hz : ZeroAbove mem₀ fr) (hf : MemUnchangedOutside mem₀ mem fr fr') (hle : fr ≤ fr') :
    ZeroAbove mem fr' :=
  (hz.mono hle).of_memUnchangedOutside hf le_rfl

theorem holdsList_of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {base lo hi : ℕ}
    {xs : List ℕ} (h : Block.HoldsList base xs mem₀)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hle : base + xs.length ≤ lo) :
    Block.HoldsList base xs mem :=
  h.frame fun a h1 h2 => hf.eq_of_lt (by omega)

theorem holdsList_of_memUnchangedOutside_right {mem₀ mem : ℕ → ℕ} {base lo hi : ℕ}
    {xs : List ℕ} (h : Block.HoldsList base xs mem₀)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hle : hi ≤ base) :
    Block.HoldsList base xs mem :=
  h.frame fun a h1 _ => hf.eq_of_ge (by omega)

/-! ## Multiword number predicates -/

/-- The number of base-`2 ^ ℓ` digits of `x` (`0` for `x = 0`). -/
@[expose] def numDigits (ℓ x : ℕ) : ℕ :=
  (Nat.digits (2 ^ ℓ) x).length

/-- The number of base-`2 ^ ℓ` digits of `|z|` (`0` for `z = 0`). -/
@[expose] def intDigits (ℓ : ℕ) (z : ℤ) : ℕ :=
  (Nat.digits (2 ^ ℓ) z.natAbs).length

/-- Memory `mem` holds `MinCostFlow.encodeInt ℓ z` starting at address `a`. -/
@[expose] def HoldsInt (mem : ℕ → ℕ) (a ℓ : ℕ) (z : ℤ) : Prop :=
  Block.HoldsList a (MinCostFlow.encodeInt ℓ z) mem

/-- Memory `mem` holds `encodeNum ℓ x` starting at address `a`. -/
@[expose] def HoldsNum (mem : ℕ → ℕ) (a ℓ x : ℕ) : Prop :=
  Block.HoldsList a (encodeNum ℓ x) mem

theorem holdsNum_iff_holdsInt (mem : ℕ → ℕ) (a ℓ x : ℕ) :
    HoldsNum mem a ℓ x ↔ HoldsInt mem a ℓ (x : ℤ) :=
  Iff.rfl

theorem intDigits_natCast (ℓ x : ℕ) : intDigits ℓ (x : ℤ) = numDigits ℓ x := by
  simp only [intDigits, numDigits, Int.natAbs_natCast]

theorem encodeInt_length (ℓ : ℕ) (z : ℤ) :
    (MinCostFlow.encodeInt ℓ z).length = 2 + intDigits ℓ z := by
  simp only [MinCostFlow.encodeInt, intDigits, List.length_cons]
  omega

theorem encodeNum_length (ℓ x : ℕ) :
    (encodeNum ℓ x).length = 2 + numDigits ℓ x := by
  simpa only [encodeNum, intDigits_natCast] using encodeInt_length ℓ (x : ℤ)

theorem HoldsInt.sign {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ} (h : HoldsInt mem a ℓ z) :
    mem a = if z < 0 then 1 else 0 := by
  have h0 := h.get 0 (by rw [encodeInt_length]; omega)
  simpa only [Nat.add_zero, MinCostFlow.encodeInt, List.getElem_cons_zero] using h0

theorem HoldsInt.len {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ} (h : HoldsInt mem a ℓ z) :
    mem (a + 1) = intDigits ℓ z := by
  have h1 := h.get 1 (by rw [encodeInt_length]; omega)
  simpa only [MinCostFlow.encodeInt, intDigits, List.getElem_cons_succ,
    List.getElem_cons_zero] using h1

theorem HoldsInt.digit {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ} (h : HoldsInt mem a ℓ z)
    (i : ℕ) (hi : i < intDigits ℓ z) :
    mem (a + 2 + i) = (Nat.digits (2 ^ ℓ) z.natAbs)[i]'hi := by
  have h1 := h.get (i + 2) (by rw [encodeInt_length]; omega)
  rw [show a + (i + 2) = a + 2 + i by omega] at h1
  exact h1

theorem HoldsNum.sign {mem : ℕ → ℕ} {a ℓ x : ℕ} (h : HoldsNum mem a ℓ x) :
    mem a = 0 := by
  have hs := ((holdsNum_iff_holdsInt mem a ℓ x).mp h).sign
  have hnot : ¬ ((x : ℤ) < 0) := by omega
  simpa only [hnot, ↓reduceIte] using hs

theorem HoldsNum.len {mem : ℕ → ℕ} {a ℓ x : ℕ} (h : HoldsNum mem a ℓ x) :
    mem (a + 1) = numDigits ℓ x := by
  simpa only [intDigits_natCast] using ((holdsNum_iff_holdsInt mem a ℓ x).mp h).len

theorem HoldsNum.digit {mem : ℕ → ℕ} {a ℓ x : ℕ} (h : HoldsNum mem a ℓ x)
    (i : ℕ) (hi : i < numDigits ℓ x) :
    mem (a + 2 + i) = (Nat.digits (2 ^ ℓ) x)[i]'hi := by
  have h1 := ((holdsNum_iff_holdsInt mem a ℓ x).mp h).digit i (by
    simpa only [intDigits_natCast] using hi)
  exact h1

theorem HoldsInt.of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {a ℓ lo hi : ℕ} {z : ℤ}
    (h : HoldsInt mem₀ a ℓ z) (hf : MemUnchangedOutside mem₀ mem lo hi)
    (hle : a + 2 + intDigits ℓ z ≤ lo) : HoldsInt mem a ℓ z :=
  holdsList_of_memUnchangedOutside_left h hf (by rw [encodeInt_length]; omega)

theorem HoldsInt.of_memUnchangedOutside_right {mem₀ mem : ℕ → ℕ} {a ℓ lo hi : ℕ} {z : ℤ}
    (h : HoldsInt mem₀ a ℓ z) (hf : MemUnchangedOutside mem₀ mem lo hi)
    (hle : hi ≤ a) : HoldsInt mem a ℓ z :=
  holdsList_of_memUnchangedOutside_right h hf hle

theorem HoldsNum.of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {a ℓ x lo hi : ℕ}
    (h : HoldsNum mem₀ a ℓ x) (hf : MemUnchangedOutside mem₀ mem lo hi)
    (hle : a + 2 + numDigits ℓ x ≤ lo) : HoldsNum mem a ℓ x :=
  holdsList_of_memUnchangedOutside_left h hf (by rw [encodeNum_length]; omega)

theorem HoldsNum.of_memUnchangedOutside_right {mem₀ mem : ℕ → ℕ} {a ℓ x lo hi : ℕ}
    (h : HoldsNum mem₀ a ℓ x) (hf : MemUnchangedOutside mem₀ mem lo hi)
    (hle : hi ≤ a) : HoldsNum mem a ℓ x :=
  holdsList_of_memUnchangedOutside_right h hf hle

/-- Frame rule: writes outside `[a, a + (encodeNum ℓ x).length)` preserve `HoldsNum`. -/
theorem HoldsNum.frame {mem mem' : ℕ → ℕ} {a ℓ x : ℕ} (h : HoldsNum mem a ℓ x)
    (heq : ∀ p, a ≤ p → p < a + (encodeNum ℓ x).length → mem' p = mem p) :
    HoldsNum mem' a ℓ x :=
  Block.HoldsList.frame h heq

theorem holdsInt_iff {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ} :
    HoldsInt mem a ℓ z ↔
      mem a = (if z < 0 then 1 else 0) ∧
      mem (a + 1) = intDigits ℓ z ∧
      ∀ i (hi : i < intDigits ℓ z), mem (a + 2 + i) = (Nat.digits (2 ^ ℓ) z.natAbs)[i]'hi := by
  constructor
  · intro h
    exact ⟨h.sign, h.len, h.digit⟩
  · rintro ⟨hs, hl, hd⟩ i
    obtain ⟨idx, hidx⟩ := i
    have hidx' : idx < 2 + intDigits ℓ z := by
      have hlen : (MinCostFlow.encodeInt ℓ z).length = 2 + intDigits ℓ z := encodeInt_length ℓ z
      exact hlen ▸ hidx
    -- Unfold `Block.HoldsList` at index `⟨idx, hidx⟩` before case-splitting on `idx`.
    change mem (a + idx) = (MinCostFlow.encodeInt ℓ z)[idx]'hidx
    rcases idx with _ | _ | k
    · simpa only [Nat.add_zero, MinCostFlow.encodeInt, List.getElem_cons_zero] using hs
    · simpa only [MinCostFlow.encodeInt, intDigits, List.getElem_cons_succ,
        List.getElem_cons_zero] using hl
    · have hk : k < intDigits ℓ z := by omega
      have hdk := hd k hk
      rw [show a + (k + 2) = a + 2 + k by omega]
      exact hdk

theorem holdsNum_iff {mem : ℕ → ℕ} {a ℓ x : ℕ} :
    HoldsNum mem a ℓ x ↔
      mem a = 0 ∧
      mem (a + 1) = numDigits ℓ x ∧
      ∀ i (hi : i < numDigits ℓ x), mem (a + 2 + i) = (Nat.digits (2 ^ ℓ) x)[i]'hi := by
  rw [holdsNum_iff_holdsInt, holdsInt_iff]
  have hnot : ¬ ((x : ℤ) < 0) := by omega
  simp only [hnot, ↓reduceIte, intDigits_natCast]
  rfl

/-! ## Pure arithmetic lemmas on base-`2 ^ ℓ` digits -/

theorem one_lt_two_pow_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 < 2 ^ ℓ :=
  Nat.one_lt_two_pow (by omega)

theorem numDigits_zero (ℓ : ℕ) : numDigits ℓ 0 = 0 := by
  simp only [numDigits, Nat.digits_zero, List.length_nil]

theorem intDigits_zero (ℓ : ℕ) : intDigits ℓ 0 = 0 := by
  simp only [intDigits, Int.natAbs_zero, Nat.digits_zero, List.length_nil]

theorem digits_eq_nil_iff {ℓ x : ℕ} :
    Nat.digits (2 ^ ℓ) x = [] ↔ x = 0 := by
  constructor
  · intro h
    have hval := Nat.ofDigits_digits (2 ^ ℓ) x
    rw [h, Nat.ofDigits_nil] at hval
    exact hval.symm
  · rintro rfl
    exact Nat.digits_zero _

theorem numDigits_eq_zero_iff {ℓ x : ℕ} :
    numDigits ℓ x = 0 ↔ x = 0 := by
  rw [numDigits, List.length_eq_zero_iff, digits_eq_nil_iff]

theorem intDigits_eq_zero_iff {ℓ : ℕ} {z : ℤ} :
    intDigits ℓ z = 0 ↔ z = 0 := by
  rw [intDigits, List.length_eq_zero_iff, digits_eq_nil_iff, Int.natAbs_eq_zero]

theorem HoldsNum.eq_zero_iff_len_eq_zero {mem : ℕ → ℕ} {a ℓ x : ℕ}
    (h : HoldsNum mem a ℓ x) : x = 0 ↔ mem (a + 1) = 0 := by
  rw [h.len, numDigits_eq_zero_iff]

/-- A held nonnegative number is zero iff its digit count word is zero. -/
theorem HoldsNum.len_eq_zero_iff {mem : ℕ → ℕ} {a ℓ x : ℕ}
    (h : HoldsNum mem a ℓ x) : mem (a + 1) = 0 ↔ x = 0 :=
  h.eq_zero_iff_len_eq_zero.symm

theorem HoldsInt.eq_zero_iff_len_eq_zero {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ}
    (h : HoldsInt mem a ℓ z) : z = 0 ↔ mem (a + 1) = 0 := by
  rw [h.len, intDigits_eq_zero_iff]

theorem HoldsNum.digit_lt {mem : ℕ → ℕ} {a ℓ x : ℕ} (h : HoldsNum mem a ℓ x)
    (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i < numDigits ℓ x) : mem (a + 2 + i) < 2 ^ ℓ := by
  rw [h.digit i hi]
  exact Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem hi)

theorem HoldsInt.digit_lt {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ} (h : HoldsInt mem a ℓ z)
    (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i < intDigits ℓ z) : mem (a + 2 + i) < 2 ^ ℓ := by
  rw [h.digit i hi]
  exact Nat.digits_lt_base (one_lt_two_pow_of_pos hℓ) (List.getElem_mem hi)

theorem digits_last_ne_zero {ℓ x : ℕ} (hx : x ≠ 0) :
    (Nat.digits (2 ^ ℓ) x)[numDigits ℓ x - 1]'(by
      have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
      dsimp only [numDigits] at hpos ⊢
      omega) ≠ 0 := by
  have hlast := Nat.getLast_digit_ne_zero (2 ^ ℓ) hx
  simpa only [List.getLast_eq_getElem, numDigits] using hlast

theorem HoldsNum.top_pos {mem : ℕ → ℕ} {a ℓ x : ℕ} (h : HoldsNum mem a ℓ x)
    (hx : x ≠ 0) : 0 < mem (a + 2 + (numDigits ℓ x - 1)) := by
  have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
  rw [h.digit (numDigits ℓ x - 1) (by omega)]
  exact Nat.pos_of_ne_zero (digits_last_ne_zero hx)

theorem HoldsInt.top_pos {mem : ℕ → ℕ} {a ℓ : ℕ} {z : ℤ} (h : HoldsInt mem a ℓ z)
    (hz : z ≠ 0) : 0 < mem (a + 2 + (intDigits ℓ z - 1)) := by
  have hz' : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hpos : 0 < intDigits ℓ z := Nat.pos_of_ne_zero (mt intDigits_eq_zero_iff.mp hz)
  rw [h.digit (intDigits ℓ z - 1) (by omega)]
  exact Nat.pos_of_ne_zero (digits_last_ne_zero hz')

/-- Reconstruct `Nat.digits B x = l` from digit bounds, no trailing zero, and value `x`. -/
theorem digits_eq_of_ofDigits {B x : ℕ} (hB : 1 < B) {l : List ℕ}
    (hlt : ∀ d ∈ l, d < B) (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0)
    (hval : Nat.ofDigits B l = x) : Nat.digits B x = l := by
  subst hval
  exact Nat.digits_ofDigits B hB l hlt hlast

/-- Bound `x < (2 ^ ℓ) ^ (numDigits ℓ x)` when `1 ≤ ℓ`. -/
theorem lt_base_pow_numDigits {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) : x < (2 ^ ℓ) ^ numDigits ℓ x := by
  have hB := one_lt_two_pow_of_pos hℓ
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ ℓ) (l := Nat.digits (2 ^ ℓ) x) hB
    (fun d hd => Nat.digits_lt_base hB hd)
  rwa [Nat.ofDigits_digits] at h

/-- Decomposition of `x` into its lower `d - 1` digits and its most significant digit. -/
private theorem eq_take_add_top {ℓ x : ℕ} (hx : x ≠ 0) :
    x = Nat.ofDigits (2 ^ ℓ) ((Nat.digits (2 ^ ℓ) x).take (numDigits ℓ x - 1)) +
      (2 ^ ℓ) ^ (numDigits ℓ x - 1) * (Nat.digits (2 ^ ℓ) x)[numDigits ℓ x - 1]'(by
        have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
        dsimp only [numDigits] at hpos ⊢
        omega) := by
  set l := Nat.digits (2 ^ ℓ) x
  set d := numDigits ℓ x
  have hpos : 0 < d := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
  have hdl : l.length = d := rfl
  have hlt_d : d - 1 < l.length := by omega
  set top := l[d - 1]'hlt_d
  have hsplit : l = l.take (d - 1) ++ [top] := by
    refine List.ext_getElem ?_ fun i hi _ => ?_
    · simp only [List.length_append, List.length_take, List.length_singleton, hdl]
      omega
    · by_cases hlt : i < d - 1
      · rw [List.getElem_append_left (by simp only [List.length_take, hdl]; omega),
          List.getElem_take]
      · have heq : i = d - 1 := by omega
        subst heq
        rw [List.getElem_append_right (by simp only [List.length_take, hdl]; omega)]
        simp only [List.length_take, hdl, show min (d - 1) d = d - 1 by omega, Nat.sub_self,
          List.getElem_singleton, top]
  have hval := (Nat.ofDigits_digits (2 ^ ℓ) x).symm
  conv_lhs =>
    rw [hval, show Nat.digits (2 ^ ℓ) x = l from rfl, hsplit, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_take, hdl, min_eq_left (by omega)]

/-- Lower bound `(2 ^ ℓ) ^ (numDigits ℓ x - 1) ≤ x` when `x ≠ 0`. -/
theorem base_pow_pred_numDigits_le {ℓ x : ℕ} (hx : x ≠ 0) :
    (2 ^ ℓ) ^ (numDigits ℓ x - 1) ≤ x := by
  have heq := eq_take_add_top (ℓ := ℓ) hx
  have htop : 1 ≤ (Nat.digits (2 ^ ℓ) x)[numDigits ℓ x - 1]'(by
    have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
    dsimp only [numDigits] at hpos ⊢
    omega) := Nat.pos_of_ne_zero (digits_last_ne_zero hx)
  have hmul : (2 ^ ℓ) ^ (numDigits ℓ x - 1) ≤
      (2 ^ ℓ) ^ (numDigits ℓ x - 1) * (Nat.digits (2 ^ ℓ) x)[numDigits ℓ x - 1]'(by
        have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
        dsimp only [numDigits] at hpos ⊢
        omega) := Nat.le_mul_of_pos_right _ htop
  omega

/-- If `x < (2 ^ ℓ) ^ k`, then `numDigits ℓ x ≤ k`. -/
theorem numDigits_le_of_lt_pow {ℓ x k : ℕ} (hlt : x < (2 ^ ℓ) ^ k) :
    numDigits ℓ x ≤ k := by
  by_contra hgt
  push Not at hgt
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, numDigits_zero] at hgt
    omega
  have h1 := base_pow_pred_numDigits_le (ℓ := ℓ) hx
  have h2 : (2 ^ ℓ) ^ k ≤ (2 ^ ℓ) ^ (numDigits ℓ x - 1) :=
    Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)
  omega

theorem lt_of_numDigits_lt {ℓ x y : ℕ} (hℓ : 1 ≤ ℓ)
    (hlt : numDigits ℓ x < numDigits ℓ y) : x < y := by
  have hy : y ≠ 0 := by
    intro h0
    rw [h0, numDigits_zero] at hlt
    omega
  have h1 := lt_base_pow_numDigits (x := x) hℓ
  have h2 := base_pow_pred_numDigits_le (ℓ := ℓ) hy
  have h3 : (2 ^ ℓ) ^ numDigits ℓ x ≤ (2 ^ ℓ) ^ (numDigits ℓ y - 1) :=
    Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)
  omega

theorem numDigits_le_of_le {ℓ x y : ℕ} (hℓ : 1 ≤ ℓ) (hle : x ≤ y) :
    numDigits ℓ x ≤ numDigits ℓ y := by
  by_contra hlt
  push Not at hlt
  have := lt_of_numDigits_lt hℓ hlt
  omega

/-- Compare two equal-length digit lists by the most significant position where they differ. -/
theorem ofDigits_lt_of_top_diff {B : ℕ} (hB : 1 < B) {l₁ l₂ : List ℕ}
    (hlen : l₁.length = l₂.length) (h₁ : ∀ d ∈ l₁, d < B)
    (k : ℕ) (hk : k < l₁.length)
    (hlt : l₁[k] < l₂[k]'(hlen ▸ hk))
    (hhi : ∀ j (hj : j < l₁.length), k < j → l₁[j] = l₂[j]'(hlen ▸ hj)) :
    Nat.ofDigits B l₁ < Nat.ofDigits B l₂ := by
  have hk2 : k < l₂.length := hlen ▸ hk
  have h1_split := congrArg (Nat.ofDigits B) (List.take_append_drop k l₁)
  have h2_split := congrArg (Nat.ofDigits B) (List.take_append_drop k l₂)
  rw [Nat.ofDigits_append, List.length_take, min_eq_left hk.le] at h1_split
  rw [Nat.ofDigits_append, List.length_take, min_eq_left hk2.le] at h2_split
  have hdrop_eq : l₁.drop (k + 1) = l₂.drop (k + 1) := by
    refine List.ext_getElem (by simp only [List.length_drop, hlen]) fun j hj _ => ?_
    simp only [List.getElem_drop]
    have hkj : k + 1 + j < l₁.length := by simp only [List.length_drop] at hj; omega
    exact hhi (k + 1 + j) hkj (by omega)
  have hd1 : Nat.ofDigits B (l₁.drop k) = l₁[k] + B * Nat.ofDigits B (l₁.drop (k + 1)) := by
    rw [List.drop_eq_getElem_cons hk, Nat.ofDigits_cons]
  have hd2 : Nat.ofDigits B (l₂.drop k) = l₂[k]'hk2 + B * Nat.ofDigits B (l₂.drop (k + 1)) := by
    rw [List.drop_eq_getElem_cons hk2, Nat.ofDigits_cons]
  have hlow1 : Nat.ofDigits B (l₁.take k) < B ^ k := by
    have h := Nat.ofDigits_lt_base_pow_length hB (l := l₁.take k) (fun a ha =>
      h₁ a (List.mem_of_mem_take ha))
    rwa [List.length_take, min_eq_left hk.le] at h
  rw [← h1_split, ← h2_split, hd1, hd2, hdrop_eq]
  have hstep : B ^ k * (l₁[k] + 1) ≤ B ^ k * l₂[k]'hk2 :=
    Nat.mul_le_mul_left (B ^ k) hlt
  have hmul : B ^ k * (l₁[k] + B * Nat.ofDigits B (l₂.drop (k + 1))) + B ^ k ≤
      B ^ k * (l₂[k]'hk2 + B * Nat.ofDigits B (l₂.drop (k + 1))) := by
    nlinarith
  omega

/-- Exact binary logarithm of a positive number from its base-`2 ^ ℓ` digits. -/
theorem log_two_eq_of_digits {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) (hx : x ≠ 0) :
    Nat.log 2 x = (numDigits ℓ x - 1) * ℓ +
      Nat.log 2 ((Nat.digits (2 ^ ℓ) x)[numDigits ℓ x - 1]'(by
        have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
        dsimp only [numDigits] at hpos ⊢
        omega)) := by
  have hB := one_lt_two_pow_of_pos hℓ
  set d := numDigits ℓ x
  set l := Nat.digits (2 ^ ℓ) x
  have hpos : 0 < d := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
  have hlt_d : d - 1 < l.length := by dsimp only [d, l, numDigits] at hpos ⊢; omega
  set top := l[d - 1]'hlt_d
  have htop_pos : 0 < top := Nat.pos_of_ne_zero (digits_last_ne_zero hx)
  have hx_eq : x = Nat.ofDigits (2 ^ ℓ) (l.take (d - 1)) + 2 ^ ((d - 1) * ℓ) * top := by
    have h1 := eq_take_add_top (ℓ := ℓ) hx
    rw [← Nat.pow_mul, mul_comm ℓ (d - 1)] at h1
    exact h1
  have hlow_lt : Nat.ofDigits (2 ^ ℓ) (l.take (d - 1)) < 2 ^ ((d - 1) * ℓ) := by
    have h1 := Nat.ofDigits_lt_base_pow_length hB (l := l.take (d - 1)) (fun a ha =>
      Nat.digits_lt_base hB (List.mem_of_mem_take ha))
    have hlen_take : (l.take (d - 1)).length = d - 1 := by
      rw [List.length_take]; dsimp only [d, l, numDigits] at hpos ⊢; omega
    rwa [hlen_take, ← Nat.pow_mul, mul_comm ℓ (d - 1)] at h1
  set k := Nat.log 2 top
  have hk_lo : 2 ^ k ≤ top := Nat.pow_log_le_self 2 (by omega)
  have hk_hi : top + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) top
  have hge : 2 ^ ((d - 1) * ℓ + k) ≤ x := by
    rw [Nat.pow_add, hx_eq]
    have := Nat.mul_le_mul_left (2 ^ ((d - 1) * ℓ)) hk_lo
    omega
  have hlt : x < 2 ^ ((d - 1) * ℓ + k + 1) := by
    rw [show (d - 1) * ℓ + k + 1 = (d - 1) * ℓ + (k + 1) by omega, Nat.pow_add, hx_eq]
    have := Nat.mul_le_mul_left (2 ^ ((d - 1) * ℓ)) hk_hi
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hx hlt))
    (Nat.le_log_of_pow_le (by decide) hge)

theorem numBits_eq_of_digits {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) (hx : x ≠ 0) :
    numBits x = (numDigits ℓ x - 1) * ℓ +
      Nat.log 2 ((Nat.digits (2 ^ ℓ) x)[numDigits ℓ x - 1]'(by
        have hpos : 0 < numDigits ℓ x := Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp hx)
        dsimp only [numDigits] at hpos ⊢
        omega)) + 1 := by
  rw [numBits, log_two_eq_of_digits hℓ hx]

theorem intBits_eq_numBits_succ (z : ℤ) :
    MinCostFlow.intBits z = numBits z.natAbs + 1 := by
  simp only [MinCostFlow.intBits, numBits]

/-! ## Digit-sum and length bounds for addition and summation -/

/-- Sum of the base-`2 ^ ℓ` digits of `x`. -/
@[expose] def digitSum (ℓ x : ℕ) : ℕ :=
  (Nat.digits (2 ^ ℓ) x).sum

theorem digitSum_zero (ℓ : ℕ) : digitSum ℓ 0 = 0 := by
  simp only [digitSum, Nat.digits_zero, List.sum_nil]

theorem digitSum_le_mul_numDigits {ℓ x : ℕ} (hℓ : 1 ≤ ℓ) :
    digitSum ℓ x ≤ (2 ^ ℓ - 1) * numDigits ℓ x := by
  have hB := one_lt_two_pow_of_pos hℓ
  have hle : ∀ a ∈ Nat.digits (2 ^ ℓ) x, a ≤ 2 ^ ℓ - 1 := fun a ha => by
    have := Nat.digits_lt_base hB ha
    omega
  have hsum := List.sum_le_length_nsmul (Nat.digits (2 ^ ℓ) x) (2 ^ ℓ - 1) hle
  simpa only [digitSum, numDigits, smul_eq_mul, mul_comm] using hsum

theorem numDigits_add_le {ℓ x y : ℕ} (hℓ : 1 ≤ ℓ) :
    numDigits ℓ (x + y) ≤ max (numDigits ℓ x) (numDigits ℓ y) + 1 := by
  have hB := one_lt_two_pow_of_pos hℓ
  set m := max (numDigits ℓ x) (numDigits ℓ y)
  have hx : x < (2 ^ ℓ) ^ m :=
    (lt_base_pow_numDigits hℓ).trans_le (Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_left _ _))
  have hy : y < (2 ^ ℓ) ^ m :=
    (lt_base_pow_numDigits hℓ).trans_le (Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_right _ _))
  have hxy : x + y < (2 ^ ℓ) ^ (m + 1) := by
    rw [pow_succ]
    have h2 : 2 ≤ 2 ^ ℓ := hB
    nlinarith
  exact numDigits_le_of_lt_pow hxy

private theorem sum_lt_base_pow_sum_digits {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (xs : List ℕ)
    (hne : xs.sum ≠ 0) :
    xs.sum < (2 ^ ℓ) ^ (xs.map (numDigits ℓ)).sum := by
  induction xs with
  | nil => simp only [List.sum_nil] at hne; exact absurd rfl hne
  | cons a tl ih =>
    simp only [List.sum_cons, List.map_cons, pow_add] at hne ⊢
    by_cases ha : a = 0
    · subst ha
      rw [zero_add] at hne ⊢
      rw [numDigits_zero, pow_zero, one_mul]
      exact ih hne
    · by_cases htl : tl.sum = 0
      · rw [htl, add_zero]
        have h1 : 1 ≤ (2 ^ ℓ) ^ (tl.map (numDigits ℓ)).sum :=
          Nat.one_le_pow _ _ (Nat.two_pow_pos ℓ)
        have h2 := lt_base_pow_numDigits (ℓ := ℓ) (x := a) hℓ
        nlinarith
      · have h2 : 2 ≤ 2 ^ ℓ := one_lt_two_pow_of_pos hℓ
        have ha_pos : 1 ≤ numDigits ℓ a :=
          Nat.pos_of_ne_zero (mt numDigits_eq_zero_iff.mp ha)
        have htl_lt := ih htl
        have htl_pos : 1 ≤ (tl.map (numDigits ℓ)).sum := by
          by_contra h0
          push Not at h0
          have h0' : (tl.map (numDigits ℓ)).sum = 0 := by omega
          rw [h0', pow_zero] at htl_lt
          omega
        have hpa : 2 ≤ (2 ^ ℓ) ^ numDigits ℓ a :=
          h2.trans (Nat.le_self_pow (by omega) (2 ^ ℓ))
        have hptl : 2 ≤ (2 ^ ℓ) ^ (tl.map (numDigits ℓ)).sum :=
          h2.trans (Nat.le_self_pow (by omega) (2 ^ ℓ))
        have ha_lt := lt_base_pow_numDigits (ℓ := ℓ) (x := a) hℓ
        nlinarith

theorem numDigits_sum_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (xs : List ℕ) :
    numDigits ℓ xs.sum ≤ (xs.map (numDigits ℓ)).sum := by
  by_cases h0 : xs.sum = 0
  · rw [h0, numDigits_zero]; exact Nat.zero_le _
  · exact numDigits_le_of_lt_pow (sum_lt_base_pow_sum_digits hℓ xs h0)

/-- Splitting a list of digits at position `k` splits its base-`B` value. -/
theorem ofDigits_take_add_drop (B : ℕ) (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    Nat.ofDigits B (l.take k) + B ^ k * Nat.ofDigits B (l.drop k) = Nat.ofDigits B l := by
  have h := congrArg (Nat.ofDigits B) (List.take_append_drop k l)
  rw [Nat.ofDigits_append, List.length_take, min_eq_left hk] at h
  exact h

/-- Splitting `Nat.ofDigits B l` at the last element for Horner evaluation. -/
theorem ofDigits_drop_succ {B : ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    Nat.ofDigits B (l.drop i) = l[i] + B * Nat.ofDigits B (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, Nat.ofDigits_cons]

/-- Every suffix value `Nat.ofDigits B (l.drop i)` is at most `Nat.ofDigits B l` when `1 ≤ B`. -/
theorem ofDigits_drop_le {B : ℕ} (hB : 1 ≤ B) (l : List ℕ) (i : ℕ) :
    Nat.ofDigits B (l.drop i) ≤ Nat.ofDigits B l := by
  induction i generalizing l with
  | zero => simp only [List.drop_zero, le_rfl]
  | succ i ih =>
    cases l with
    | nil => simp only [List.drop_nil, Nat.ofDigits_nil, le_rfl]
    | cons a tl =>
      simp only [List.drop_succ_cons, Nat.ofDigits_cons]
      have h1 := ih tl
      have h2 := Nat.le_mul_of_pos_left (Nat.ofDigits B tl) hB
      omega

end Papers.arxiv_2608_30945.RAM.Lib
