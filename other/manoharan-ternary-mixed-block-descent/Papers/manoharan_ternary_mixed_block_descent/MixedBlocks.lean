/-
Copyright 2026 Ilakkuvaselvi Manoharan.
Licensed under the Apache License, Version 2.0.
Authors: Ilakkuvaselvi Manoharan

Based on Ilakkuvaselvi Manoharan, Exact Descent for Short Mixed Blocks of a
Ternary Collatz-Type Map, version 1, https://doi.org/10.5281/zenodo.25213506.
The source manuscript is licensed CC BY 4.0. OpenAI Codex assisted with formalization.
-/
module

public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact descent for short mixed blocks

The congruence equation for a labeled word of expanding steps followed by a contraction.
-/

public section

namespace Papers.manoharan_ternary_mixed_block_descent

open Function

/-- The ternary map of Section 1, with exact division on each residue class. -/
@[expose] def step (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then (4 * n + 8) / 3 else (4 * n + 1) / 3

/-- A bit represents the expanding residue `1` when true, and `2` when false. -/
@[expose] def label (b : Bool) : ℕ := if b then 1 else 2

/-- The numerator offset for an expanding branch. -/
@[expose] def correction (b : Bool) : ℕ := if b then 8 else 1

/-- The affine correction of an expanding word, written with the first step at the head. -/
@[expose] def offset : List Bool → ℕ
  | [] => 0
  | b :: w => 4 ^ w.length * correction b + 3 * offset w

/-- The first `w.length` steps follow the expanding labels in `w`. -/
@[expose] def Follows : List Bool → ℕ → Prop
  | [], _ => True
  | b :: w, n => n % 3 = label b ∧ Follows w (step n)

instance (w : List Bool) (n : ℕ) : Decidable (Follows w n) := by
  induction w generalizing n with
  | nil => exact isTrue trivial
  | cons b w ih =>
    letI : Decidable (Follows w (step n)) := ih (step n)
    change Decidable (n % 3 = label b ∧ Follows w (step n))
    infer_instance

/-- The seed follows `w` and immediately contracts at its next step. -/
@[expose] def Realizes (w : List Bool) (n : ℕ) : Prop :=
  Follows w n ∧ step^[w.length] n % 3 = 0

instance (w : List Bool) (n : ℕ) : Decidable (Realizes w n) := by
  unfold Realizes
  infer_instance

private theorem realizes_cons {b : Bool} {w : List Bool} {n : ℕ} :
    Realizes (b :: w) n ↔ n % 3 = label b ∧ Realizes w (step n) := by
  rw [Realizes, List.length_cons, iterate_succ_apply, Follows, Realizes]
  exact and_assoc

private theorem expanding_step {b : Bool} {n : ℕ} (h : n % 3 = label b) :
    3 * step n = 4 * n + correction b := by
  cases b <;> simp [label] at h <;> simp [step, correction, h] <;> omega

private theorem numerator_cons {b : Bool} {w : List Bool} {n : ℕ} (h : n % 3 = label b) :
    4 ^ (b :: w).length * n + offset (b :: w) = 3 * (4 ^ w.length * step n + offset w) := by
  rw [List.length_cons, pow_succ, offset]
  calc
    _ = 4 ^ w.length * (4 * n + correction b) + 3 * offset w := by ring
    _ = _ := by rw [← expanding_step h]; ring

/-- Before any contracting step, the iterated endpoint satisfies the exact affine equation. -/
theorem affine_of_follows {w : List Bool} {n : ℕ} (h : Follows w n) :
    3 ^ w.length * step^[w.length] n = 4 ^ w.length * n + offset w := by
  induction w generalizing n with
  | nil => simp [offset]
  | cons b w ih =>
    rcases h with ⟨hb, hw⟩
    rw [numerator_cons hb, List.length_cons, pow_succ, iterate_succ_apply]
    calc
      _ = 3 * (3 ^ w.length * step^[w.length] (step n)) := by ring
      _ = _ := congrArg (3 * ·) (ih hw)

private theorem follows_take {w : List Bool} {n : ℕ} (h : Follows w n) (i : ℕ) :
    Follows (w.take i) n := by
  induction w generalizing n i with
  | nil => simp [Follows]
  | cons b w ih =>
    cases i with
    | zero => trivial
    | succ i => exact ⟨h.1, ih h.2 i⟩

/-- The affine identity holds at each prefix, with the offset of that prefix. -/
theorem prefix_affine {w : List Bool} {n i : ℕ} (h : Follows w n) (hi : i ≤ w.length) :
    3 ^ i * step^[i] n = 4 ^ i * n + offset (w.take i) := by
  simpa only [List.length_take, min_eq_left hi] using affine_of_follows (follows_take h i)

/-- The numerator is divisible by one additional factor of three at the contracting step. -/
theorem affine_of_realizes {w : List Bool} {n : ℕ} (h : Realizes w n) :
    3 ^ (w.length + 1) * step^[w.length + 1] n = 4 ^ w.length * n + offset w := by
  have hstep : 3 * step (step^[w.length] n) = step^[w.length] n := by
    have hd := h.2
    rw [step, ite_eq_left hd]
    omega
  rw [iterate_succ_apply', pow_succ, mul_assoc, hstep, affine_of_follows h.1]

/-- The affine numerator gives the endpoint after the final contracting step. -/
theorem endpoint_of_realizes {w : List Bool} {n : ℕ} (h : Realizes w n) :
    step^[w.length + 1] n = (4 ^ w.length * n + offset w) / 3 ^ (w.length + 1) := by
  rw [← affine_of_realizes h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem label_of_dvd_numerator {b : Bool} {w : List Bool} {n : ℕ}
    (h : 3 ^ ((b :: w).length + 1) ∣ 4 ^ (b :: w).length * n + offset (b :: w)) :
    n % 3 = label b := by
  have hp : 3 ∣ (3 : ℕ) ^ ((b :: w).length + 1) := by
    rw [pow_succ]; exact dvd_mul_left 3 _
  have hmod := Nat.dvd_iff_mod_eq_zero.mp (hp.trans h)
  rw [offset] at hmod
  rw [Nat.add_mod, Nat.add_mod (4 ^ w.length * correction b),
    Nat.mul_mod (4 ^ (b :: w).length) n, Nat.mul_mod (4 ^ w.length) (correction b),
    four_pow_mod_three, four_pow_mod_three] at hmod
  have hz : (3 * offset w) % 3 = 0 := by omega
  cases b <;> simp [correction, label, hz] at hmod ⊢ <;> omega

/-- A word followed by the contracting digit is realized exactly on the seeds satisfying the
divisibility test of Section 1. -/
theorem realizes_iff_dvd (w : List Bool) (n : ℕ) :
    Realizes w n ↔ 3 ^ (w.length + 1) ∣ 4 ^ w.length * n + offset w := by
  constructor
  · intro h
    rw [← affine_of_realizes h]
    exact dvd_mul_right _ _
  · induction w generalizing n with
    | nil => simp [Realizes, Follows, offset, Nat.dvd_iff_mod_eq_zero]
    | cons b w ih =>
      intro h
      have hb := label_of_dvd_numerator h
      rw [numerator_cons hb, List.length_cons, pow_succ, mul_comm (3 ^ (w.length + 1)) 3,
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at h
      exact realizes_cons.mpr ⟨hb, ih _ h⟩

private theorem follows_inj {u v : List Bool} {n : ℕ} (hu : Follows u n) (hv : Follows v n)
    (hlen : u.length = v.length) : u = v := by
  induction u generalizing v n with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hab : a = b := by
        have he := hu.1.symm.trans hv.1
        cases a <;> cases b <;> simp_all [label]
      have huv := ih hu.2 hv.2 (by simpa using hlen)
      rw [hab, huv]

/-- Every prescribed expansion word followed by a contraction has one canonical residue. -/
theorem existsUnique_residue (w : List Bool) :
    ∃! r : ℕ, r < 3 ^ (w.length + 1) ∧
      ∀ n, Realizes w n ↔ n ≡ r [MOD 3 ^ (w.length + 1)] := by
  let m := 3 ^ (w.length + 1)
  let _ : NeZero m := ⟨by dsimp [m]; positivity⟩
  have hcop : (4 ^ w.length).Coprime m := by
    exact ((by decide : Nat.Coprime 4 3).pow_left _).pow_right _
  let a := ZMod.unitOfCoprime (4 ^ w.length) hcop
  let z : ZMod m := ↑a⁻¹ * (-↑(offset w))
  have hz (n : ℕ) : Realizes w n ↔ (n : ZMod m) = z := by
    rw [realizes_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    change (↑(4 ^ w.length * n + offset w) : ZMod m) = 0 ↔ _
    rw [Nat.cast_add, Nat.cast_mul, ← ZMod.coe_unitOfCoprime (4 ^ w.length) hcop]
    change (↑a : ZMod m) * (n : ZMod m) + ↑(offset w) = 0 ↔ _
    constructor
    · intro h
      have he : (↑a : ZMod m) * (n : ZMod m) = -↑(offset w) := by
        calc
          _ = (↑a : ZMod m) * (n : ZMod m) + ↑(offset w) - ↑(offset w) := by ring
          _ = _ := by rw [h, zero_sub]
      calc
        (n : ZMod m) = ↑a⁻¹ * ((↑a : ZMod m) * (n : ZMod m)) := by
          rw [← mul_assoc]; simp
        _ = z := by rw [he]
    · intro h
      rw [h]
      change (↑a : ZMod m) * (↑a⁻¹ * (-↑(offset w))) + ↑(offset w) = 0
      rw [← mul_assoc]
      simp
  have hr (n : ℕ) : Realizes w n ↔ n ≡ z.val [MOD m] := by
    rw [hz, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  refine ⟨z.val, ⟨ZMod.val_lt _, hr⟩, ?_⟩
  intro r hr'
  have he := (hr r).1 ((hr'.2 r).2 (Nat.ModEq.refl r))
  have hrlt : r < m := hr'.1
  change r % m = z.val % m at he
  rwa [Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt (ZMod.val_lt z)] at he

/-- Words of the same length with a common admissible residue are equal. -/
theorem eq_of_common_residue {u v : List Bool} (hlen : u.length = v.length) {r : ℕ}
    (hu : ∀ n, Realizes u n ↔ n ≡ r [MOD 3 ^ (u.length + 1)])
    (hv : ∀ n, Realizes v n ↔ n ≡ r [MOD 3 ^ (v.length + 1)]) : u = v := by
  exact follows_inj ((hu r).2 (Nat.ModEq.refl r)).1 ((hv r).2 (Nat.ModEq.refl r)).1 hlen

/-- The first `j` steps expand, and the following step contracts. -/
@[expose] def FirstContraction (j n : ℕ) : Prop :=
  (∀ i : Fin j, step^[i.val] n % 3 ≠ 0) ∧ step^[j] n % 3 = 0

instance (j n : ℕ) : Decidable (FirstContraction j n) := by
  unfold FirstContraction
  infer_instance

private theorem follows_nonzero {w : List Bool} {n i : ℕ} (h : Follows w n)
    (hi : i < w.length) : step^[i] n % 3 ≠ 0 := by
  induction w generalizing n i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero =>
      rw [iterate_zero_apply, h.1]
      cases b <;> decide
    | succ i =>
      rw [iterate_succ_apply]
      exact ih h.2 (by simpa using hi)

/-- A labeled block realizes the unlabeled first-contraction time given by its length. -/
theorem firstContraction_of_realizes {w : List Bool} {n : ℕ} (h : Realizes w n) :
    FirstContraction w.length n :=
  ⟨fun i => follows_nonzero h.1 i.isLt, h.2⟩

/-- Every first-contraction block has an expanding label word of the prescribed length. -/
theorem exists_word_of_firstContraction {j n : ℕ} (h : FirstContraction j n) :
    ∃ w : List Bool, w.length = j ∧ Realizes w n := by
  induction j generalizing n with
  | zero => exact ⟨[], rfl, trivial, h.2⟩
  | succ j ih =>
    have hn := h.1 ⟨0, Nat.succ_pos j⟩
    change n % 3 ≠ 0 at hn
    have ht : FirstContraction j (step n) := by
      constructor
      · intro i
        have hi := h.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa only [iterate_succ_apply] using hi
      · simpa only [iterate_succ_apply] using h.2
    obtain ⟨w, hw, hr⟩ := ih ht
    let b : Bool := decide (n % 3 = 1)
    have hb : n % 3 = label b := by
      by_cases h1 : n % 3 = 1
      · simp [b, label, h1]
      · have h2 : n % 3 = 2 := by omega
        simp [b, label, h2]
    exact ⟨b :: w, by simp [hw], realizes_cons.mpr ⟨hb, hr⟩⟩

private theorem offset_upper (w : List Bool) : offset w + 8 * 3 ^ w.length ≤ 8 * 4 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hc : correction b ≤ 8 := by cases b <;> decide
    rw [offset, List.length_cons, pow_succ, pow_succ]
    calc
      _ = 4 ^ w.length * correction b + 3 * (offset w + 8 * 3 ^ w.length) := by ring
      _ ≤ 4 ^ w.length * 8 + 3 * (8 * 4 ^ w.length) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ ih)
      _ = _ := by ring

/-- For three expanding steps, the paper's uniform bound already gives descent at seeds at
least 18. -/
theorem three_expansions_descend_of_eighteen {n : ℕ} (hn : 18 ≤ n)
    (h : FirstContraction 3 n) : step^[4] n < n := by
  obtain ⟨w, hw, hr⟩ := exists_word_of_firstContraction h
  have hupper := offset_upper w
  have hvalue := affine_of_realizes hr
  rw [hw] at hupper hvalue
  norm_num at hupper hvalue ⊢
  omega

/-- A block with exactly three expansions descends precisely when its seed differs from 4. -/
theorem three_expansions_descend_iff {n : ℕ} (h : FirstContraction 3 n) :
    step^[4] n < n ↔ n ≠ 4 := by
  by_cases hn : 18 ≤ n
  · exact ⟨fun _ => by omega, fun _ => three_expansions_descend_of_eighteen hn h⟩
  · have small : ∀ a : Fin 18, FirstContraction 3 a.val → (step^[4] a.val < a.val ↔ a.val ≠ 4) :=
      by decide
    exact small ⟨n, by omega⟩ h

/-- Seed 4 realizes the exceptional block and moves to 5, so the sharp cutoff is 5. -/
theorem three_expansions_exception : FirstContraction 3 4 ∧ step^[4] 4 = 5 := by decide

/-- The eight rows in Section 2 give the word, correction, least seed, and endpoint. -/
@[expose] def threeExpansionRows : List (List Bool × ℕ × ℕ × ℕ) :=
  [([true, true, true], 296, 46, 40), ([true, true, false], 233, 28, 25),
    ([true, false, true], 212, 22, 20), ([true, false, false], 149, 4, 5),
    ([false, true, true], 184, 68, 56), ([false, true, false], 121, 50, 41),
    ([false, false, true], 100, 44, 36), ([false, false, false], 37, 26, 21)]

/-- Each tabulated seed is the positive representative below 81, realizes its displayed
word and has the specified offset and four-step endpoint. -/
theorem three_expansion_rows_verified : ∀ i : Fin threeExpansionRows.length,
    let (w, b, r, t) := threeExpansionRows[i]
    w.length = 3 ∧ offset w = b ∧ 0 < r ∧ r < 81 ∧ Realizes w r ∧ step^[4] r = t := by
  decide

/-- The table covers every possible labeled word of three expanding steps. -/
theorem three_expansion_rows_cover (w : List Bool) (hw : w.length = 3) :
    ∃ i : Fin 8, (threeExpansionRows[i.val]'(i.isLt)).1 = w := by
  match w with
  | [a, b, c] =>
    cases a <;> cases b <;> cases c <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
        exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
  | [] | [_] | [_, _] => simp at hw
  | _ :: _ :: _ :: _ :: _ => simp at hw

/-- In an admissible three-expansion residue class, lifting a seed by `81 * t` lifts
its endpoint by `64 * t`. -/
theorem three_expansion_endpoint_lift {w : List Bool} {n m : ℕ} (hw : w.length = 3)
    (hn : Realizes w n) (hm : Realizes w m) (t : ℕ) (h : m = n + 81 * t) :
    step^[4] m = step^[4] n + 64 * t := by
  have hleft := affine_of_realizes hn
  have hright := affine_of_realizes hm
  rw [hw] at hleft hright
  norm_num at hleft hright ⊢
  omega

/-- A positive seed contracts below itself when its first contraction follows at most two
expansions. -/
theorem shorter_block_descends {j n : ℕ} (hj : j ≤ 2) (hn : 0 < n)
    (h : FirstContraction j n) : step^[j + 1] n < n := by
  by_cases hn6 : n < 6
  · have small : ∀ i : Fin 3, ∀ a : Fin 6, 0 < a.val → FirstContraction i.val a.val →
        step^[i.val + 1] a.val < a.val := by decide
    exact small ⟨j, by omega⟩ ⟨n, hn6⟩ hn h
  · obtain ⟨w, hw, hr⟩ := exists_word_of_firstContraction h
    have hupper := offset_upper w
    have hvalue := affine_of_realizes hr
    rw [hw] at hupper hvalue
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl <;> norm_num at hupper hvalue ⊢ <;> omega

private theorem long_block_slope {j : ℕ} (hj : 4 ≤ j) : 3 ^ (j + 1) < (4 : ℕ) ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => decide
  | succ k ih =>
    change 3 ^ (4 + k + 1 + 1) < 4 ^ (4 + k + 1)
    rw [pow_succ (3 : ℕ) (4 + k + 1), pow_succ (4 : ℕ) (4 + k)]
    calc
      _ < 4 ^ (4 + k) * 3 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

/-- A positive seed increases across a first-contraction block with at least four expansions. -/
theorem longer_block_increases {j n : ℕ} (hj : 4 ≤ j) (hn : 0 < n)
    (h : FirstContraction j n) : n < step^[j + 1] n := by
  obtain ⟨w, hw, hr⟩ := exists_word_of_firstContraction h
  have hvalue := affine_of_realizes hr
  rw [hw] at hvalue
  have hmul : 3 ^ (j + 1) * n < 3 ^ (j + 1) * step^[j + 1] n := by
    calc
      _ < 4 ^ j * n := Nat.mul_lt_mul_of_pos_right (long_block_slope hj) hn
      _ ≤ 4 ^ j * n + offset w := Nat.le_add_right _ _
      _ = _ := hvalue.symm
  exact Nat.lt_of_mul_lt_mul_left hmul

end Papers.manoharan_ternary_mixed_block_descent
