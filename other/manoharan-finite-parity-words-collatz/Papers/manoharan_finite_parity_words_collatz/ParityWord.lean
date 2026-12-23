/-
Copyright 2026 Ilakkuvaselvi Manoharan.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan

Based on Ilakkuvaselvi Manoharan, Finite Parity Words and Exact Descent Tests
for Shortcut Collatz, version 1, https://doi.org/10.5281/zenodo.25266004.
The source manuscript is licensed CC BY 4.0. OpenAI Codex assisted this adaptation.
-/
module

/- Source paper attribution (adapted work): Ilakkuvaselvi Manoharan,
   Finite Parity Words and Exact Descent Tests for Shortcut Collatz, version 1,
   https://doi.org/10.5281/zenodo.25266004, CC BY 4.0. -/

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite parity words for shortcut Collatz

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA
ORCID 0009-0008-8073-5416

The arithmetic is written with cleared denominators. The descent margin is an integer.
OpenAI Codex assisted with the Lean draft.
-/

public section

namespace Papers.manoharan_finite_parity_words_collatz

open Function

/-- The shortcut step combines an odd step and its following halving. -/
def shortcutCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- True records an odd state. -/
def parityBit (n : ℕ) : Bool := decide (n % 2 ≠ 0)

/-- A finite binary word in time order, with true recording odd parity. -/
abbrev ParityWord := List Bool

/-- The first `k` parities, in time order. -/
def parityWord : ℕ → ℕ → ParityWord
  | 0, _ => []
  | k + 1, n => parityBit n :: parityWord k (shortcutCollatz n)

theorem shortcut_pos (n : ℕ) (hn : 0 < n) : 0 < shortcutCollatz n := by
  unfold shortcutCollatz
  split <;> omega

theorem iterate_pos (k n : ℕ) (hn : 0 < n) : 0 < shortcutCollatz^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [iterate_succ_apply']; exact shortcut_pos _ ih

theorem parityWord_length (k n : ℕ) : (parityWord k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityWord, ih]

theorem parityWord_append (i j n : ℕ) :
    parityWord (i + j) n = parityWord i n ++ parityWord j (shortcutCollatz^[i] n) := by
  induction i generalizing n with
  | zero => simp [parityWord]
  | succ i ih =>
    simp only [Nat.succ_add, parityWord, iterate_succ_apply, ih, List.cons_append]

theorem parityWord_prefix (i k n : ℕ) (hik : i ≤ k) :
    (parityWord k n).take i = parityWord i n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [parityWord_append]
  simpa only [parityWord_length] using
    (List.take_append_length (l₁ := parityWord i n)
      (l₂ := parityWord j (shortcutCollatz^[i] n)))

/-- A cleared affine relation, with coefficients in chronological composition order. -/
@[ext] structure AffineBlock where
  /-- The coefficient of the starting value in the cleared endpoint equation. -/
  multiplier : ℕ
  /-- The additive term in the cleared endpoint equation. -/
  correction : ℕ
  /-- The coefficient of the endpoint in the cleared endpoint equation. -/
  denominator : ℕ

namespace AffineBlock

/-- The affine block for the empty word. -/
def identity : AffineBlock := ⟨1, 0, 1⟩

/-- Apply `u` first, then `v`. -/
def comp (u v : AffineBlock) : AffineBlock :=
  ⟨v.multiplier * u.multiplier, v.multiplier * u.correction + u.denominator * v.correction,
    v.denominator * u.denominator⟩

/-- The affine block for a single even or odd shortcut step. -/
def bit (b : Bool) : AffineBlock :=
  ⟨if b then 3 else 1, if b then 1 else 0, 2⟩

theorem identity_comp (u : AffineBlock) : identity.comp u = u := by
  ext <;> simp [identity, comp]

theorem comp_identity (u : AffineBlock) : u.comp identity = u := by
  ext <;> simp [identity, comp]

theorem comp_assoc (u v w : AffineBlock) : (u.comp v).comp w = u.comp (v.comp w) := by
  ext <;> simp [comp] <;> ring

theorem comp_spec (u v : AffineBlock) (x y z : ℕ)
    (hu : u.denominator * y = u.multiplier * x + u.correction)
    (hv : v.denominator * z = v.multiplier * y + v.correction) :
    (u.comp v).denominator * z = (u.comp v).multiplier * x + (u.comp v).correction := by
  calc
    _ = u.denominator * (v.denominator * z) := by
      simp only [comp]
      ring
    _ = v.multiplier * (u.denominator * y) + u.denominator * v.correction := by rw [hv]; ring
    _ = _ := by rw [hu]; simp only [comp]; ring

end AffineBlock

/-- The number of odd steps recorded by a parity word. -/
def oddCount : ParityWord → ℕ
  | [] => 0
  | b :: w => oddCount w + if b then 1 else 0

/-- The affine block obtained by composing the steps of a parity word. -/
def toAffineBlock : ParityWord → AffineBlock
  | [] => AffineBlock.identity
  | b :: w => (AffineBlock.bit b).comp (toAffineBlock w)

/-- The additive term in the affine block for a parity word. -/
def affineCorrection (w : ParityWord) : ℕ := (toAffineBlock w).correction

theorem toAffineBlock_append (u v : ParityWord) :
    toAffineBlock (u ++ v) = (toAffineBlock u).comp (toAffineBlock v) := by
  induction u with
  | nil => simp only [List.nil_append, toAffineBlock, AffineBlock.identity_comp]
  | cons b u ih =>
    simp only [List.cons_append, toAffineBlock, ih, AffineBlock.comp_assoc]

theorem toAffineBlock_denominator (w : ParityWord) :
    (toAffineBlock w).denominator = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [toAffineBlock, AffineBlock.comp, AffineBlock.bit, ih, pow_succ]

theorem toAffineBlock_multiplier (w : ParityWord) :
    (toAffineBlock w).multiplier = 3 ^ oddCount w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [toAffineBlock, AffineBlock.comp, AffineBlock.bit, oddCount, ih, pow_succ]

theorem affineCorrection_append_bit (w : ParityWord) (b : Bool) :
    affineCorrection (w ++ [b]) =
      (if b then 3 else 1) * affineCorrection w + 2 ^ w.length * (if b then 1 else 0) := by
  simp [affineCorrection, toAffineBlock_append, toAffineBlock, AffineBlock.comp,
    AffineBlock.bit, AffineBlock.identity, toAffineBlock_denominator]

private theorem shortcut_cleared (n : ℕ) :
    (AffineBlock.bit (parityBit n)).denominator * shortcutCollatz n =
      (AffineBlock.bit (parityBit n)).multiplier * n +
        (AffineBlock.bit (parityBit n)).correction := by
  by_cases he : n % 2 = 0 <;> simp [AffineBlock.bit, parityBit, shortcutCollatz, he] <;> omega

theorem parityWord_affine (k n : ℕ) :
    (toAffineBlock (parityWord k n)).denominator * shortcutCollatz^[k] n =
      (toAffineBlock (parityWord k n)).multiplier * n + affineCorrection (parityWord k n) := by
  unfold affineCorrection
  induction k generalizing n with
  | zero => simp [parityWord, toAffineBlock, AffineBlock.identity]
  | succ k ih =>
    simp only [parityWord, toAffineBlock, iterate_succ_apply]
    exact AffineBlock.comp_spec _ _ _ _ _ (shortcut_cleared n) (ih (shortcutCollatz n))

theorem iterate_eq_affine_word (k n : ℕ) :
    2 ^ k * shortcutCollatz^[k] n =
      3 ^ oddCount (parityWord k n) * n + affineCorrection (parityWord k n) := by
  simpa only [toAffineBlock_denominator, parityWord_length, toAffineBlock_multiplier] using
    parityWord_affine k n

theorem iterate_eq_affine_quotient (k n : ℕ) :
    shortcutCollatz^[k] n =
      (3 ^ oddCount (parityWord k n) * n + affineCorrection (parityWord k n)) / 2 ^ k := by
  rw [← iterate_eq_affine_word, Nat.mul_comm]
  exact (Nat.mul_div_cancel _ (by positivity)).symm

private theorem shortcut_lift (n q : ℕ) :
    shortcutCollatz (n + 2 * q) =
      shortcutCollatz n + (AffineBlock.bit (parityBit n)).multiplier * q := by
  have hmod : (n + 2 * q) % 2 = n % 2 := by omega
  by_cases he : n % 2 = 0 <;>
    simp [shortcutCollatz, hmod, parityBit, AffineBlock.bit, he] <;> omega

theorem parityWord_lift (k n q : ℕ) :
    parityWord k (n + 2 ^ k * q) = parityWord k n := by
  induction k generalizing n q with
  | zero => rfl
  | succ k ih =>
    rw [show 2 ^ (k + 1) * q = 2 * (2 ^ k * q) by rw [pow_succ]; ac_rfl]
    have hparity : parityBit (n + 2 * (2 ^ k * q)) = parityBit n := by
      simp only [parityBit, show (n + 2 * (2 ^ k * q)) % 2 = n % 2 by omega]
    simp only [parityWord, hparity, shortcut_lift]
    rw [Nat.mul_left_comm (AffineBlock.bit (parityBit n)).multiplier, ih]

theorem iterate_lift (k n q : ℕ) :
    shortcutCollatz^[k] (n + 2 ^ k * q) =
      shortcutCollatz^[k] n + 3 ^ oddCount (parityWord k n) * q := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.mul_add (2 ^ k), iterate_eq_affine_word k (n + 2 ^ k * q), parityWord_lift,
    iterate_eq_affine_word k n]
  ring

private theorem three_pow_mod_two (s : ℕ) : (3 : ℕ) ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ, Nat.mul_mod, ih]

theorem next_parity_flip (k n : ℕ) :
    parityBit (shortcutCollatz^[k] (n + 2 ^ k)) =
      !(parityBit (shortcutCollatz^[k] n)) := by
  rw [show n + 2 ^ k = n + 2 ^ k * 1 by simp, iterate_lift, Nat.mul_one]
  let x := shortcutCollatz^[k] n
  let a := 3 ^ oddCount (parityWord k n)
  change parityBit (x + a) = !parityBit x
  have ha : a % 2 = 1 := three_pow_mod_two _
  by_cases he : x % 2 = 0
  · have hf : (x + a) % 2 ≠ 0 := by omega
    simp [parityBit, he, hf]
  · have hf : (x + a) % 2 = 0 := by omega
    simp [parityBit, he, hf]

theorem parityWord_reduce (k n : ℕ) :
    parityWord k n = parityWord k (n % 2 ^ k) := by
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact parityWord_lift k (n % 2 ^ k) (n / 2 ^ k)

theorem residue_lift_children (p n : ℕ) (hn : n < 2 * p) :
    n = n % p ∨ n = n % p + p := by
  by_cases hp : n < p
  · exact Or.inl (Nat.mod_eq_of_lt hp).symm
  · right
    have hsub : n - p < p := by omega
    have he : n = n - p + p := by omega
    have hm : n % p = (n - p) % p := by
      conv_lhs => rw [he]
      simp
    rw [hm, Nat.mod_eq_of_lt hsub]
    exact he

theorem parityWord_injective_below (k : ℕ) {m n : ℕ}
    (hm : m < 2 ^ k) (hn : n < 2 ^ k) (h : parityWord k m = parityWord k n) : m = n := by
  induction k generalizing m n with
  | zero => simp only [pow_zero] at hm hn; omega
  | succ k ih =>
    let p : ℕ := 2 ^ k
    have hp : 0 < p := by dsimp [p]; positivity
    have hprefix := congrArg (List.take k) h
    rw [parityWord_prefix _ _ _ (Nat.le_succ k), parityWord_prefix _ _ _ (Nat.le_succ k)]
      at hprefix
    have hres : m % p = n % p := by
      have hw : parityWord k (m % p) = parityWord k (n % p) := by
        simpa only [p, ← parityWord_reduce k m, ← parityWord_reduce k n] using hprefix
      exact ih (Nat.mod_lt m hp) (Nat.mod_lt n hp) hw
    have hbit : parityBit (shortcutCollatz^[k] m) = parityBit (shortcutCollatz^[k] n) := by
      rw [parityWord_append, parityWord_append, hprefix] at h
      have hs : [parityBit (shortcutCollatz^[k] m)] = [parityBit (shortcutCollatz^[k] n)] :=
        (List.append_right_inj (parityWord k n)).mp h
      exact (List.cons.inj hs).1
    have hml : m = m % p ∨ m = m % p + p :=
      residue_lift_children p m (by simpa only [p, pow_succ, Nat.mul_comm] using hm)
    have hnl : n = m % p ∨ n = m % p + p := by
      rw [hres]
      exact residue_lift_children p n (by simpa only [p, pow_succ, Nat.mul_comm] using hn)
    have hne : ∀ b : Bool, b ≠ !b := by intro b; cases b <;> decide
    rcases hml with hml | hml <;> rcases hnl with hnl | hnl
    · exact hml.trans hnl.symm
    · rw [hml, hnl] at hbit
      exact (hne _ (hbit.trans (next_parity_flip k (m % p)))).elim
    · rw [hml, hnl] at hbit
      exact (hne _ (hbit.symm.trans (next_parity_flip k (m % p)))).elim
    · exact hml.trans hnl.symm

theorem parity_eq_iff_modEq (k m n : ℕ) :
    parityWord k m = parityWord k n ↔ m ≡ n [MOD 2 ^ k] := by
  change _ ↔ m % 2 ^ k = n % 2 ^ k
  rw [parityWord_reduce k m, parityWord_reduce k n]
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  exact ⟨parityWord_injective_below k (Nat.mod_lt m hp) (Nat.mod_lt n hp),
    congrArg (parityWord k)⟩

private theorem parityWord_succ_snoc (k n : ℕ) :
    parityWord (k + 1) n = parityWord k n ++ [parityBit (shortcutCollatz^[k] n)] :=
  parityWord_append k 1 n

theorem unique_parity_residue (k : ℕ) (w : ParityWord) (hw : w.length = k) :
    ∃! r, r < 2 ^ k ∧ parityWord k r = w := by
  suffices h : ∃ r, r < 2 ^ k ∧ parityWord k r = w by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, hr, fun n hn => parityWord_injective_below k hn.1 hr.1 (hn.2.trans hr.2.symm)⟩
  induction k generalizing w with
  | zero =>
    have he : w = [] := List.eq_nil_of_length_eq_zero hw
    exact ⟨0, by decide, by rw [he]; rfl⟩
  | succ k ih =>
    have htake : (w.take k).length = k := by
      rw [List.length_take, hw, Nat.min_eq_left (Nat.le_succ k)]
    have hdrop : (w.drop k).length = 1 := by simp [hw]
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop
    have hword : w.take k ++ [b] = w := by
      rw [← hb]
      exact List.take_append_drop k w
    obtain ⟨r, hr, hpar⟩ := ih _ htake
    by_cases hbit : parityBit (shortcutCollatz^[k] r) = b
    · refine ⟨r, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · rw [parityWord_succ_snoc, hpar, hbit, hword]
    · refine ⟨r + 2 ^ k, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · have hother : (!(parityBit (shortcutCollatz^[k] r))) = b := by
          generalize hlast : parityBit (shortcutCollatz^[k] r) = a at hbit ⊢
          cases a <;> cases b <;> simp_all
        rw [parityWord_succ_snoc, next_parity_flip, hother]
        have hl : parityWord k (r + 2 ^ k) = parityWord k r := by
          simpa only [Nat.mul_one] using parityWord_lift k r 1
        rw [hl, hpar, hword]

/-- The length-`k` Boolean words are in bijection with the residues modulo `2^k`. -/
noncomputable def parityResidueEquiv (k : ℕ) :
    Fin (2 ^ k) ≃ {w : ParityWord // w.length = k} := by
  refine Equiv.ofBijective (fun r => ⟨parityWord k r, parityWord_length k r⟩) ⟨?_, ?_⟩
  · intro r s h
    exact Fin.ext (parityWord_injective_below k r.isLt s.isLt (congrArg Subtype.val h))
  · intro w
    obtain ⟨r, hr, _⟩ := unique_parity_residue k w.val w.property
    exact ⟨⟨r, hr.1⟩, Subtype.ext hr.2⟩

/-- The signed affine margin of a word. -/
def margin (w : ParityWord) : ℤ := 2 ^ w.length - 3 ^ oddCount w

theorem descent_iff_affine_inequality (k n : ℕ) :
    shortcutCollatz^[k] n < n ↔
      (affineCorrection (parityWord k n) : ℤ) < margin (parityWord k n) * n := by
  let D : ℤ := 2 ^ k
  let A : ℤ := 3 ^ oddCount (parityWord k n)
  let B : ℤ := affineCorrection (parityWord k n)
  have h : D * (shortcutCollatz^[k] n : ℤ) = A * n + B := by
    dsimp [D, A, B]
    exact_mod_cast iterate_eq_affine_word k n
  have hp : 0 < D := by dsimp [D]; positivity
  rw [margin, parityWord_length]
  change _ ↔ B < (D - A) * n
  constructor
  · intro hn
    have hn' : (shortcutCollatz^[k] n : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hmul := Int.mul_lt_mul_of_pos_left hn' hp
    rw [h] at hmul
    linarith [sub_mul D A (n : ℤ)]
  · intro hmargin
    by_contra! hn
    have hn' : (n : ℤ) ≤ (shortcutCollatz^[k] n : ℤ) := by exact_mod_cast hn
    have hmul := Int.mul_le_mul_of_nonneg_left hn' (Int.le_of_lt hp)
    rw [h] at hmul
    linarith [sub_mul D A (n : ℤ)]

theorem descent_threshold (k n : ℕ) (hpos : 0 < margin (parityWord k n)) :
    shortcutCollatz^[k] n < n ↔
      (affineCorrection (parityWord k n) : ℤ) / margin (parityWord k n) < (n : ℤ) := by
  rw [descent_iff_affine_inequality, Int.ediv_lt_iff_lt_mul hpos, mul_comm (n : ℤ)]

theorem noncontracting_word_no_descent (k n : ℕ) (h : margin (parityWord k n) ≤ 0) :
    n ≤ shortcutCollatz^[k] n := by
  apply le_of_not_gt
  intro hdesc
  have hlt := (descent_iff_affine_inequality k n).mp hdesc
  have hmul := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ (n : ℤ) by positivity)
  have hcorr : (0 : ℤ) ≤ affineCorrection (parityWord k n) := by positivity
  omega

/-- Surviving seeds have avoided strict descent throughout the specified horizon. -/
def Survives (k n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ j ≤ k, n ≤ shortcutCollatz^[j] n

/-- The set of seeds that survive every shortcut prefix through length k. -/
def survivorSet (k : ℕ) : Set ℕ := {n | Survives k n}

theorem survives_mono {i k n : ℕ} (hik : i ≤ k) (hs : Survives k n) : Survives i n :=
  ⟨hs.1, fun j hj => hs.2 j (hj.trans hik)⟩

theorem survivorSet_nested : Antitone survivorSet :=
  fun _ _ h _ hn => survives_mono h hn

theorem survives_iff_all_prefix_inequalities (k n : ℕ) :
    Survives k n ↔ 2 ≤ n ∧ ∀ j ≤ k,
      margin ((parityWord k n).take j) * n ≤
        (affineCorrection ((parityWord k n).take j) : ℤ) := by
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨hn, fun j hj => ?_⟩
    rw [parityWord_prefix j k n hj]
    exact le_of_not_gt (fun h => (not_lt_of_ge (hs j hj))
      ((descent_iff_affine_inequality j n).mpr h))
  · rintro ⟨hn, hs⟩
    refine ⟨hn, fun j hj => le_of_not_gt (fun h => ?_)⟩
    have hmargin := hs j hj
    rw [parityWord_prefix j k n hj] at hmargin
    exact (not_lt_of_ge hmargin) ((descent_iff_affine_inequality j n).mp h)

theorem survives_iff_contracting_thresholds (k n : ℕ) :
    Survives k n ↔ 2 ≤ n ∧ ∀ j ≤ k,
      0 < margin ((parityWord k n).take j) →
        (n : ℤ) ≤ (affineCorrection ((parityWord k n).take j) : ℤ) /
          margin ((parityWord k n).take j) := by
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨hn, fun j hj => ?_⟩
    rw [parityWord_prefix j k n hj]
    intro hpos
    exact le_of_not_gt (fun h => (not_lt_of_ge (hs j hj)) ((descent_threshold j n hpos).mpr h))
  · rintro ⟨hn, hs⟩
    refine ⟨hn, fun j hj => ?_⟩
    by_cases hpos : 0 < margin (parityWord j n)
    · have hbound := hs j hj
      rw [parityWord_prefix j k n hj] at hbound
      exact le_of_not_gt (fun h => (not_lt_of_ge (hbound hpos)) ((descent_threshold j n hpos).mp h))
    · exact noncontracting_word_no_descent j n (le_of_not_gt hpos)

/-- The cutoff of a word, with noncontracting prefixes contributing positive infinity. -/
def survivalUpper (w : ParityWord) : WithTop ℤ :=
  (Finset.range (w.length + 1)).inf fun j =>
    if 0 < margin (w.take j) then
      (((affineCorrection (w.take j) : ℤ) / margin (w.take j)) : WithTop ℤ)
    else ⊤

theorem survivalUpper_eq_top_of_no_contracting (w : ParityWord)
    (h : ∀ j ≤ w.length, ¬ 0 < margin (w.take j)) :
    survivalUpper w = ⊤ := by
  apply top_unique
  unfold survivalUpper
  refine Finset.le_inf fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [ite_eq_right (h j hj'), le_refl]

theorem coe_le_survivalUpper_iff (w : ParityWord) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ survivalUpper w ↔
      ∀ j ≤ w.length, 0 < margin (w.take j) →
        (n : ℤ) ≤ (affineCorrection (w.take j) : ℤ) / margin (w.take j) := by
  unfold survivalUpper
  rw [Finset.le_inf_iff]
  constructor
  · intro h j hj hpos
    have hbound := h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [ite_eq_left hpos] at hbound
    exact WithTop.coe_le_coe.mp hbound
  · intro h j hj
    by_cases hpos : 0 < margin (w.take j)
    · rw [ite_eq_left hpos]
      exact WithTop.coe_le_coe.mpr (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hpos)
    · rw [ite_eq_right hpos]
      exact le_top

/-- The surviving seeds that realize one word form a bounded or unbounded residue interval. -/
theorem survives_in_residue_interval (k n r : ℕ) (w : ParityWord)
    (hw : w.length = k) (hr : parityWord k r = w) :
    (Survives k n ∧ parityWord k n = w) ↔
      n ≡ r [MOD 2 ^ k] ∧ 2 ≤ n ∧ ((n : ℤ) : WithTop ℤ) ≤ survivalUpper w := by
  constructor
  · rintro ⟨hs, hword⟩
    have hb := (survives_iff_contracting_thresholds k n).mp hs
    refine ⟨(parity_eq_iff_modEq k n r).mp (hword.trans hr.symm), hb.1,
      (coe_le_survivalUpper_iff w n).mpr ?_⟩
    intro j hj
    have hprefix := hb.2 j (hj.trans_eq hw)
    rw [hword] at hprefix
    exact hprefix
  · rintro ⟨hmod, hn, hbound⟩
    have hword := ((parity_eq_iff_modEq k n r).mpr hmod).trans hr
    refine ⟨(survives_iff_contracting_thresholds k n).mpr ⟨hn, ?_⟩, hword⟩
    intro j hj
    rw [hword]
    exact (coe_le_survivalUpper_iff w n).mp hbound j (hj.trans_eq hw.symm)

-- The paper's word 10 descends at seed 5.
example : parityWord 2 5 = [true, false] ∧ shortcutCollatz^[2] 5 < 5 := by decide

-- The distinct seed 3 survives two steps and realizes 11.
example : Survives 2 3 ∧ parityWord 2 3 = [true, true] := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

end Papers.manoharan_finite_parity_words_collatz
