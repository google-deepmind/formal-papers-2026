module

/- Source paper attribution (adapted work): Chunqing Liu and Chuyu Liu,
An Eventually Periodic Extension Theorem for Generalized Lyndon Words,
https://hexagonmath.org/2612.05310v1 (CC BY 4.0).
Adapted from the authors’ Apache-2.0 companion proof at 10a22bb62c673ce3c5a1f54615156c952d777ad2.
Released under Apache 2.0 license as described in the file LICENSE. -/

public import PaperLib.Combinatorics.Words.GeneralizedLyndon
import Mathlib.Data.Nat.Find

/-!
# The Burcroff–Winsor extension conjecture

Among the nontrivial rotations, choose one with a longest common prefix with the
original word. Repeat the suffix starting at that rotation. Up through every position
needed to compare with a rotation, the resulting word agrees with the periodic word.
-/

namespace Papers.liu_liu_lyndon_extension

open InfiniteWord

variable {α : Type*}

/-- Read the first difference of a finite rotation in the periodic word. -/
private lemma rotationWitness {ord : ℕ → LinearOrder α} {w : List α}
    (hw : List.IsGenLyndon ord w) {i : ℕ} (hi : 0 < i) (him : i < w.length) :
    ∃ ℓ < w.length,
      (∀ t < ℓ, w.periodicWord hw.ne_nil t = w.periodicWord hw.ne_nil (i + t)) ∧
      List.posLt ord ℓ (w.periodicWord hw.ne_nil ℓ) (w.periodicWord hw.ne_nil (i + ℓ)) := by
  obtain ⟨ℓ, hℓ, hr, heq, hlt⟩ :=
    (List.genLexLt_iff_exists_index_of_length_eq (w.length_rotate i).symm).mp
      (hw.lt_rotate hi him)
  have rot (t : ℕ) (ht : t < (w.rotate i).length) :
      w.periodicWord hw.ne_nil (i + t) = (w.rotate i)[t] := by
    rw [Nat.add_comm, ← List.periodicWord_rotate, List.periodicWord_of_lt _ _ ht]
  refine ⟨ℓ, hℓ, ?_, ?_⟩
  · intro t ht
    rw [List.periodicWord_of_lt _ _ (ht.trans hℓ), rot t (ht.trans hr)]
    have ht' : t < (w.take ℓ).length := by simp [ht, ht.trans hℓ]
    simpa only [List.getElem_take] using List.getElem_of_eq heq ht'
  · rw [List.periodicWord_of_lt _ _ hℓ, rot ℓ hr]
    exact hlt

/-- The prefix is unchanged and the suffix at index `j` is repeated forever. -/
public def tailWord (U : ℕ → α) (m j n : ℕ) : α :=
  if n < j then U n else U (j + (n - j) % (m - j))

private lemma tail_spec (U : ℕ → α) {m j : ℕ} (hj : j < m) :
    (∀ n < m, tailWord U m j n = U n) ∧
      ∀ t, tailWord U m j (m + t) = tailWord U m j (j + t) := by
  constructor
  · intro n hn
    unfold tailWord
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_of_le (by omega)]
  · intro t
    unfold tailWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show m + t - j = t + (m - j) by omega,
      Nat.add_mod_right, Nat.add_sub_cancel_left]

/-- The overlap may be longer than one copy of the repeated suffix. -/
private lemma shadow {U x : ℕ → α} {m j L : ℕ} (hj : j < m)
    (hU : ∀ t, U (m + t) = U t) (hoverlap : ∀ t < L, U t = U (j + t))
    (hcopy : ∀ n < m, x n = U n) (hperiod : ∀ t, x (m + t) = x (j + t)) :
    ∀ n < m + L, x n = U n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n < m
    · exact hcopy n h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    calc
      x (m + t) = x (j + t) := hperiod t
      _ = U (j + t) := ih (j + t) (by omega) (by omega)
      _ = U t := (hoverlap t (by omega)).symm
      _ = U (m + t) := (hU t).symm

/-- The cut attains the greatest prefix agreement among all proper rotations.
The length cap makes the definition meaningful even for words with an identical rotation.
For a generalized Lyndon input every first difference occurs strictly before `m`. -/
public def IsMaxCut (U : ℕ → α) (m j L : ℕ) : Prop :=
  0 < j ∧ j < m ∧ L ≤ m ∧ (∀ t < L, U t = U (j + t)) ∧
    ∀ i, 0 < i → i < m → ∀ l ≤ m, (∀ t < l, U t = U (i + t)) → l ≤ L

/-- A maximal cut exists without choosing an order on letters. -/
public theorem exists_maxCut (U : ℕ → α) {m : ℕ} (hm : 2 ≤ m) :
    ∃ j L, IsMaxCut U m j L := by
  classical
  let P := fun l : ℕ ↦ ∃ i, 0 < i ∧ i < m ∧ ∀ t < l, U t = U (i + t)
  have hzero : P 0 := ⟨1, by omega, by omega, by simp⟩
  let L := Nat.findGreatest P m
  have hL : P L := Nat.findGreatest_spec (Nat.zero_le _) hzero
  obtain ⟨j, hj₀, hj, hoverlap⟩ := hL
  exact ⟨j, L, hj₀, hj, Nat.findGreatest_le _, hoverlap, fun i hi him l hl hp ↦
    Nat.le_findGreatest (P := P) hl ⟨i, hi, him, hp⟩⟩

/-- An agreement followed by a strict first difference at an index at most `L`. -/
public def WinsBy (ord : ℕ → LinearOrder α) (x : ℕ → α) (k L : ℕ) : Prop :=
  ∃ l ≤ L, (∀ t < l, x t = x (k + t)) ∧ List.posLt ord l (x l) (x (k + l))

private theorem wins_lex {ord : ℕ → LinearOrder α} {x : ℕ → α} {k L : ℕ}
    (h : WinsBy ord x k L) : InfGenLexLt ord x (fun t ↦ x (k + t)) := by
  obtain ⟨l, _, hp, hlt⟩ := h
  refine infGenLexLt_iff.mpr ⟨l, ?_, hlt⟩
  refine List.ext_getElem (by simp) ?_
  intro t ht _
  rw [List.length_infPrefix] at ht
  simpa only [List.getElem_infPrefix] using hp t ht

/-- Theorem 1, including preservation of every original first difference and periodicity.
The cut is universally quantified, and the infinite word is the prescribed explicit one. -/
public theorem extension_at_every_maxCut {ord : ℕ → LinearOrder α} {w : List α}
    (hw : List.IsGenLyndon ord w) {j L : ℕ}
    (hc : IsMaxCut (w.periodicWord hw.ne_nil) w.length j L) :
    let x := tailWord (w.periodicWord hw.ne_nil) w.length j
    IsInfGenLyndon ord x ∧ List.infPrefix x w.length = w ∧
    (∀ t, x (w.length + t) = x (j + t)) ∧
    (∀ n < w.length + L, x n = w.periodicWord hw.ne_nil n) ∧
    ∀ k, 0 < k → WinsBy ord x k L := by
  dsimp only
  let U := w.periodicWord hw.ne_nil
  let x := tailWord U w.length j
  obtain ⟨hj₀, hj, _, hoverlap, hmax⟩ := hc
  obtain ⟨hcopy, hperiod⟩ := tail_spec U hj
  have hU (t : ℕ) : U (w.length + t) = U t := by
    rw [Nat.add_comm]
    exact List.periodicWord_add_length w hw.ne_nil t
  have hagree := shadow hj hU hoverlap hcopy hperiod
  have hshort (i : ℕ) (hi : 0 < i) (him : i < w.length) : WinsBy ord x i L := by
    obtain ⟨l, hl, hp, hwins⟩ := rotationWitness hw hi him
    have hlL := hmax i hi him l hl.le hp
    refine ⟨l, hlL, ?_, ?_⟩
    · intro t ht
      exact (hagree t (by omega)).trans ((hp t ht).trans (hagree (i + t) (by omega)).symm)
    · change List.posLt ord l (tailWord U w.length j l) (tailWord U w.length j (i + l))
      rw [hagree l (by omega), hagree (i + l) (by omega)]
      exact hwins
  have hall (k : ℕ) : 0 < k → WinsBy ord x k L := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases h : k < w.length
      · exact hshort k hk h
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      obtain ⟨l, hl, hp, hwins⟩ := ih (j + s) (by omega) (by omega)
      have hh (t : ℕ) : x (w.length + s + t) = x (j + s + t) := by
        change tailWord U w.length j _ = tailWord U w.length j _
        simpa only [Nat.add_assoc] using hperiod (s + t)
      exact ⟨l, hl, fun t ht ↦ (hp t ht).trans (hh t).symm, by rw [hh l]; exact hwins⟩
  refine ⟨isInfGenLyndon_iff.mpr (fun k hk ↦ wins_lex (hall k hk)), ?_, hperiod, hagree, hall⟩
  refine List.ext_getElem (List.length_infPrefix _ _) ?_
  intro n _ hn
  rw [List.getElem_infPrefix, hcopy n hn]
  exact List.periodicWord_of_lt w hw.ne_nil hn

/-- Corollary 2: the original universe-polymorphic PaperLib proposition. -/
public theorem extension.{u} : InfiniteWord.BurcroffWinsorConjecture.{u} := by
  apply burcroffWinsorConjecture_iff.mpr
  intro α ord w hw hm
  obtain ⟨j, L, hc⟩ := exists_maxCut (w.periodicWord hw.ne_nil) hm
  obtain ⟨hx, hp, _⟩ := extension_at_every_maxCut hw hc
  exact ⟨_, hx, hp⟩

/-- The same fixed tail works for every order family for which the input is Lyndon.
Neither its definition nor the maximizing-cut criterion mentions an order family. -/
public theorem order_uniform_extension {w : List α} (hn : w ≠ []) {j L : ℕ}
    (hc : IsMaxCut (w.periodicWord hn) w.length j L) :
    ∀ ord : ℕ → LinearOrder α, List.IsGenLyndon ord w →
      IsInfGenLyndon ord (tailWord (w.periodicWord hn) w.length j) :=
  fun _ hw ↦ (extension_at_every_maxCut hw hc).1


/-- Two permuted lists agreeing on all but their last position agree everywhere. -/
private lemma eq_of_take_pred_perm {a b : List α} (hp : a.Perm b)
    (ht : a.take (a.length - 1) = b.take (a.length - 1)) : a = b := by
  induction a generalizing b with
  | nil =>
    exact (List.length_eq_zero_iff.mp hp.length_eq.symm).symm
  | cons x xs ih =>
    cases xs with
    | nil => exact hp.singleton_eq
    | cons z zs =>
      cases b with
      | nil => simp at hp
      | cons y ys =>
        have hh : x = y ∧ (z :: zs).take zs.length = ys.take zs.length := by
          simpa using ht
        obtain ⟨rfl, h'⟩ := hh
        exact congrArg (List.cons x) (ih hp.cons_inv (by simpa using h'))

/-- The two rotations cannot agree at all of the first `m-1` positions. -/
public theorem maxCut_le_length_sub_two {ord : ℕ → LinearOrder α} {w : List α}
    (hw : List.IsGenLyndon ord w) {j L : ℕ}
    (hc : IsMaxCut (w.periodicWord hw.ne_nil) w.length j L) :
    L ≤ w.length - 2 := by
  obtain ⟨hj₀, hj, _, hoverlap, _⟩ := hc
  by_contra h
  have heq : w.take (w.length - 1) = (w.rotate j).take (w.length - 1) := by
    apply List.ext_getElem (by simp)
    intro n hn hn'
    have hn₀ : n < w.length - 1 := lt_of_lt_of_le hn (by simp [List.length_take])
    have hn₁ : n < w.length := by omega
    have hnr : n < (w.rotate j).length := by simpa using hn₁
    have hr (t : ℕ) (ht : t < (w.rotate j).length) :
        w.periodicWord hw.ne_nil (j + t) = (w.rotate j)[t] := by
      rw [Nat.add_comm, ← List.periodicWord_rotate, List.periodicWord_of_lt _ _ ht]
    have hsame := hoverlap n (by omega)
    rw [List.periodicWord_of_lt w hw.ne_nil hn₁, hr n hnr] at hsame
    simpa only [List.getElem_take] using hsame
  have e := eq_of_take_pred_perm (List.rotate_perm w j).symm heq
  have bad := hw.lt_rotate hj₀ hj
  rw [← e] at bad
  exact List.genLexLt_irrefl ord w bad

/-- Section 3, sharp uniform index bound for comparisons of the concrete word. -/
public theorem every_shift_wins_by_length_sub_two {ord : ℕ → LinearOrder α} {w : List α}
    (hw : List.IsGenLyndon ord w) {j L : ℕ}
    (hc : IsMaxCut (w.periodicWord hw.ne_nil) w.length j L) {k : ℕ} (hk : 0 < k) :
    WinsBy ord (tailWord (w.periodicWord hw.ne_nil) w.length j) k (w.length - 2) := by
  obtain ⟨l, hl, hp, hs⟩ := (extension_at_every_maxCut hw hc).2.2.2.2 k hk
  exact ⟨l, hl.trans (maxCut_le_length_sub_two hw hc), hp, hs⟩

/-- Both the input class and a proper maximizing rotation can be inhabited. -/
public theorem nonvacuous_binary :
    ∃ (w : List (Fin 2)) (ord : ℕ → LinearOrder (Fin 2)), 2 ≤ w.length ∧
      List.IsGenLyndon ord w := by
  refine ⟨[0, 1], List.stdLexOrder, by decide, ?_⟩
  decide

end Papers.liu_liu_lyndon_extension
