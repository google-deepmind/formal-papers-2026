/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAG.Algorithm
public import Papers.arxiv_2608_30945.DAGProgram.Layout

import Mathlib.Data.List.GetD

/-!
# Pure specifications for non-terminal in-degrees and reverse CSR offsets

This file defines the prefix functions (`inDegEdges`, `inNbrEdges`, `inDegPrefix`, `inNbrPrefix`)
matching `nonTerminalInDegrees` and `nonTerminalInNeighbors` from
`Papers.arxiv_2608_30945.DAG.Algorithm`, together with the reverse CSR degree and offset functions
`revDegOf` and `revOffset`, and proves their length, monotonicity, and `revOffset n ≤ m` bounds.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

/-! ### Prefix definitions and basic equations -/

/-- One vertex step of `nonTerminalInDegrees` on edge list `es`. -/
@[expose] def inDegEdges (n : ℕ) (ts es acc : List ℕ) : List ℕ :=
  es.foldl (fun a w => if w < n ∧ !(ts.contains w) then a.set w (a.getD w 0 + 1) else a) acc

/-- One vertex step of `nonTerminalInNeighbors` on edge list `es` leaving `u`. -/
@[expose] def inNbrEdges (n u : ℕ) (es : List ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  es.foldl (fun a v => if v < n then a.set v (u :: a.getD v []) else a) acc

/-- Prefix of `nonTerminalInDegrees` after processing vertices `0, …, u - 1`. -/
@[expose] def inDegPrefix (adj : List (List ℕ)) (ts : List ℕ) (u : ℕ) : List ℕ :=
  (List.range u).foldl (fun acc x =>
    if ts.contains x then acc else inDegEdges adj.length ts (adj.getD x []) acc)
    (List.replicate adj.length 0)

/-- Prefix of `nonTerminalInNeighbors` after processing vertices `0, …, u - 1`. -/
@[expose] def inNbrPrefix (adj : List (List ℕ)) (ts : List ℕ) (u : ℕ) : List (List ℕ) :=
  (List.range u).foldl (fun acc x =>
    if ts.contains x then acc else inNbrEdges adj.length x (adj.getD x []) acc)
    (List.replicate adj.length [])

/-- Non-terminal in-degree of vertex `v` (counting edges from non-terminals with multiplicity). -/
@[expose] def revDegOf (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : ℕ :=
  ((nonTerminalInNeighbors adj ts).getD v []).length

/-- Reverse CSR offset of vertex `v`: sum of `revDegOf adj ts` over `0, …, v - 1`. -/
@[expose] def revOffset (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : ℕ :=
  ((List.range v).map (revDegOf adj ts)).sum

/-- Unfolding `inDegEdges` on `w :: es`. -/
theorem inDegEdges_cons (n : ℕ) (ts : List ℕ) (w : ℕ) (es acc : List ℕ) :
    inDegEdges n ts (w :: es) acc =
      inDegEdges n ts es (if w < n ∧ !(ts.contains w) then acc.set w (acc.getD w 0 + 1) else acc) :=
  rfl

/-- Unfolding `inNbrEdges` on `v :: es`. -/
theorem inNbrEdges_cons (n u v : ℕ) (es : List ℕ) (acc : List (List ℕ)) :
    inNbrEdges n u (v :: es) acc =
      inNbrEdges n u es (if v < n then acc.set v (u :: acc.getD v []) else acc) :=
  rfl

/-- `inDegPrefix adj ts adj.length = nonTerminalInDegrees adj ts`. -/
theorem inDegPrefix_length_eq (adj : List (List ℕ)) (ts : List ℕ) :
    inDegPrefix adj ts adj.length = nonTerminalInDegrees adj ts := rfl

/-- `inNbrPrefix adj ts adj.length = nonTerminalInNeighbors adj ts`. -/
theorem inNbrPrefix_length_eq (adj : List (List ℕ)) (ts : List ℕ) :
    inNbrPrefix adj ts adj.length = nonTerminalInNeighbors adj ts := rfl

/-- `revOffset adj ts 0 = 0`. -/
theorem revOffset_zero (adj : List (List ℕ)) (ts : List ℕ) : revOffset adj ts 0 = 0 := by
  simp only [revOffset, List.range_zero, List.map_nil, List.sum_nil]

/-- `revOffset adj ts (v + 1) = revOffset adj ts v + revDegOf adj ts v`. -/
theorem revOffset_succ (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    revOffset adj ts (v + 1) = revOffset adj ts v + revDegOf adj ts v := by
  simp only [revOffset, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- `revOffset` is monotone. -/
theorem revOffset_mono (adj : List (List ℕ)) (ts : List ℕ) {u v : ℕ} (huv : u ≤ v) :
    revOffset adj ts u ≤ revOffset adj ts v := by
  induction huv with
  | refl => exact le_rfl
  | @step b _ ih => rw [revOffset_succ]; omega

/-- Helper for `List.getD` on `List.set` at index `w < l.length`. -/
theorem getD_set_eq {α : Type*} (l : List α) {v w : ℕ} (hv : v < l.length)
    (hw : w < l.length) (val d : α) :
    (l.set v val).getD w d = if w = v then val else l.getD w d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hw),
    Option.getD_some]
  by_cases h : w = v
  · subst h
    simp only [List.getElem_set_self, ↓reduceIte]
  · simp only [List.getElem_set_ne (Ne.symm h), h, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]

/-! ### Length, sum, and dominance lemmas -/

/-- Length preservation for `inDegEdges`. -/
theorem length_inDegEdges (n : ℕ) (ts es acc : List ℕ) :
    (inDegEdges n ts es acc).length = acc.length := by
  induction es generalizing acc with
  | nil => rfl
  | cons w es ih =>
    rw [inDegEdges_cons]
    split_ifs
    · exact (ih _).trans (List.length_set ..)
    · exact ih acc

/-- Length preservation for `inNbrEdges`. -/
theorem length_inNbrEdges (n u : ℕ) (es : List ℕ) (acc : List (List ℕ)) :
    (inNbrEdges n u es acc).length = acc.length := by
  induction es generalizing acc with
  | nil => rfl
  | cons v es ih =>
    rw [inNbrEdges_cons]
    split_ifs
    · exact (ih _).trans (List.length_set ..)
    · exact ih acc

/-- Length of `inDegPrefix` is `adj.length`. -/
theorem length_inDegPrefix (adj : List (List ℕ)) (ts : List ℕ) (u : ℕ) :
    (inDegPrefix adj ts u).length = adj.length := by
  induction u with
  | zero => simp only [inDegPrefix, List.range_zero, List.foldl_nil, List.length_replicate]
  | succ u ih =>
    simp only [inDegPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · exact ih
    · exact (length_inDegEdges ..).trans ih

/-- Length of `inNbrPrefix` is `adj.length`. -/
theorem length_inNbrPrefix (adj : List (List ℕ)) (ts : List ℕ) (u : ℕ) :
    (inNbrPrefix adj ts u).length = adj.length := by
  induction u with
  | zero => simp only [inNbrPrefix, List.range_zero, List.foldl_nil, List.length_replicate]
  | succ u ih =>
    simp only [inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · exact ih
    · exact (length_inNbrEdges ..).trans ih

/-- Setting one bucket of a list of lists to a list of length `l + 1` increases the total length
by `1`. -/
private theorem sum_length_set_cons (acc : List (List ℕ)) {v u : ℕ} (hv : v < acc.length) :
    ((acc.set v (u :: acc.getD v [])).map List.length).sum = (acc.map List.length).sum + 1 := by
  have hget : acc.getD v [] = acc[v] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  rw [hget, List.map_set, List.length_cons]
  have hlen : v < (acc.map List.length).length := by simp only [List.length_map]; exact hv
  have hsplit : acc.map List.length =
      (acc.map List.length).take v ++ acc[v].length :: (acc.map List.length).drop (v + 1) := by
    conv_lhs => rw [← List.take_append_drop v (acc.map List.length)]
    rw [List.drop_eq_getElem_cons hlen, List.getElem_map]
  rw [List.set_eq_take_cons_drop _ hlen]
  conv_rhs => rw [hsplit]
  simp only [List.sum_append, List.sum_cons]
  omega

/-- Total length of `inNbrEdges` lists increases by at most `es.length`. -/
private theorem sum_length_inNbrEdges_le (n u : ℕ) (es : List ℕ) (acc : List (List ℕ))
    (hlen : acc.length = n) :
    ((inNbrEdges n u es acc).map List.length).sum ≤ (acc.map List.length).sum + es.length := by
  induction es generalizing acc with
  | nil => simp only [inNbrEdges, List.foldl_nil, List.length_nil, Nat.add_zero]; exact le_rfl
  | cons v es ih =>
    rw [inNbrEdges_cons, List.length_cons]
    split_ifs with hv
    · have h1 := ih (acc.set v (u :: acc.getD v [])) (by rw [List.length_set, hlen])
      rw [sum_length_set_cons acc (hlen.symm ▸ hv)] at h1
      omega
    · have h1 := ih acc hlen
      omega

/-- Sum of `revDegOf` over `0 .. n - 1` is at most `(adj.map List.length).sum`. -/
theorem revOffset_n_le_m (adj : List (List ℕ)) (ts : List ℕ) :
    revOffset adj ts adj.length ≤ (adj.map List.length).sum := by
  have hsum_eq : ∀ (l : List (List ℕ)),
      ((List.range l.length).map fun v => (l.getD v []).length).sum = (l.map List.length).sum := by
    intro l
    have hmap : (List.range l.length).map (fun v => (l.getD v []).length) = l.map List.length := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun j hj _ => ?_
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hmap]
  have hlen : (nonTerminalInNeighbors adj ts).length = adj.length :=
    length_inNbrPrefix adj ts adj.length
  have hrev_eq : revOffset adj ts adj.length =
      ((nonTerminalInNeighbors adj ts).map List.length).sum := by
    rw [← hsum_eq, hlen]; rfl
  rw [hrev_eq, ← inNbrPrefix_length_eq, ← fwdOffset_length adj]
  suffices h : ∀ u ≤ adj.length,
      ((inNbrPrefix adj ts u).map List.length).sum ≤ fwdOffset adj u from h adj.length le_rfl
  intro u hu
  induction u with
  | zero =>
    simp only [inNbrPrefix, List.range_zero, List.foldl_nil, List.map_replicate, List.length_nil,
      List.sum_replicate, smul_eq_mul, mul_zero, Nat.zero_le]
  | succ u ih =>
    have hu' : u < adj.length := by omega
    rw [fwdOffset_succ hu']
    simp only [inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · have hget : adj.getD u [] = adj[u] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some]
      rw [hget]
      exact (sum_length_inNbrEdges_le adj.length u adj[u] _ (length_inNbrPrefix adj ts u)).trans
        (Nat.add_le_add_right (ih (by omega)) _)

/-- `inNbrEdges` only grows each bucket's length. -/
theorem length_getD_inNbrEdges_le (n u : ℕ) (es : List ℕ) (acc : List (List ℕ))
    (hlen : acc.length = n) (w : ℕ) :
    (acc.getD w []).length ≤ ((inNbrEdges n u es acc).getD w []).length := by
  induction es generalizing acc with
  | nil => exact le_rfl
  | cons v es ih =>
    rw [inNbrEdges_cons]
    split_ifs with hv
    · have h1 : (acc.getD w []).length ≤ ((acc.set v (u :: acc.getD v [])).getD w []).length := by
        by_cases hw : w < n
        · rw [getD_set_eq acc (by omega) (by omega)]
          split_ifs with hwv
          · subst hwv; simp only [List.length_cons]; omega
          · exact le_rfl
        · rw [List.getD_eq_default _ _ (by omega),
            List.getD_eq_default _ _ (by rw [List.length_set]; omega)]
      exact h1.trans (ih _ (by rw [List.length_set, hlen]))
    · exact ih acc hlen

/-- Monotonicity of `inNbrPrefix` bucket lengths in the prefix `u`. -/
theorem length_getD_inNbrPrefix_mono (adj : List (List ℕ)) (ts : List ℕ) {u₁ u₂ : ℕ}
    (h : u₁ ≤ u₂) (w : ℕ) :
    ((inNbrPrefix adj ts u₁).getD w []).length ≤ ((inNbrPrefix adj ts u₂).getD w []).length := by
  induction h with
  | refl => exact le_rfl
  | @step b _ ih =>
    simp only [inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · exact ih
    · exact ih.trans (length_getD_inNbrEdges_le adj.length b _ _ (length_inNbrPrefix adj ts b) w)

/-- Pointwise dominance: `inDeg` is at most `inNbr` length along `inDegEdges`/`inNbrEdges`. -/
theorem inDegEdges_le_inNbrEdges (n u : ℕ) (ts es : List ℕ)
    (dAcc : List ℕ) (nAcc : List (List ℕ)) (hd : dAcc.length = n) (hn : nAcc.length = n)
    (hle : ∀ v, v < n → dAcc.getD v 0 ≤ (nAcc.getD v []).length) :
    ∀ v, v < n →
      (inDegEdges n ts es dAcc).getD v 0 ≤ ((inNbrEdges n u es nAcc).getD v []).length := by
  induction es generalizing dAcc nAcc with
  | nil => exact hle
  | cons w es ih =>
    rw [inDegEdges_cons, inNbrEdges_cons]
    by_cases hw : w < n
    · simp only [hw, true_and, ↓reduceIte]
      split_ifs with hwt
      · refine ih _ _ (by rw [List.length_set, hd]) (by rw [List.length_set, hn]) fun v hv => ?_
        rw [getD_set_eq dAcc (by omega) (by omega), getD_set_eq nAcc (by omega) (by omega)]
        split_ifs with hvw
        · subst hvw; simp only [List.length_cons]; exact Nat.add_le_add_right (hle v hv) 1
        · exact hle v hv
      · refine ih _ _ hd (by rw [List.length_set, hn]) fun v hv => ?_
        rw [getD_set_eq nAcc (by omega) (by omega)]
        split_ifs with hvw
        · subst hvw; simp only [List.length_cons]; exact (hle v hv).trans (Nat.le_succ _)
        · exact hle v hv
    · simp only [hw, false_and, ↓reduceIte]
      exact ih dAcc nAcc hd hn hle

/-- Every entry of `inDegPrefix` is bounded by the corresponding `inNbrPrefix` length. -/
theorem inDegPrefix_le_inNbrPrefix (adj : List (List ℕ)) (ts : List ℕ) (u : ℕ) :
    ∀ v, v < adj.length →
      (inDegPrefix adj ts u).getD v 0 ≤ ((inNbrPrefix adj ts u).getD v []).length := by
  induction u with
  | zero =>
    intro v hv
    simp only [inDegPrefix, inNbrPrefix, List.range_zero, List.foldl_nil,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some,
      List.length_nil, le_rfl]
  | succ u ih =>
    simp only [inDegPrefix, inNbrPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    split_ifs
    · exact ih
    · exact inDegEdges_le_inNbrEdges adj.length u ts _ _ _ (length_inDegPrefix adj ts u)
        (length_inNbrPrefix adj ts u) ih

/-- Every `revDegOf adj ts v` is bounded by `revOffset adj ts adj.length`. -/
theorem revDegOf_le_revOffset_n (adj : List (List ℕ)) (ts : List ℕ) {v : ℕ}
    (hv : v < adj.length) : revDegOf adj ts v ≤ revOffset adj ts adj.length := by
  have h1 := revOffset_succ adj ts v
  have h2 := revOffset_mono adj ts (by omega : v + 1 ≤ adj.length)
  omega

end Papers.arxiv_2608_30945.DAGProgram

end
