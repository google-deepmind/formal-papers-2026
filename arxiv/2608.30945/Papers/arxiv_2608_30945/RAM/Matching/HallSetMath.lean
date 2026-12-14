/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.RAM.Matching.NetworkMath
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Pure lemmas for the Hall-deficient set routine (`hallDeficientSetWith`)

Supports `RAM/Matching/HallSet.lean` with:

* Structural properties of `S.nonterminals` under `Weighted.StateWellFormed S`.
* `terminals_length_le_edgeCount_of_all_pred`: when every terminal in `S.terminals` has a
  neighbouring pre-terminal in `S.nonterminals`, `S.terminals.length ≤ edgeCount S.adj`, so
  `S.terminals.length = min S.terminals.length (edgeCount S.adj)`.
* Characterization of `hallShrink` (one round of `hallDeficientSetWith`) in terms of `eraseIdx`
  and early-exit stability (`hallShrink_fixed_iterate`).
* `matchingFlowSize_of_hallCall`: produces `MatchingFlowSize` for every matching flow call made
  during `hallDeficientSetWith`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Matching

open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Non-terminal bounds under `StateWellFormed` -/

/-- `S.nonterminals` is duplicate-free for any well-formed state `S`. -/
theorem nonterminals_nodup {S : Algorithm.GLWState} (hwf : StateWellFormed S) :
    S.nonterminals.Nodup :=
  hwf.alive_nodup.filter _

/-- Every vertex in `S.nonterminals` is `< S.adj.length`. -/
theorem nonterminals_lt {S : Algorithm.GLWState} (hwf : StateWellFormed S) :
    ∀ p ∈ S.nonterminals, p < S.adj.length := fun p hp =>
  hwf.alive_lt p (List.mem_filter.mp hp).left

/-- `S.nonterminals.length ≤ S.adj.length`. -/
theorem nonterminals_length_le {S : Algorithm.GLWState} (hwf : StateWellFormed S) :
    S.nonterminals.length ≤ S.adj.length :=
  length_le_of_nodup_lt (nonterminals_nodup hwf) (nonterminals_lt hwf)

/-- The total out-degree of `S.nonterminals` is at most `edgeCount S.adj`. -/
theorem psDegSum_nonterminals_le {S : Algorithm.GLWState} (hwf : StateWellFormed S) :
    psDegSum S.adj S.nonterminals ≤ edgeCount S.adj :=
  psDegSum_le_edgeCount (nonterminals_nodup hwf) (nonterminals_lt hwf)

/-- When every terminal in `S.terminals` has a neighbouring pre-terminal in `S.nonterminals`,
every terminal appears in `S.adj.flatten`, so `S.terminals.length ≤ edgeCount S.adj`. -/
theorem terminals_length_le_edgeCount_of_all_pred {S : Algorithm.GLWState}
    (hwf : StateWellFormed S)
    (hall : ∀ t ∈ S.terminals, ∃ p ∈ S.nonterminals, t ∈ S.adj.getD p []) :
    S.terminals.length ≤ edgeCount S.adj := by
  have hsub : S.terminals.toFinset ⊆ S.adj.flatten.toFinset := by
    intro t ht
    obtain ⟨p, hp, htp⟩ := hall t (List.mem_toFinset.mp ht)
    have hp_lt : p < S.adj.length := nonterminals_lt hwf p hp
    have hgetD : S.adj.getD p [] = S.adj[p] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
    rw [hgetD] at htp
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨S.adj[p], List.getElem_mem hp_lt, htp⟩)
  calc S.terminals.length
      = S.terminals.toFinset.card := (List.toFinset_card_of_nodup hwf.terminals_nodup).symm
    _ ≤ S.adj.flatten.toFinset.card := Finset.card_le_card hsub
    _ ≤ S.adj.flatten.length := List.toFinset_card_le _
    _ = Algorithm.numEdges S.adj := length_flatten_eq_numEdges S.adj
    _ = edgeCount S.adj := numEdges_eq_edgeCount S.adj

/-! ## `hallShrink` characterization of `hallDeficientSetWith` -/

/-- One shrinking round of `Algorithm.GLWState.hallDeficientSetWith`. -/
@[expose] def hallShrink (S : Algorithm.GLWState) (M : Algorithm.MatchingOracle)
    (D : List ℕ) : List ℕ :=
  match D.find? (fun t => (M S.adj S.nonterminals (D.erase t)).isNone) with
  | some t => D.erase t
  | none => D

/-- Singleton case of `hallDeficientSetWith`. -/
theorem hallDeficientSetWith_of_some {S : Algorithm.GLWState} {M : Algorithm.MatchingOracle}
    {t : ℕ}
    (hfind : S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) =
      some t) :
    S.hallDeficientSetWith M = [t] := by
  unfold Algorithm.GLWState.hallDeficientSetWith
  dsimp only
  rw [hfind]

/-- Non-singleton case of `hallDeficientSetWith`: reduces to iterating `hallShrink` `k` times. -/
theorem hallDeficientSetWith_of_none {S : Algorithm.GLWState} {M : Algorithm.MatchingOracle}
    (hfind : S.terminals.find? (fun u => S.nonterminals.all fun p => u ∉ S.adj.getD p []) =
      none) :
    S.hallDeficientSetWith M = (hallShrink S M)^[S.terminals.length] S.terminals := by
  unfold Algorithm.GLWState.hallDeficientSetWith hallShrink
  dsimp only
  rw [hfind]
  rfl

/-- Fixed points of `hallShrink` are preserved by any number of iterations. -/
theorem hallShrink_fixed_iterate (S : Algorithm.GLWState) (M : Algorithm.MatchingOracle)
    {D : List ℕ} (hfix : hallShrink S M D = D) (r : ℕ) :
    (hallShrink S M)^[r] D = D := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, hfix, ih]

/-- For a duplicate-free list `D` and index `i < D.length`, `D.eraseIdx i = D.erase D[i]`. -/
theorem eraseIdx_eq_erase_getElem {D : List ℕ} (hnd : D.Nodup) {i : ℕ} (hi : i < D.length) :
    D.eraseIdx i = D.erase D[i] := by
  induction D generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a rest ih =>
    obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      simp only [List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero, List.erase_cons_head]
    | succ i' =>
      have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
      have hne : rest[i'] ≠ a := fun h => ha_not (h ▸ List.getElem_mem hi')
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.erase_cons,
        beq_eq_false_iff_ne.mpr hne.symm, Bool.false_eq_true, ↓reduceIte, ih hrest hi']

/-- Elements of `D.eraseIdx i` are `D.take i ++ D.drop (i + 1)`. -/
theorem eraseIdx_eq_take_append_drop {D : List ℕ} {i : ℕ} (hi : i < D.length) :
    D.eraseIdx i = D.take i ++ D.drop (i + 1) := by
  induction D generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.eraseIdx_zero, List.tail_cons, List.take_zero, List.nil_append,
        List.drop_succ_cons, List.drop_zero]
    | succ i' =>
      have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
      simp only [List.eraseIdx_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append, ih hi']

/-- Reading the `j`-th element of `D.eraseIdx i` shifts indices `≥ i` by `+1`. -/
theorem getElem_eraseIdx {D : List ℕ} {i j : ℕ} (hi : i < D.length)
    (hj : j < (D.eraseIdx i).length) :
    (D.eraseIdx i)[j] = if j < i then D[j]'(by rw [List.length_eraseIdx_of_lt hi] at hj; omega)
      else D[j + 1]'(by rw [List.length_eraseIdx_of_lt hi] at hj; omega) := by
  have hlen : (D.eraseIdx i).length = D.length - 1 := List.length_eraseIdx_of_lt hi
  have htake : (D.take i).length = i := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have heq : (D.eraseIdx i)[j] = (D.take i ++ D.drop (i + 1))[j]'(by
      rw [← eraseIdx_eq_take_append_drop hi]; exact hj) := by
    congr 1; exact eraseIdx_eq_take_append_drop hi
  rw [heq]
  by_cases hji : j < i
  · rw [ite_eq_left hji, List.getElem_append_left (by omega), List.getElem_take]
  · rw [ite_eq_right hji, List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

/-- If `i` is the first index in duplicate-free `D` for which `M` returns `none` on
`D.eraseIdx i`, then `hallShrink S M D = D.eraseIdx i`. -/
theorem hallShrink_eq_eraseIdx_of_first_none {S : Algorithm.GLWState}
    {M : Algorithm.MatchingOracle} {D : List ℕ} (hnd : D.Nodup) {i : ℕ} (hi : i < D.length)
    (hprev : ∀ j < i, (M S.adj S.nonterminals (D.eraseIdx j)).isSome = true)
    (hcur : (M S.adj S.nonterminals (D.eraseIdx i)).isNone = true) :
    hallShrink S M D = D.eraseIdx i := by
  have hfind : D.find? (fun t => (M S.adj S.nonterminals (D.erase t)).isNone) = some D[i] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by rw [← eraseIdx_eq_erase_getElem hnd hi]; exact hcur, i, hi, rfl, fun j hj => ?_⟩
    have hj_lt : j < D.length := by omega
    rw [← eraseIdx_eq_erase_getElem hnd hj_lt]
    have hs := hprev j hj
    cases hM : M S.adj S.nonterminals (D.eraseIdx j) with
    | none => rw [hM] at hs; simp only [Option.isSome_none, Bool.false_eq_true] at hs
    | some _ => simp only [Option.isNone_some, Bool.not_false]
  unfold hallShrink
  rw [hfind, eraseIdx_eq_erase_getElem hnd hi]

/-- If `M` returns `some _` on `D.eraseIdx j` for every `j < D.length`, then
`hallShrink S M D = D`. -/
theorem hallShrink_eq_self_of_all_some {S : Algorithm.GLWState} {M : Algorithm.MatchingOracle}
    {D : List ℕ} (hnd : D.Nodup)
    (hall : ∀ j < D.length, (M S.adj S.nonterminals (D.eraseIdx j)).isSome = true) :
    hallShrink S M D = D := by
  have hfind : D.find? (fun t => (M S.adj S.nonterminals (D.erase t)).isNone) = none := by
    rw [List.find?_eq_none]
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [← eraseIdx_eq_erase_getElem hnd hj]
    have hs := hall j hj
    cases hM : M S.adj S.nonterminals (D.eraseIdx j) with
    | none => rw [hM] at hs; simp only [Option.isSome_none, Bool.false_eq_true] at hs
    | some _ => simp only [Option.isNone_some, Bool.false_eq_true, not_false_eq_true]
  unfold hallShrink
  rw [hfind]

/-- Every matching flow instance queried in `HallSet` satisfies `MatchingFlowSize I n m k`
whenever `S.nonterminals.length ≤ m`, `edgeCount S.adj ≤ m`, `S.adj.length ≤ n`, and
`S.terminals.length ≤ k`. -/
theorem matchingFlowSize_of_hallCall {S : Algorithm.GLWState} {D' : List ℕ} {n m k : ℕ}
    (hwf : StateWellFormed S)
    (hn : S.adj.length ≤ n) (hm : edgeCount S.adj ≤ m) (hk : S.terminals.length ≤ k)
    (hps_m : S.nonterminals.length ≤ m)
    (hD_sub : ∀ t ∈ D', t ∈ S.terminals) (hD_nd : D'.Nodup) (hD_m : D'.length ≤ m) :
    MatchingFlowSize (matchingFlowInstance S.adj S.nonterminals D') n m k :=
  matchingFlowSize_of_bounds hn hm (nonterminals_nodup hwf) (nonterminals_lt hwf) hps_m hD_m
    (by
      have hlen : D'.length ≤ S.terminals.length := by
        have hsub : D'.toFinset ⊆ S.terminals.toFinset := fun x hx =>
          List.mem_toFinset.mpr (hD_sub x (List.mem_toFinset.mp hx))
        calc D'.length = D'.toFinset.card := (List.toFinset_card_of_nodup hD_nd).symm
          _ ≤ S.terminals.toFinset.card := Finset.card_le_card hsub
          _ = S.terminals.length := List.toFinset_card_of_nodup hwf.terminals_nodup
      omega)

end Papers.arxiv_2608_30945.RAM.Matching

end
