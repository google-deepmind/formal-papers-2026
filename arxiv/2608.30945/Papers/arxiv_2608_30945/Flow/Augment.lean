/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2608_30945.Basic.Network
import Mathlib.Tactic.Linarith

/-!
# Matrix operations and residual-matrix augmentation

Basic shape and entry lemmas for the matrix operations of `Algorithm.MaxFlow`
(`entry`, `modifyEntry`, `matrixOfArcs`, `bottleneck`, `augment`, `augmentStep`, `maxFlowResidual`),
together with the proof that `augment` turns the residual matrix of a feasible flow `f` into the
residual matrix of `f.augmentByBottleneck`.

## Main results

* `length_maxFlowResidual`, `isSquare_maxFlowResidual`: `maxFlowResidual` preserves the matrix
  dimensions.
* `length_matrixOfArcs`, `isSquare_matrixOfArcs`, `entry_matrixOfArcs`: dimensions and entries of
  `matrixOfArcs`.
* `entry_augment_eq_resCap_augmentByBottleneck`: pushing the bottleneck along a simple augmenting
  path updates every matrix entry to match `Flow.resCap` of `Flow.augmentByBottleneck`.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

section Matrix

/-- Look up an in-bounds entry with `List.getD`. -/
private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Out-of-bounds `List.getD` returns the default value. -/
private theorem getD_eq_default' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- Row length of a square matrix at any valid row index. -/
theorem length_getD_of_isSquare {a : List (List ℕ)} (hsq : IsSquare a) {u : ℕ}
    (hu : u < a.length) : (a.getD u []).length = a.length := by
  rw [getD_eq_getElem' _ _ hu]
  exact hsq _ (List.getElem_mem hu)

/-- `modifyEntry` preserves the number of rows. -/
theorem length_modifyEntry (a : List (List ℕ)) (u v : ℕ) (f : ℕ → ℕ) :
    (modifyEntry a u v f).length = a.length := by
  simp only [modifyEntry, List.length_modify]

/-- Reading an element of `List.modify` at index `j`: applies `f` when `j = i`, unchanged
otherwise. -/
private theorem getElem_modify' {α : Type*} (l : List α) (i : ℕ) (f : α → α) {j : ℕ}
    (hj : j < (l.modify i f).length) :
    (l.modify i f)[j] = if j = i then f (l[j]'(by rwa [List.length_modify] at hj))
      else l[j]'(by rwa [List.length_modify] at hj) := by
  induction l generalizing i j with
  | nil => simp only [List.modify_nil, List.length_nil] at hj; omega
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rfl
    | succ i =>
      cases j with
      | zero =>
        simp only [Nat.zero_ne_add_one, ↓reduceIte]
        rfl
      | succ j =>
        simp only [List.modify, List.modifyTailIdx, List.getElem_cons_succ,
          Nat.add_right_cancel_iff]
        exact ih i (by simpa only [List.length_modify, List.length_cons,
          Nat.add_lt_add_iff_right] using hj)

/-- `modifyEntry` preserves squareness of a matrix. -/
theorem isSquare_modifyEntry {a : List (List ℕ)} (hsq : IsSquare a) (u v : ℕ) (f : ℕ → ℕ) :
    IsSquare (modifyEntry a u v f) := by
  intro row hrow
  rw [length_modifyEntry]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hi' : i < a.length := by rwa [length_modifyEntry] at hi
  simp only [modifyEntry]
  rw [getElem_modify']
  split_ifs
  · rw [List.length_modify]
    exact hsq _ (List.getElem_mem hi')
  · exact hsq _ (List.getElem_mem hi')

/-- `modifyEntry` applies `f` at the modified in-bounds coordinate of a square matrix. -/
theorem entry_modifyEntry_self {a : List (List ℕ)} (hsq : IsSquare a) {u v : ℕ}
    (hu : u < a.length) (hv : v < a.length) (f : ℕ → ℕ) :
    entry (modifyEntry a u v f) u v = f (entry a u v) := by
  have hu' : u < (modifyEntry a u v f).length := by rwa [length_modifyEntry]
  have hrow : a[u].length = a.length := hsq _ (List.getElem_mem hu)
  have hv_row : v < a[u].length := by omega
  have hv_mod : v < (a[u].modify v f).length := by rwa [List.length_modify]
  rw [entry, entry, getD_eq_getElem' _ _ hu, getD_eq_getElem' _ _ hu']
  simp only [modifyEntry]
  rw [getElem_modify', ite_eq_left rfl, getD_eq_getElem' _ _ hv_row, getD_eq_getElem' _ _ hv_mod,
    getElem_modify', ite_eq_left rfl]

/-- `modifyEntry` leaves every coordinate other than `(u, v)` unchanged. -/
theorem entry_modifyEntry_of_ne (a : List (List ℕ)) {u v u' v' : ℕ}
    (hne : u' ≠ u ∨ v' ≠ v) (f : ℕ → ℕ) :
    entry (modifyEntry a u v f) u' v' = entry a u' v' := by
  by_cases hu' : u' < a.length
  · have hu'' : u' < (modifyEntry a u v f).length := by rwa [length_modifyEntry]
    rw [entry, entry, getD_eq_getElem' _ _ hu', getD_eq_getElem' _ _ hu'']
    simp only [modifyEntry]
    rw [getElem_modify']
    by_cases heq : u' = u
    · subst heq
      have hv : v' ≠ v := hne.resolve_left (not_not.mpr rfl)
      rw [ite_eq_left rfl]
      by_cases hv' : v' < a[u'].length
      · have hv'' : v' < (a[u'].modify v f).length := by rwa [List.length_modify]
        rw [getD_eq_getElem' _ _ hv', getD_eq_getElem' _ _ hv'', getElem_modify', ite_eq_right hv]
      · have hv'' : ¬ v' < (a[u'].modify v f).length := by rwa [List.length_modify]
        rw [getD_eq_default' _ _ (Nat.le_of_not_lt hv'),
          getD_eq_default' _ _ (Nat.le_of_not_lt hv'')]
    · rw [ite_eq_right heq]
  · have hu'' : ¬ u' < (modifyEntry a u v f).length := by rwa [length_modifyEntry]
    rw [entry, entry, getD_eq_default' _ _ (Nat.le_of_not_lt hu'),
      getD_eq_default' _ _ (Nat.le_of_not_lt hu'')]

/-- Entry formula for `modifyEntry` on a square matrix at an in-bounds coordinate `(u', v')`. -/
theorem entry_modifyEntry {a : List (List ℕ)} (hsq : IsSquare a) {u' v' : ℕ}
    (hu' : u' < a.length) (hv' : v' < a.length) (u v : ℕ) (f : ℕ → ℕ) :
    entry (modifyEntry a u v f) u' v' =
      if u' = u ∧ v' = v then f (entry a u' v') else entry a u' v' := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact entry_modifyEntry_self hsq hu' hv' f
  · exact entry_modifyEntry_of_ne a (not_and_or.mp h) f

/-- Folding `modifyEntry` over a list of arcs preserves the row count. -/
private theorem length_foldl_addArcs (arcs : List (ℕ × ℕ × ℕ)) (init : List (List ℕ)) :
    (arcs.foldl (fun a arc => modifyEntry a arc.1 arc.2.1 (· + arc.2.2)) init).length =
      init.length := by
  induction arcs generalizing init with
  | nil => rfl
  | cons arc rest ih =>
    simp only [List.foldl_cons, ih, length_modifyEntry]

/-- Folding `modifyEntry` over a list of arcs preserves squareness. -/
private theorem isSquare_foldl_addArcs (arcs : List (ℕ × ℕ × ℕ)) {init : List (List ℕ)}
    (hsq : IsSquare init) :
    IsSquare (arcs.foldl (fun a arc => modifyEntry a arc.1 arc.2.1 (· + arc.2.2)) init) := by
  induction arcs generalizing init with
  | nil => exact hsq
  | cons arc rest ih =>
    exact ih (isSquare_modifyEntry hsq arc.1 arc.2.1 (· + arc.2.2))

/-- Folding `modifyEntry` adds the weights of matching arcs at any in-bounds entry. -/
private theorem entry_foldl_addArcs (arcs : List (ℕ × ℕ × ℕ)) {init : List (List ℕ)}
    (hsq : IsSquare init) {u w : ℕ} (hu : u < init.length) (hw : w < init.length) :
    entry (arcs.foldl (fun a arc => modifyEntry a arc.1 arc.2.1 (· + arc.2.2)) init) u w =
      entry init u w +
        (arcs.map fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum := by
  induction arcs generalizing init with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
  | cons arc rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hsq' : IsSquare (modifyEntry init arc.1 arc.2.1 (· + arc.2.2)) :=
      isSquare_modifyEntry hsq arc.1 arc.2.1 (· + arc.2.2)
    have hu' : u < (modifyEntry init arc.1 arc.2.1 (· + arc.2.2)).length := by
      rwa [length_modifyEntry]
    have hw' : w < (modifyEntry init arc.1 arc.2.1 (· + arc.2.2)).length := by
      rwa [length_modifyEntry]
    rw [ih hsq' hu' hw', entry_modifyEntry hsq hu hw]
    by_cases h : arc.1 = u ∧ arc.2.1 = w
    · have h' : u = arc.1 ∧ w = arc.2.1 := ⟨h.left.symm, h.right.symm⟩
      rw [ite_eq_left h', ite_eq_left h, Nat.add_assoc]
    · have h' : ¬(u = arc.1 ∧ w = arc.2.1) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      rw [ite_eq_right h', ite_eq_right h, Nat.zero_add]

/-- The zero `N × N` matrix has `N` rows and is square. -/
private theorem isSquare_zeroMatrix (N : ℕ) :
    IsSquare (List.replicate N (List.replicate N 0)) := by
  intro row hrow
  rw [(List.mem_replicate.mp hrow).right, List.length_replicate, List.length_replicate]

/-- `matrixOfArcs N arcs` has length `N`. -/
theorem length_matrixOfArcs (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) :
    (matrixOfArcs N arcs).length = N := by
  rw [matrixOfArcs, length_foldl_addArcs, List.length_replicate]

/-- `matrixOfArcs N arcs` is square. -/
theorem isSquare_matrixOfArcs (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) :
    IsSquare (matrixOfArcs N arcs) :=
  isSquare_foldl_addArcs arcs (isSquare_zeroMatrix N)

/-- Every in-bounds entry `(u, w)` of `matrixOfArcs N arcs` is the sum of weights of arcs from `u`
to `w`. -/
theorem entry_matrixOfArcs {N : ℕ} (arcs : List (ℕ × ℕ × ℕ)) {u w : ℕ}
    (hu : u < N) (hw : w < N) :
    entry (matrixOfArcs N arcs) u w =
      (arcs.map fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum := by
  have hu' : u < (List.replicate N (List.replicate N 0)).length := by
    rwa [List.length_replicate]
  have hw' : w < (List.replicate N (List.replicate N 0)).length := by
    rwa [List.length_replicate]
  rw [matrixOfArcs, entry_foldl_addArcs arcs (isSquare_zeroMatrix N) hu' hw']
  have hzero : entry (List.replicate N (List.replicate N 0)) u w = 0 := by
    simp only [entry, getD_eq_getElem' _ _ hu', List.getElem_replicate]
    have hw'' : w < (List.replicate N 0).length := by rwa [List.length_replicate]
    simp only [getD_eq_getElem' _ _ hw'', List.getElem_replicate]
  rw [hzero, Nat.zero_add]

end Matrix

section Shape

/-- Folding arc updates preserves the row count. -/
private theorem length_foldl_augment (arcs : List (ℕ × ℕ)) (b : ℕ) (res : List (List ℕ)) :
    (arcs.foldl (fun r a => modifyEntry (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 (· + b))
      res).length = res.length := by
  induction arcs generalizing res with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, length_modifyEntry]

/-- Folding arc updates preserves squareness. -/
private theorem isSquare_foldl_augment (arcs : List (ℕ × ℕ)) (b : ℕ) {res : List (List ℕ)}
    (hsq : IsSquare res) :
    IsSquare (arcs.foldl
      (fun r a => modifyEntry (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 (· + b)) res) := by
  induction arcs generalizing res with
  | nil => exact hsq
  | cons a rest ih =>
    exact ih (isSquare_modifyEntry (isSquare_modifyEntry hsq a.1 a.2 (· - b)) a.2 a.1 (· + b))

/-- `augment` preserves the number of rows. -/
theorem length_augment (res : List (List ℕ)) (path : List ℕ) :
    (augment res path).length = res.length :=
  length_foldl_augment _ _ res

/-- `augment` preserves squareness. -/
theorem isSquare_augment {res : List (List ℕ)} (hsq : IsSquare res) (path : List ℕ) :
    IsSquare (augment res path) :=
  isSquare_foldl_augment _ _ hsq

/-- `augmentStep` preserves the number of rows. -/
theorem length_augmentStep (s t : ℕ) (res : List (List ℕ)) :
    (augmentStep s t res).length = res.length := by
  unfold augmentStep
  cases (search res s).pathTo res.length s t with
  | none => rfl
  | some path => exact length_augment res path

/-- `augmentStep` preserves squareness. -/
theorem isSquare_augmentStep (s t : ℕ) {res : List (List ℕ)} (hsq : IsSquare res) :
    IsSquare (augmentStep s t res) := by
  unfold augmentStep
  cases (search res s).pathTo res.length s t with
  | none => exact hsq
  | some path => exact isSquare_augment hsq path

/-- Iterating `augmentStep` preserves the number of rows. -/
theorem length_iterate_augmentStep (s t k : ℕ) (cap : List (List ℕ)) :
    ((augmentStep s t)^[k] cap).length = cap.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', length_augmentStep, ih]

/-- Iterating `augmentStep` preserves squareness. -/
theorem isSquare_iterate_augmentStep (s t k : ℕ) {cap : List (List ℕ)} (hsq : IsSquare cap) :
    IsSquare ((augmentStep s t)^[k] cap) := by
  induction k with
  | zero => exact hsq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isSquare_augmentStep s t ih

/-- `maxFlowResidual` preserves the number of rows. -/
theorem length_maxFlowResidual (cap : List (List ℕ)) (s t : ℕ) :
    (maxFlowResidual cap s t).length = cap.length :=
  length_iterate_augmentStep s t (cap.length ^ 3 + 1) cap

/-- `maxFlowResidual` preserves squareness. -/
theorem isSquare_maxFlowResidual {cap : List (List ℕ)} (hsq : IsSquare cap) (s t : ℕ) :
    IsSquare (maxFlowResidual cap s t) :=
  isSquare_iterate_augmentStep s t (cap.length ^ 3 + 1) hsq

end Shape

section Augment

/-- Consecutive pairs formed by `zip` with `tail` coincide with `pathArcs`. -/
theorem zip_tail_eq_pathArcs {α : Type*} : ∀ l : List α, l.zip l.tail = pathArcs l
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by
    simp only [List.tail_cons, List.zip_cons_cons, pathArcs_cons_cons]
    congr 1
    exact zip_tail_eq_pathArcs (v :: rest)

/-- Mapping a function over a vertex list maps both endpoints of every consecutive arc. -/
theorem pathArcs_map {α β : Type*} (g : α → β) :
    ∀ p : List α, pathArcs (p.map g) = (pathArcs p).map fun e => (g e.1, g e.2)
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by
    simp only [List.map_cons, pathArcs_cons_cons]
    congr 1
    exact pathArcs_map g (v :: rest)

/-- Folding `min` over mapped arcs matches folding `min` over the original arcs. -/
private theorem foldl_min_map_arcs {N : ℕ} (res : List (List ℕ)) (g : Fin N → Fin N → ℕ)
    (hres : ∀ u w : Fin N, entry res u.1 w.1 = g u w) (es : List (Fin N × Fin N)) (init : ℕ) :
    (es.map fun e => (e.1.1, e.2.1)).foldl (fun b a => min b (entry res a.1 a.2)) init =
      es.foldl (fun b a => min b (g a.1 a.2)) init := by
  induction es generalizing init with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.foldl_cons, hres e.1 e.2, ih]

/-- When `res` holds the residual capacities of `f`, `bottleneck` on the lifted path equals
`f.bottleneck`. -/
theorem bottleneck_eq_flow_bottleneck {cap res : List (List ℕ)} {s t : Fin cap.length}
    (f : (network cap s t).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    (p : List (Fin cap.length)) :
    bottleneck res (p.map Fin.val) = f.bottleneck p := by
  unfold bottleneck Network.Flow.bottleneck
  rw [zip_tail_eq_pathArcs, pathArcs_map]
  cases h : pathArcs p with
  | nil => rfl
  | cons e rest =>
    simp only [List.map_cons, hres e.1 e.2]
    exact foldl_min_map_arcs res f.resCap hres rest (f.resCap e.1 e.2)

/-- Updating one non-loop arc `(a.1, a.2)` lowers `(a.1, a.2)` by `b` and raises `(a.2, a.1)` by
`b`, leaving every other entry unchanged. -/
private theorem entry_augment_one {N : ℕ} {r : List (List ℕ)} (hsq : IsSquare r)
    (hlen : r.length = N) (b : ℕ) {a : Fin N × Fin N} (hne : a.1 ≠ a.2) (u w : Fin N) :
    entry (modifyEntry (modifyEntry r a.1.1 a.2.1 (· - b)) a.2.1 a.1.1 (· + b)) u.1 w.1 =
      if (u, w) = a then entry r u.1 w.1 - b
      else if (w, u) = a then entry r u.1 w.1 + b
      else entry r u.1 w.1 := by
  have hsq1 : IsSquare (modifyEntry r a.1.1 a.2.1 (· - b)) :=
    isSquare_modifyEntry hsq a.1.1 a.2.1 (· - b)
  have hu : u.1 < r.length := by omega
  have hw : w.1 < r.length := by omega
  have hu1 : u.1 < (modifyEntry r a.1.1 a.2.1 (· - b)).length := by
    rw [length_modifyEntry]; exact hu
  have hw1 : w.1 < (modifyEntry r a.1.1 a.2.1 (· - b)).length := by
    rw [length_modifyEntry]; exact hw
  rw [entry_modifyEntry hsq1 hu1 hw1, entry_modifyEntry hsq hu hw]
  by_cases h1 : (u, w) = a
  · have h1v : u.1 = a.1.1 ∧ w.1 = a.2.1 := by
      cases a; simp only [Prod.mk.injEq] at h1
      exact ⟨congrArg Fin.val h1.left, congrArg Fin.val h1.right⟩
    have h2v : ¬(u.1 = a.2.1 ∧ w.1 = a.1.1) := fun ⟨hu2, _⟩ =>
      hne (Fin.ext (h1v.left.symm.trans hu2))
    rw [ite_eq_right h2v, ite_eq_left h1v, ite_eq_left h1]
  · have h1v : ¬(u.1 = a.1.1 ∧ w.1 = a.2.1) := fun ⟨hu1', hw1'⟩ =>
      h1 (Prod.ext (Fin.ext hu1') (Fin.ext hw1'))
    by_cases h2 : (w, u) = a
    · have h2v : u.1 = a.2.1 ∧ w.1 = a.1.1 := by
        cases a; simp only [Prod.mk.injEq] at h2
        exact ⟨congrArg Fin.val h2.right, congrArg Fin.val h2.left⟩
      rw [ite_eq_left h2v, ite_eq_right h1v, ite_eq_right h1, ite_eq_left h2]
    · have h2v : ¬(u.1 = a.2.1 ∧ w.1 = a.1.1) := fun ⟨hu2, hw2⟩ =>
        h2 (Prod.ext (Fin.ext hw2) (Fin.ext hu2))
      rw [ite_eq_right h2v, ite_eq_right h1v, ite_eq_right h1, ite_eq_right h2]

/-- Folding single-arc updates over a duplicate-free list of non-loop arcs containing no opposite
pairs lowers each forward arc by `b` and raises each reverse arc by `b`. -/
private theorem entry_foldl_augment_arcs {N : ℕ} (arcs : List (Fin N × Fin N))
    (hnodup : arcs.Nodup) (hloopless : ∀ a ∈ arcs, a.1 ≠ a.2)
    (hanti : ∀ a ∈ arcs, (a.2, a.1) ∉ arcs) (b : ℕ) {r : List (List ℕ)}
    (hsq : IsSquare r) (hlen : r.length = N) (u w : Fin N) :
    entry ((arcs.map fun e => (e.1.1, e.2.1)).foldl
        (fun r a => modifyEntry (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 (· + b)) r) u.1 w.1 =
      if (u, w) ∈ arcs then entry r u.1 w.1 - b
      else if (w, u) ∈ arcs then entry r u.1 w.1 + b
      else entry r u.1 w.1 := by
  induction arcs generalizing r with
  | nil => simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | cons a rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not, hrest_nodup⟩ := hnodup
    have ha_ne : a.1 ≠ a.2 := hloopless a List.mem_cons_self
    have ha_rev_not : (a.2, a.1) ∉ rest := fun h =>
      hanti a List.mem_cons_self (List.mem_cons_of_mem a h)
    have hrest_loopless : ∀ e ∈ rest, e.1 ≠ e.2 :=
      fun e he => hloopless e (List.mem_cons_of_mem a he)
    have hrest_anti : ∀ e ∈ rest, (e.2, e.1) ∉ rest :=
      fun e he hrev => hanti e (List.mem_cons_of_mem a he) (List.mem_cons_of_mem a hrev)
    let r' := modifyEntry (modifyEntry r a.1.1 a.2.1 (· - b)) a.2.1 a.1.1 (· + b)
    have hsq' : IsSquare r' :=
      isSquare_modifyEntry (isSquare_modifyEntry hsq a.1.1 a.2.1 (· - b)) a.2.1 a.1.1 (· + b)
    have hlen' : r'.length = N := by
      simp only [r', length_modifyEntry, hlen]
    rw [ih hrest_nodup hrest_loopless hrest_anti hsq' hlen']
    rw [entry_augment_one hsq hlen b ha_ne u w]
    by_cases h1 : (u, w) ∈ rest
    · have hne1 : (u, w) ≠ a := fun heq => ha_not (heq ▸ h1)
      have hne2 : (w, u) ≠ a := fun heq => ha_rev_not (by
        have : (a.2, a.1) = (u, w) := by
          cases a; simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.right.symm, heq.left.symm⟩
        rwa [this])
      simp only [h1, hne1, hne2, List.mem_cons_of_mem, ↓reduceIte]
    · by_cases h2 : (w, u) ∈ rest
      · have hne1 : (u, w) ≠ a := fun heq => ha_rev_not (by
          have : (a.2, a.1) = (w, u) := by
            cases a; simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.right.symm, heq.left.symm⟩
          rwa [this])
        have hne2 : (w, u) ≠ a := fun heq => ha_not (heq ▸ h2)
        simp only [h1, h2, hne1, hne2, List.mem_cons, or_true, or_false, ↓reduceIte]
      · simp only [h1, h2, List.mem_cons, or_false, ↓reduceIte]

/-- Augmenting the residual matrix `res` of a feasible flow `f` along a simple augmenting path `p`
produces the residual matrix of `f.augmentByBottleneck p hp`. -/
theorem entry_augment_eq_resCap_augmentByBottleneck {cap res : List (List ℕ)}
    (hres_sq : IsSquare res) (hres_len : res.length = cap.length) {s t : Fin cap.length}
    (f : (network cap s t).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    {p : List (Fin cap.length)} (hp : f.IsAugmentingPath p) (u w : Fin cap.length) :
    entry (augment res (p.map Fin.val)) u.1 w.1 =
      (f.augmentByBottleneck p hp).resCap u w := by
  unfold augment
  rw [bottleneck_eq_flow_bottleneck f hres p, zip_tail_eq_pathArcs, pathArcs_map]
  rw [entry_foldl_augment_arcs (pathArcs p) (nodup_pathArcs hp.nodup)
    (fun a ha => ne_of_mem_pathArcs hp.nodup ha)
    (fun a ha => not_swap_mem_pathArcs hp.nodup ha)
    (f.bottleneck p) hres_sq hres_len u w]
  rw [hres u w]
  exact (f.resCap_augment hp.nodup hp.head? hp.getLast? (f.bottleneck p)
    (fun _ he => f.bottleneck_le_resCap he) u w).symm

end Augment

end Papers.arxiv_2608_30945.MaxFlow

end
