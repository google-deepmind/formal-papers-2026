/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.MaxFlow
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

/-!
# Structural and size invariants for `MaxFlow`

This file proves the invariants needed to bound intermediate states in polynomial-time proofs for
`Papers.arxiv_2608_30945.Algorithm.MaxFlow` and `Papers.arxiv_2608_30945.Algorithm.MinCostFlow`:

* `modifyEntry` preserves matrix shape (`map List.length`) and changes only the targeted entry.
* `Search.next` preserves lengths and keeps `layer.length + reached.count false` non-increasing.
* `search` builds a parent forest ranked strictly down to the source, so `Search.pathTo` returns a
  duplicate-free path (`search_pathTo_nodup`).
* `augment`, `augmentStep`, and `maxFlowResidual` preserve matrix shape and satisfy the antiparallel
  sum bound `entry res' u w + entry res' w u ≤ entry res u w + entry res w u` unconditionally.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open MaxFlow

/-! ### `entry` and `modifyEntry` invariants -/

/-- `entry` equals `0` whenever either coordinate is out of bounds. -/
theorem entry_eq_zero_of_not_bounds (a : List (List ℕ)) (u v : ℕ)
    (h : ¬(u < a.length ∧ v < (a.getD u []).length)) :
    entry a u v = 0 := by
  unfold entry
  by_cases hu : u < a.length
  · have hv : ¬v < (a.getD u []).length := fun hv => h ⟨hu, hv⟩
    exact List.getD_eq_default _ _ (Nat.le_of_not_lt hv)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]
    rfl

/-- `entry` at in-bounds coordinates reads the corresponding list element. -/
theorem entry_eq_getElem (a : List (List ℕ)) {u v : ℕ}
    (hu : u < a.length) (hv : v < a[u].length) :
    entry a u v = a[u][v] := by
  unfold entry
  rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]

/-- `modifyEntry` preserves the row lengths of a matrix. -/
theorem modifyEntry_shape (a : List (List ℕ)) (u v : ℕ) (f : ℕ → ℕ) :
    (modifyEntry a u v f).map List.length = a.map List.length := by
  apply List.ext_getElem
  · simp [modifyEntry]
  · intro i h1 h2
    simp only [modifyEntry, List.getElem_map, List.getElem_modify]
    split_ifs <;> simp

/-- `modifyEntry` preserves the number of rows. -/
theorem modifyEntry_length (a : List (List ℕ)) (u v : ℕ) (f : ℕ → ℕ) :
    (modifyEntry a u v f).length = a.length := by
  simp [modifyEntry]

/-- `modifyEntry` updates `(u, v)` by `f` when `(u, v)` is in bounds. -/
theorem entry_modifyEntry_self_of_bounds (a : List (List ℕ)) {u v : ℕ} (f : ℕ → ℕ)
    (hu : u < a.length) (hv : v < a[u].length) :
    entry (modifyEntry a u v f) u v = f (entry a u v) := by
  have h1 : u < (modifyEntry a u v f).length := by
    simp only [modifyEntry, List.length_modify]; exact hu
  have h2 : v < (modifyEntry a u v f)[u].length := by
    simp only [modifyEntry, List.getElem_modify, ↓reduceIte, List.length_modify]; exact hv
  rw [entry_eq_getElem _ h1 h2, entry_eq_getElem _ hu hv]
  simp only [modifyEntry, List.getElem_modify, ↓reduceIte]

/-- `modifyEntry` leaves `(u', v') ≠ (u, v)` unchanged. -/
theorem entry_modifyEntry_ne (a : List (List ℕ)) (u v : ℕ) (f : ℕ → ℕ) {u' v' : ℕ}
    (hne : (u', v') ≠ (u, v)) :
    entry (modifyEntry a u v f) u' v' = entry a u' v' := by
  unfold entry modifyEntry
  by_cases hu' : u' < a.length
  · have hlen : u' < (a.modify u fun row => row.modify v f).length := by
      rw [List.length_modify]; exact hu'
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hu', List.getElem_modify]
    split_ifs with heq
    · subst heq
      have hne' : v' ≠ v := fun h => hne (by rw [h])
      by_cases hv' : v' < a[u].length
      · have hv'' : v' < (a[u].modify v f).length := by rw [List.length_modify]; exact hv'
        rw [List.getD_eq_getElem _ _ hv'', List.getD_eq_getElem _ _ hv', List.getElem_modify,
          ite_eq_right hne'.symm]
      · rw [List.getD_eq_default _ _ (by simp only [List.length_modify]; omega),
          List.getD_eq_default _ _ (Nat.le_of_not_lt hv')]
    · rfl
  · rw [List.getD_eq_default (a.modify u fun row => row.modify v f) []
        (by simp only [List.length_modify]; exact Nat.le_of_not_lt hu'),
      List.getD_eq_default a [] (Nat.le_of_not_lt hu')]

private theorem getD_length_modifyEntry (a : List (List ℕ)) (u v : ℕ) (f : ℕ → ℕ)
    (hu : u < a.length) :
    ((modifyEntry a u v f).getD u []).length = a[u].length := by
  have hu' : u < (modifyEntry a u v f).length := by
    simp only [modifyEntry, List.length_modify]; exact hu
  rw [List.getD_eq_getElem _ _ hu']
  simp only [modifyEntry, List.getElem_modify, ↓reduceIte, List.length_modify]

/-- `modifyEntry` with `(· + c)` increases `(u, v)` by at most `c`. -/
theorem entry_modifyEntry_add_self_le (a : List (List ℕ)) (u v c : ℕ) :
    entry (modifyEntry a u v (· + c)) u v ≤ entry a u v + c := by
  by_cases hu : u < a.length
  · by_cases hv : v < a[u].length
    · rw [entry_modifyEntry_self_of_bounds a _ hu hv]
      exact Nat.le_refl _
    · rw [entry_eq_zero_of_not_bounds]
      · exact Nat.zero_le _
      · intro ⟨_, h⟩
        rw [getD_length_modifyEntry a u v _ hu] at h
        exact hv h
  · rw [entry_eq_zero_of_not_bounds]
    · exact Nat.zero_le _
    · intro ⟨h, _⟩
      simp only [modifyEntry_length] at h
      exact hu h

/-- `modifyEntry` with `(· - b)` sets `(u, v)` to `entry a u v - b` unconditionally. -/
theorem entry_modifyEntry_sub_self (a : List (List ℕ)) (u v b : ℕ) :
    entry (modifyEntry a u v (· - b)) u v = entry a u v - b := by
  by_cases hu : u < a.length
  · by_cases hv : v < a[u].length
    · exact entry_modifyEntry_self_of_bounds a _ hu hv
    · have h0 : entry a u v = 0 := by
        apply entry_eq_zero_of_not_bounds
        intro ⟨_, h⟩
        rw [List.getD_eq_getElem _ _ hu] at h
        exact hv h
      have h1 : entry (modifyEntry a u v (· - b)) u v = 0 := by
        apply entry_eq_zero_of_not_bounds
        intro ⟨_, h⟩
        rw [getD_length_modifyEntry a u v _ hu] at h
        exact hv h
      omega
  · have h0 : entry a u v = 0 := entry_eq_zero_of_not_bounds _ _ _ fun ⟨h, _⟩ => hu h
    have h1 : entry (modifyEntry a u v (· - b)) u v = 0 :=
      entry_eq_zero_of_not_bounds _ _ _ fun ⟨h, _⟩ => hu (by rwa [modifyEntry_length] at h)
    omega

/-! ### `matrixOfArcs` fold invariants -/

/-- One fold step of `matrixOfArcs`. -/
@[expose] def matrixOfArcsStep (a : List (List ℕ)) (arc : ℕ × ℕ × ℕ) : List (List ℕ) :=
  modifyEntry a arc.1 arc.2.1 (· + arc.2.2)

/-- Shape invariant of `matrixOfArcs` fold prefixes. -/
theorem matrixOfArcs_fold_shape (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) :
    (arcs.foldl matrixOfArcsStep (List.replicate N (List.replicate N 0))).map List.length =
      List.replicate N N := by
  have hgen : ∀ (l : List (ℕ × ℕ × ℕ)) (a : List (List ℕ)),
      a.map List.length = List.replicate N N →
      (l.foldl matrixOfArcsStep a).map List.length = List.replicate N N := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons arc t ih =>
      intro a ha
      exact ih _ (by rw [matrixOfArcsStep, modifyEntry_shape, ha])
  exact hgen arcs _ (by simp [List.map_replicate])

/-- Every entry of a `matrixOfArcs` prefix is bounded by the sum of arc capacities. -/
theorem matrixOfArcs_fold_entry_le (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (u v : ℕ) :
    entry (arcs.foldl matrixOfArcsStep (List.replicate N (List.replicate N 0))) u v ≤
      (arcs.map fun arc => arc.2.2).sum := by
  have hgen : ∀ (l : List (ℕ × ℕ × ℕ)) (a : List (List ℕ)) (B : ℕ),
      (∀ x y, entry a x y ≤ B) →
      ∀ x y, entry (l.foldl matrixOfArcsStep a) x y ≤ B + (l.map fun arc => arc.2.2).sum := by
    intro l
    induction l with
    | nil => intro a B hB x y; simpa only [List.foldl_nil, List.map_nil, List.sum_nil,
        Nat.add_zero] using hB x y
    | cons arc t ih =>
      intro a B hB x y
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hstep : ∀ x' y', entry (matrixOfArcsStep a arc) x' y' ≤ B + arc.2.2 := by
        intro x' y'
        by_cases heq : (x', y') = (arc.1, arc.2.1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact Nat.le_trans (entry_modifyEntry_add_self_le a _ _ _)
            (Nat.add_le_add_right (hB _ _) _)
        · rw [matrixOfArcsStep, entry_modifyEntry_ne a _ _ _ heq]
          exact Nat.le_trans (hB x' y') (Nat.le_add_right _ _)
      have := ih _ (B + arc.2.2) hstep x y
      omega
  have h0 : ∀ x y, entry (List.replicate N (List.replicate N 0)) x y ≤ 0 := by
    intro x y
    unfold entry
    by_cases hx : x < N
    · rw [List.getD_eq_getElem (List.replicate N (List.replicate N 0)) []
          (by simpa only [List.length_replicate] using hx),
        List.getElem_replicate]
      by_cases hy : y < N
      · rw [List.getD_eq_getElem (List.replicate N 0) 0
            (by simpa only [List.length_replicate] using hy),
          List.getElem_replicate]
        exact Nat.le_refl _
      · rw [List.getD_eq_default (List.replicate N 0) 0
            (by simp only [List.length_replicate]; exact Nat.le_of_not_lt hy)]
        exact Nat.le_refl _
    · rw [List.getD_eq_default (List.replicate N (List.replicate N 0)) []
          (by simp only [List.length_replicate]; exact Nat.le_of_not_lt hx)]
      simp
  simpa only [Nat.zero_add] using hgen arcs _ 0 h0 u v

/-! ### `Search.next` size invariant -/

private theorem mem_set_or {α : Type*} {l : List α} {w : ℕ} {u x : α}
    (hx : x ∈ l.set w u) : x ∈ l ∨ x = u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_set]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl (List.getElem_mem (by simp only [List.length_set] at hi; exact hi))

private theorem count_false_set_true {l : List Bool} {w : ℕ}
    (hw : w < l.length) (hf : l[w] = false) :
    (l.set w true).count false + 1 = l.count false := by
  induction l generalizing w with
  | nil => simp at hw
  | cons b t ih =>
    cases w with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      subst hf
      simp
    | succ w' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hw
      simp only [List.getElem_cons_succ] at hf
      have h := ih hw hf
      simp only [List.set_cons_succ, List.count_cons]
      omega

/-- Size invariant preserved by the nested folds of `Search.next res S`. -/
structure SearchNextInv (res : List (List ℕ)) (S acc : Search) : Prop where
  /-- Length of `reached` is preserved. -/
  reached_len : acc.reached.length = S.reached.length
  /-- Length of `parent` is preserved. -/
  parent_len : acc.parent.length = S.parent.length
  /-- Each new layer element flips a `false` in `reached` to `true`. -/
  layer_count : acc.layer.length + acc.reached.count false ≤ S.reached.count false
  /-- Every parent entry comes from `S.parent` or `S.layer`. -/
  parent_mem : ∀ x ∈ acc.parent, x ∈ S.parent ∨ x ∈ S.layer
  /-- Every node added to `layer` is `< res.length`. -/
  layer_lt : ∀ x ∈ acc.layer, x < res.length

/-- The inner step of `Search.next`. -/
@[expose] def searchInnerStep (res : List (List ℕ)) (u : ℕ) (acc : Search) (w : ℕ) : Search :=
  if !(acc.reached.getD w true) && 0 < entry res u w then
    { reached := acc.reached.set w true, parent := acc.parent.set w u,
      layer := acc.layer ++ [w] }
  else acc

/-- The inner fold of `Search.next` over `List.range res.length`. -/
@[expose] def searchOuterStep (res : List (List ℕ)) (acc : Search) (u : ℕ) : Search :=
  (List.range res.length).foldl (searchInnerStep res u) acc

private theorem searchInnerStep_preserves_inv (res : List (List ℕ)) (S acc : Search)
    {u w : ℕ} (hu : u ∈ S.layer) (hw : w < res.length) (hinv : SearchNextInv res S acc) :
    SearchNextInv res S (searchInnerStep res u acc w) := by
  unfold searchInnerStep
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨hc1, _⟩
    have hw_len : w < acc.reached.length := by
      by_contra hge
      have := List.getD_eq_default acc.reached true (Nat.le_of_not_lt hge)
      rw [this] at hc1
      exact Bool.noConfusion hc1
    have hfalse : acc.reached[w] = false := by
      rwa [List.getD_eq_getElem _ _ hw_len] at hc1
    have hcnt := count_false_set_true hw_len hfalse
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hinv.reached_len]
    · simp [hinv.parent_len]
    · simp only [List.length_append, List.length_singleton]
      have := hinv.layer_count
      omega
    · intro x hx
      rcases mem_set_or hx with hmem | rfl
      · exact hinv.parent_mem x hmem
      · exact Or.inr hu
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hinv.layer_lt x h1
      · simp only [List.mem_singleton] at h2
        exact h2 ▸ hw
  · exact hinv

/-- Any prefix of the inner fold preserves `SearchNextInv`. -/
theorem searchInner_prefix_inv (res : List (List ℕ)) (S acc : Search)
    {u : ℕ} (hu : u ∈ S.layer) (hinv : SearchNextInv res S acc) (l : List ℕ)
    (hl : ∀ w ∈ l, w < res.length) :
    SearchNextInv res S (l.foldl (searchInnerStep res u) acc) := by
  induction l generalizing acc with
  | nil => exact hinv
  | cons w t ih =>
    exact ih _ (searchInnerStep_preserves_inv res S acc hu (hl w List.mem_cons_self) hinv)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- Any prefix of the outer fold preserves `SearchNextInv`. -/
theorem searchOuter_prefix_inv (res : List (List ℕ)) (S : Search) (l : List ℕ)
    (hl : ∀ u ∈ l, u ∈ S.layer) :
    SearchNextInv res S (l.foldl (searchOuterStep res) { S with layer := [] }) := by
  have hbase : SearchNextInv res S { S with layer := [] } :=
    ⟨rfl, rfl, by simp, fun _ h => Or.inl h, fun _ h => by simp at h⟩
  have hgen : ∀ (l : List ℕ) (acc : Search), (∀ u ∈ l, u ∈ S.layer) →
      SearchNextInv res S acc →
      SearchNextInv res S (l.foldl (searchOuterStep res) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hinv; exact hinv
    | cons u t ih =>
      intro acc hl hinv
      exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (searchInner_prefix_inv res S acc (hl u List.mem_cons_self) hinv _
          (fun w hw => List.mem_range.mp hw))
  exact hgen l _ hl hbase

/-- `Search.next` satisfies `SearchNextInv`. -/
theorem searchNext_inv (res : List (List ℕ)) (S : Search) :
    SearchNextInv res S (Search.next res S) :=
  searchOuter_prefix_inv res S S.layer fun _ h => h

/-! ### `search` tree invariant and `Search.pathTo` duplicate-freeness -/

/-- A search state whose reached nodes have strictly decreasing parent ranks down to `s`. -/
private structure SearchTree (res : List (List ℕ)) (s : ℕ) (S : Search) : Prop where
  /-- Length of `reached` equals `res.length`. -/
  reached_len : S.reached.length = res.length
  /-- Length of `parent` equals `res.length`. -/
  parent_len : S.parent.length = res.length
  /-- Every in-bounds node of the current layer is marked reached. -/
  layer_reached : ∀ u ∈ S.layer, u < res.length → S.reached.getD u false = true
  /-- Parent pointers decrease some rank function on reached nodes. -/
  has_rank : ∃ rank : ℕ → ℕ, ∀ w, S.reached.getD w false = true →
    w = s ∨ (S.reached.getD (S.parent.getD w s) false = true ∧
      rank (S.parent.getD w s) < rank w)

private theorem searchTree_start (res : List (List ℕ)) (s : ℕ) :
    SearchTree res s (Search.start res.length s) := by
  refine ⟨by simp only [Search.start, List.length_map, List.length_range],
    by simp only [Search.start, List.length_replicate], ?_, ⟨fun _ => 0, ?_⟩⟩
  · intro u hu hlt
    simp only [Search.start, List.mem_singleton] at hu
    subst u
    have hlen : s < ((List.range res.length).map (· == s)).length := by
      rw [List.length_map, List.length_range]; exact hlt
    rw [Search.start, List.getD_eq_getElem _ _ hlen]
    simp only [List.getElem_map, List.getElem_range, beq_self_eq_true]
  · intro w hw
    by_cases hlt : w < res.length
    · have hlen : w < ((List.range res.length).map (· == s)).length := by
        rw [List.length_map, List.length_range]; exact hlt
      rw [Search.start, List.getD_eq_getElem _ _ hlen] at hw
      simp only [List.getElem_map, List.getElem_range, beq_iff_eq] at hw
      exact Or.inl hw
    · have hge : ((List.range res.length).map (· == s)).length ≤ w := by
        simp only [List.length_map, List.length_range]; omega
      rw [Search.start, List.getD_eq_default _ _ hge] at hw
      exact Bool.noConfusion hw

/-- Extending the parent-rank witness of `SearchTree` when newly marking `w` with parent `u`. -/
private theorem searchInnerStep_extend_rank {res : List (List ℕ)} {s u w : ℕ} {acc : Search}
    (htree : SearchTree res s acc) (hu_r : acc.reached.getD u false = true)
    (hw_len : w < acc.reached.length) (hw_not_r : acc.reached.getD w false = false)
    (hmono : ∀ x, acc.reached.getD x false = true →
      (acc.reached.set w true).getD x false = true) :
    ∃ rank : ℕ → ℕ, ∀ x, (acc.reached.set w true).getD x false = true →
      x = s ∨ ((acc.reached.set w true).getD ((acc.parent.set w u).getD x s) false = true ∧
        rank ((acc.parent.set w u).getD x s) < rank x) := by
  obtain ⟨rank, hrank⟩ := htree.has_rank
  refine ⟨fun z => if z = w then rank u + 1 else rank z, fun x hx => ?_⟩
  by_cases hxw : x = w
  · have hw_plen : w < acc.parent.length := htree.parent_len.symm ▸ htree.reached_len ▸ hw_len
    have hp : (acc.parent.set w u).getD w s = u := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hw_plen), List.getElem_set_self]
    have huw : u ≠ w := fun h => by subst h; rw [hw_not_r] at hu_r; exact Bool.noConfusion hu_r
    rw [hxw]
    refine Or.inr ⟨by rw [hp]; exact hmono u hu_r, ?_⟩
    dsimp only; rw [hp, ite_eq_right huw, ite_eq_left rfl]; exact Nat.lt_succ_self _
  · have hx_old : acc.reached.getD x false = true := by
      by_cases hxlt : x < acc.reached.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hxlt),
          List.getElem_set_ne (Ne.symm hxw)] at hx
        rwa [List.getD_eq_getElem _ _ hxlt]
      · rw [List.getD_eq_default _ _ (by simp only [List.length_set]; omega)] at hx
        exact Bool.noConfusion hx
    have hp_eq : (acc.parent.set w u).getD x s = acc.parent.getD x s := by
      by_cases hxlt : x < acc.parent.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hxlt),
          List.getD_eq_getElem _ _ hxlt, List.getElem_set_ne (Ne.symm hxw)]
      · rw [List.getD_eq_default _ _ (by simp only [List.length_set]; omega),
          List.getD_eq_default _ _ (Nat.le_of_not_lt hxlt)]
    rcases hrank x hx_old with rfl | ⟨hpr, hlt⟩
    · exact Or.inl rfl
    · have hpw : acc.parent.getD x s ≠ w := fun h => by
        rw [h, hw_not_r] at hpr; exact Bool.noConfusion hpr
      refine Or.inr ⟨by rw [hp_eq]; exact hmono _ hpr, ?_⟩
      dsimp only; rw [hp_eq, ite_eq_right hpw, ite_eq_right hxw]; exact hlt

/-- One inner BFS relaxation step preserves `SearchTree` and is monotone on `reached`. -/
private theorem searchInnerStep_preserves_tree (res : List (List ℕ)) (s u w : ℕ)
    (acc : Search) (hu_reached : u < res.length → acc.reached.getD u false = true)
    (htree : SearchTree res s acc) :
    SearchTree res s (searchInnerStep res u acc w) ∧
      (∀ x, acc.reached.getD x false = true →
        (searchInnerStep res u acc w).reached.getD x false = true) := by
  unfold searchInnerStep
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    rcases hc with ⟨hc1, hc2⟩
    have hu_lt : u < res.length := by
      by_contra hge
      have h0 : entry res u w = 0 := entry_eq_zero_of_not_bounds res u w fun ⟨h, _⟩ => hge h
      omega
    have hu_r : acc.reached.getD u false = true := hu_reached hu_lt
    have hw_len : w < acc.reached.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hc1; exact Bool.noConfusion hc1
    have hw_not_r : acc.reached.getD w false = false := by
      rw [List.getD_eq_getElem _ _ hw_len] at hc1 ⊢; exact hc1
    have hmono : ∀ x, acc.reached.getD x false = true →
        (acc.reached.set w true).getD x false = true := fun x hx => by
      by_cases hxw : x = w
      · subst hxw; rw [hw_not_r] at hx; exact Bool.noConfusion hx
      · have hxlt : x < acc.reached.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hx; exact Bool.noConfusion hx
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hxlt),
          List.getElem_set_ne (Ne.symm hxw)]
        rwa [List.getD_eq_getElem _ _ hxlt] at hx
    refine ⟨⟨by rw [List.length_set, htree.reached_len],
      by rw [List.length_set, htree.parent_len], fun x hx hxlt => ?_,
      searchInnerStep_extend_rank htree hu_r hw_len hw_not_r hmono⟩, hmono⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hmono x (htree.layer_reached x h1 hxlt)
    · simp only [List.mem_singleton] at h2; subst h2
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hw_len), List.getElem_set_self]
  · exact ⟨htree, fun _ h => h⟩

private theorem searchNext_preserves_tree (res : List (List ℕ)) (s : ℕ) (S : Search)
    (htree : SearchTree res s S) :
    SearchTree res s (Search.next res S) := by
  have hinner : ∀ (l : List ℕ) (u : ℕ) (acc : Search),
      (u < res.length → acc.reached.getD u false = true) →
      SearchTree res s acc →
      SearchTree res s (l.foldl (searchInnerStep res u) acc) ∧
        (∀ x, acc.reached.getD x false = true →
          (l.foldl (searchInnerStep res u) acc).reached.getD x false = true) := by
    intro l
    induction l with
    | nil => intro _ acc _ ht; exact ⟨ht, fun _ h => h⟩
    | cons w t ih =>
      intro u acc hu ht
      obtain ⟨ht1, hm1⟩ := searchInnerStep_preserves_tree res s u w acc hu ht
      obtain ⟨ht2, hm2⟩ := ih u _ (fun hlt => hm1 u (hu hlt)) ht1
      exact ⟨ht2, fun x hx => hm2 x (hm1 x hx)⟩
  have houter : ∀ (l : List ℕ) (acc : Search),
      (∀ u ∈ l, u < res.length → acc.reached.getD u false = true) →
      SearchTree res s acc →
      SearchTree res s (l.foldl (searchOuterStep res) acc) := by
    intro l
    induction l with
    | nil => intro acc _ ht; exact ht
    | cons u t ih =>
      intro acc hl ht
      obtain ⟨ht1, hm1⟩ := hinner (List.range res.length) u acc (hl u List.mem_cons_self) ht
      exact ih _ (fun v hv hlt => hm1 v (hl v (List.mem_cons_of_mem _ hv) hlt)) ht1
  have h0 : SearchTree res s { S with layer := [] } :=
    ⟨htree.reached_len, htree.parent_len, fun _ h => by simp at h, htree.has_rank⟩
  exact houter S.layer { S with layer := [] } htree.layer_reached h0

private theorem search_tree (res : List (List ℕ)) (s : ℕ) :
    SearchTree res s (search res s) := by
  have hgen : ∀ k, SearchTree res s ((Search.next res)^[k] (Search.start res.length s)) := by
    intro k
    induction k with
    | zero => exact searchTree_start res s
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact searchNext_preserves_tree res s _ ih
  exact hgen res.length

private def pathStep (S : Search) (s : ℕ) (path : List ℕ) (_ : ℕ) : List ℕ :=
  match path with
  | u :: _ => if u = s then path else S.parent.getD u s :: path
  | [] => path

private theorem pathTo_fold_pairwise {S : Search} {s : ℕ} {rank : ℕ → ℕ}
    (hrank : ∀ w, S.reached.getD w false = true →
      w = s ∨ (S.reached.getD (S.parent.getD w s) false = true ∧
        rank (S.parent.getD w s) < rank w)) :
    ∀ (l : List ℕ) (path : List ℕ),
      (∀ u rest, path = u :: rest → S.reached.getD u false = true) →
      path.Pairwise (fun a b => rank a < rank b) →
      (l.foldl (pathStep S s) path).Pairwise (fun a b => rank a < rank b)
  | [], path, _, hpw => hpw
  | _ :: t, path, hhead, hpw => by
    simp only [List.foldl_cons, pathStep]
    cases path with
    | nil => exact pathTo_fold_pairwise hrank t [] (fun _ _ h => nomatch h) hpw
    | cons u rest =>
      dsimp only
      split_ifs with hus
      · exact pathTo_fold_pairwise hrank t (u :: rest) hhead hpw
      · have hur : S.reached.getD u false = true := hhead u rest rfl
        rcases hrank u hur with rfl | ⟨hpr, hlt⟩
        · exact absurd rfl hus
        · refine pathTo_fold_pairwise hrank t (S.parent.getD u s :: u :: rest) ?_ ?_
          · intro v _ hv
            have hv' : v = S.parent.getD u s := (List.cons.inj hv).1.symm
            exact hv' ▸ hpr
          · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩
            rcases List.mem_cons.mp hb with rfl | hbrest
            · exact hlt
            · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hpw).1 b hbrest)

/-- Any path returned by `(search res s).pathTo N s t` has no duplicate vertices. -/
theorem search_pathTo_nodup (res : List (List ℕ)) (N s t : ℕ) {path : List ℕ}
    (h : (search res s).pathTo N s t = some path) : path.Nodup := by
  unfold Search.pathTo at h
  split_ifs at h with hrt
  · have hpath : (List.range N).foldl (pathStep (search res s) s) [t] = path := Option.some.inj h
    obtain ⟨rank, hrank⟩ := (search_tree res s).has_rank
    have hpw := pathTo_fold_pairwise hrank (List.range N) [t]
      (fun u _ hu => by have := (List.cons.inj hu).1.symm; exact this ▸ hrt)
      (List.pairwise_singleton _ _)
    exact (hpath ▸ hpw).imp fun {a b} (hlt : rank a < rank b) (heq : a = b) =>
      Nat.lt_irrefl _ (heq ▸ hlt)

/-! ### `bottleneck`, `augment`, `augmentStep`, and `maxFlowResidual` invariants -/

/-- `bottleneck` is bounded above by the residual capacity of every arc on the path. -/
theorem bottleneck_le (res : List (List ℕ)) (path : List ℕ) :
    ∀ a ∈ path.zip path.tail, bottleneck res path ≤ entry res a.1 a.2 := by
  unfold bottleneck
  cases h : path.zip path.tail with
  | nil => intro a ha; simp at ha
  | cons arc arcs =>
    have hgen : ∀ (l : List (ℕ × ℕ)) (b : ℕ),
        l.foldl (fun b a => min b (entry res a.1 a.2)) b ≤ b ∧
        ∀ a ∈ l, l.foldl (fun b a => min b (entry res a.1 a.2)) b ≤ entry res a.1 a.2 := by
      intro l
      induction l with
      | nil => intro b; exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩
      | cons x t ih =>
        intro b
        obtain ⟨h1, h2⟩ := ih (min b (entry res x.1 x.2))
        refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ht
        · exact Nat.le_trans h1 (Nat.min_le_right _ _)
        · exact h2 a ht
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (hgen arcs _).1
    · exact (hgen arcs _).2 a ht

private theorem getElem_zip_tail {α : Type*} (l : List α) {i : ℕ}
    (hi : i < (l.zip l.tail).length) :
    (l.zip l.tail)[i] =
      (l[i]'(by simp only [List.length_zip, List.length_tail] at hi; omega),
       l[i + 1]'(by simp only [List.length_zip, List.length_tail] at hi; omega)) := by
  cases l with
  | nil => simp only [List.tail_nil, List.zip_nil_right, List.length_nil, Nat.not_lt_zero] at hi
  | cons x t =>
    simp only [List.tail_cons, List.getElem_zip, List.getElem_cons_succ]

/-- Arcs of a duplicate-free path have no self-loops, no duplicates, and no antiparallel pairs. -/
private theorem nodup_zip_tail_props {path : List ℕ} (h : path.Nodup) :
    (path.zip path.tail).Nodup ∧
    (∀ a ∈ path.zip path.tail, a.1 ≠ a.2) ∧
    (∀ a ∈ path.zip path.tail, (a.2, a.1) ∉ path.zip path.tail) := by
  have hinj : ∀ {i j : ℕ} (hi : i < path.length) (hj : j < path.length),
      path[i] = path[j] → i = j := fun {i j} hi hj heq =>
    Fin.mk.inj (List.nodup_iff_injective_get.mp h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
  have h1 : ∀ a ∈ path.zip path.tail, a.1 ≠ a.2 := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [getElem_zip_tail path hi]
    intro heq
    have := hinj (by simp only [List.length_zip, List.length_tail] at hi; omega)
      (by simp only [List.length_zip, List.length_tail] at hi; omega) heq
    omega
  have h2 : (path.zip path.tail).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.get_eq_getElem, getElem_zip_tail path hi, getElem_zip_tail path hj,
      Prod.mk.injEq] at heq
    have hi' : i < path.length := by simp only [List.length_zip, List.length_tail] at hi; omega
    have hj' : j < path.length := by simp only [List.length_zip, List.length_tail] at hj; omega
    exact Fin.ext (hinj hi' hj' heq.left)
  have h3 : ∀ a ∈ path.zip path.tail, (a.2, a.1) ∉ path.zip path.tail := fun a ha hrev => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hrev
    rw [getElem_zip_tail path hi, getElem_zip_tail path hj] at hjeq
    have hji := hinj (by simp only [List.length_zip, List.length_tail] at hj; omega)
      (by simp only [List.length_zip, List.length_tail] at hi; omega) (Prod.mk.inj hjeq).1
    have hij := hinj (by simp only [List.length_zip, List.length_tail] at hj; omega)
      (by simp only [List.length_zip, List.length_tail] at hi; omega) (Prod.mk.inj hjeq).2
    omega
  exact ⟨h2, h1, h3⟩

/-- One arc-augmentation step of `augment`. -/
@[expose] def augmentArcStep (b : ℕ) (r : List (List ℕ)) (a : ℕ × ℕ) : List (List ℕ) :=
  modifyEntry (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 (· + b)

/-- `augment` preserves matrix shape. -/
theorem augment_shape (res : List (List ℕ)) (path : List ℕ) :
    (augment res path).map List.length = res.map List.length := by
  unfold augment
  have hgen : ∀ (l : List (ℕ × ℕ)) (r : List (List ℕ)) (b : ℕ),
      (l.foldl (augmentArcStep b) r).map List.length = r.map List.length := by
    intro l
    induction l with
    | nil => intro r _; rfl
    | cons a t ih =>
      intro r b
      rw [List.foldl_cons, ih, augmentArcStep, modifyEntry_shape, modifyEntry_shape]
  exact hgen _ _ _

private theorem augmentArcStep_entry_add_le (r : List (List ℕ)) (b : ℕ) (a : ℕ × ℕ)
    (hne : a.1 ≠ a.2) (hb : b ≤ entry r a.1 a.2) (u w : ℕ) :
    entry (augmentArcStep b r a) u w + entry (augmentArcStep b r a) w u ≤
      entry r u w + entry r w u := by
  unfold augmentArcStep
  by_cases h1 : (u, w) = (a.1, a.2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have hne1 : (a.1, a.2) ≠ (a.2, a.1) := fun h => hne (Prod.mk.inj h).1
    have hne2 : (a.2, a.1) ≠ (a.1, a.2) := Ne.symm hne1
    rw [entry_modifyEntry_ne _ _ _ _ hne1, entry_modifyEntry_sub_self]
    have hadd := entry_modifyEntry_add_self_le (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 b
    rw [entry_modifyEntry_ne _ _ _ _ hne2] at hadd
    omega
  · by_cases h2 : (w, u) = (a.1, a.2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have hne1 : (a.1, a.2) ≠ (a.2, a.1) := fun h => hne (Prod.mk.inj h).1
      have hne2 : (a.2, a.1) ≠ (a.1, a.2) := Ne.symm hne1
      rw [entry_modifyEntry_ne _ _ _ _ hne1, entry_modifyEntry_sub_self]
      have hadd := entry_modifyEntry_add_self_le (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 b
      rw [entry_modifyEntry_ne _ _ _ _ hne2] at hadd
      omega
    · have h1' : (u, w) ≠ (a.2, a.1) := fun h => h2 (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
      have h2' : (w, u) ≠ (a.2, a.1) := fun h => h1 (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
      rw [entry_modifyEntry_ne _ _ _ _ h1', entry_modifyEntry_ne _ _ _ _ h1,
        entry_modifyEntry_ne _ _ _ _ h2', entry_modifyEntry_ne _ _ _ _ h2]
      exact Nat.le_refl _

private theorem foldl_augmentArcStep_entry_add_le (b : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (r : List (List ℕ)),
      l.Nodup →
      (∀ a ∈ l, a.1 ≠ a.2) →
      (∀ a ∈ l, (a.2, a.1) ∉ l) →
      (∀ a ∈ l, b ≤ entry r a.1 a.2) →
      ∀ u w, entry (l.foldl (augmentArcStep b) r) u w +
        entry (l.foldl (augmentArcStep b) r) w u ≤ entry r u w + entry r w u
  | [], r, _, _, _, _, u, w => Nat.le_refl _
  | a :: t, r, hnd, hne, hrev, hb, u, w => by
    rw [List.foldl_cons]
    have ha_ne : a.1 ≠ a.2 := hne a List.mem_cons_self
    have ha_b : b ≤ entry r a.1 a.2 := hb a List.mem_cons_self
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have harev_not_t : (a.2, a.1) ∉ t := fun h =>
      hrev a List.mem_cons_self (List.mem_cons_of_mem _ h)
    have hstep_b : ∀ x ∈ t, b ≤ entry (augmentArcStep b r a) x.1 x.2 := by
      intro x hx
      have hx1 : (x.1, x.2) ≠ (a.1, a.2) := fun h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hxa : x = a := Prod.ext h1 h2
        exact ha_not_t (hxa ▸ hx)
      have hx2 : (x.1, x.2) ≠ (a.2, a.1) := fun h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hxa : x = (a.2, a.1) := Prod.ext h1 h2
        exact harev_not_t (hxa ▸ hx)
      rw [augmentArcStep, entry_modifyEntry_ne _ _ _ _ hx2, entry_modifyEntry_ne _ _ _ _ hx1]
      exact hb x (List.mem_cons_of_mem _ hx)
    have hih := foldl_augmentArcStep_entry_add_le b t (augmentArcStep b r a) ht_nd
      (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      (fun x hx hmem => hrev x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hmem))
      hstep_b u w
    exact Nat.le_trans hih (augmentArcStep_entry_add_le r b a ha_ne ha_b u w)

/-- Augmenting along a duplicate-free path never increases `res(u, w) + res(w, u)`. -/
theorem augment_entry_add_le (res : List (List ℕ)) (path : List ℕ) (h : path.Nodup) (u w : ℕ) :
    entry (augment res path) u w + entry (augment res path) w u ≤
      entry res u w + entry res w u := by
  obtain ⟨hnd, hne, hrev⟩ := nodup_zip_tail_props h
  exact foldl_augmentArcStep_entry_add_le (bottleneck res path) (path.zip path.tail) res
    hnd hne hrev (bottleneck_le res path) u w

/-- `augmentStep` preserves matrix shape. -/
theorem augmentStep_shape (s t : ℕ) (res : List (List ℕ)) :
    (augmentStep s t res).map List.length = res.map List.length := by
  unfold augmentStep
  cases h : (search res s).pathTo res.length s t with
  | none => rfl
  | some path => exact augment_shape res path

/-- `augmentStep` never increases `res(u, w) + res(w, u)`. -/
theorem augmentStep_entry_add_le (s t : ℕ) (res : List (List ℕ)) (u w : ℕ) :
    entry (augmentStep s t res) u w + entry (augmentStep s t res) w u ≤
      entry res u w + entry res w u := by
  unfold augmentStep
  cases h : (search res s).pathTo res.length s t with
  | none => exact Nat.le_refl _
  | some path => exact augment_entry_add_le res path (search_pathTo_nodup res res.length s t h) u w

/-- Iterating `augmentStep` preserves matrix shape. -/
theorem iterate_augmentStep_shape (s t : ℕ) (cap : List (List ℕ)) (k : ℕ) :
    ((augmentStep s t)^[k] cap).map List.length = cap.map List.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', augmentStep_shape, ih]

/-- Iterating `augmentStep` never increases `res(u, w) + res(w, u)`. -/
theorem iterate_augmentStep_entry_add_le (s t : ℕ) (cap : List (List ℕ)) (k u w : ℕ) :
    entry ((augmentStep s t)^[k] cap) u w + entry ((augmentStep s t)^[k] cap) w u ≤
      entry cap u w + entry cap w u := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.le_trans (augmentStep_entry_add_le s t _ u w) ih

/-- `maxFlowResidual` preserves matrix shape. -/
theorem maxFlowResidual_shape (cap : List (List ℕ)) (s t : ℕ) :
    (maxFlowResidual cap s t).map List.length = cap.map List.length :=
  iterate_augmentStep_shape s t cap _

/-- `maxFlowResidual` never increases `res(u, w) + res(w, u)`. -/
theorem maxFlowResidual_entry_add_le (cap : List (List ℕ)) (s t u w : ℕ) :
    entry (maxFlowResidual cap s t) u w + entry (maxFlowResidual cap s t) w u ≤
      entry cap u w + entry cap w u :=
  iterate_augmentStep_entry_add_le s t cap _ u w

end Papers.arxiv_2608_30945.PolyTime

end
