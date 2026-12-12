/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GraphOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Flow.Augment
import Papers.arxiv_2608_30945.Flow.EdmondsKarp

/-!
# Correctness of the terminal matching routine

Proves the correctness and completeness of `terminalMatching` in
`Papers.arxiv_2608_30945.Algorithm.GraphOps`, which finds a matching from candidate pre-terminals
`ps` to terminals `ts` saturating `ts` via a maximum flow in the standard unit-capacity bipartite
flow network ([CLRS2009], Section 26.3).

## Main definitions

* `IsTerminalMatching`: predicate characterizing a matching `M : List (ℕ × ℕ)` from `ps` to `ts`
  in `adj` that saturates `ts` in order.

## Main results

* `terminalMatching_spec`: any `some M` returned by `terminalMatching` satisfies
  `IsTerminalMatching`.
* `terminalMatching_isSome`: whenever a terminal matching exists, `terminalMatching` returns
  `some _`.

## References

* [CLRS2009] T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open MaxFlow Cslib.Algorithms.Lean.MaxFlow

/-- `M` is a matching from `ps` to `ts` in `adj` that saturates `ts` in order: its second
components are `ts`, its first components are pairwise distinct vertices in `ps`, and every pair
`(p, t) ∈ M` is an edge of `adj`. -/
structure IsTerminalMatching (adj : List (List ℕ)) (ps ts : List ℕ) (M : List (ℕ × ℕ)) :
    Prop where
  /-- The second components of `M` are the terminals `ts` in order. -/
  map_snd : M.map Prod.snd = ts
  /-- The matched vertices of `ps` are pairwise distinct. -/
  nodup_fst : (M.map Prod.fst).Nodup
  /-- Every matched first component lies in `ps`. -/
  fst_mem : ∀ pt ∈ M, pt.1 ∈ ps
  /-- Every matched pair `(p, t)` is a directed edge of `adj`. -/
  is_edge : ∀ pt ∈ M, pt.2 ∈ adj.getD pt.1 []

section Helpers

/-- Indicator sum over a list is `0` when no element satisfies the predicate. -/
private theorem sum_map_ite_eq_zero {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) (h : ∀ x ∈ l, ¬ P x) :
    (l.map fun x => if P x then f x else 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ite_eq_right (h a List.mem_cons_self), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Indicator sum of `1` over a duplicate-free list equals `1` if the target belongs to the list
and `0` otherwise. -/
private theorem sum_map_ite_one_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (a : α) : (l.map fun x => if x = a then 1 else 0).sum = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
  | cons b rest ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hb_not, hrest⟩ := hl
    simp only [List.map_cons, List.sum_cons, ih hrest]
    by_cases hba : b = a
    · subst hba
      simp only [List.mem_cons, true_or, hb_not, ↓reduceIte, Nat.add_zero]
    · have hab : a ≠ b := Ne.symm hba
      simp only [hba, hab, List.mem_cons, false_or, ↓reduceIte, Nat.zero_add]

/-- Indicator sum of `1` over a list is positive iff some element satisfies the predicate. -/
private theorem pos_sum_map_ite_one_iff {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    0 < (l.map fun x => if P x then 1 else 0).sum ↔ ∃ x ∈ l, P x := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.lt_irrefl, List.not_mem_nil, false_and,
      exists_false]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte]
      exact ⟨fun _ => ⟨a, List.mem_cons_self, ha⟩, fun _ => by omega⟩
    · simp only [ha, ↓reduceIte, Nat.zero_add, ih]
      constructor
      · rintro ⟨x, hx, hPx⟩; exact ⟨x, List.mem_cons_of_mem a hx, hPx⟩
      · rintro ⟨x, hx, hPx⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd hPx ha
        · exact ⟨x, hmem, hPx⟩

/-- Mapping a list over `flatMap` and summing equals summing the inner mapped sums. -/
private theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

/-- Specification of `List.mapM` pairing each element `t` with `g t`. -/
private theorem mapM_pair_spec {α β : Type*} (l : List β) (g : β → Option α)
    {M : List (α × β)} (h : l.mapM (fun t => (g t).map (·, t)) = some M) :
    M.map Prod.snd = l ∧ ∀ pt ∈ M, g pt.2 = some pt.1 := by
  induction l generalizing M with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hmem => absurd hmem List.not_mem_nil⟩
  | cons t rest ih =>
    simp only [List.mapM_cons, bind] at h
    cases hg : g t with
    | none => simp only [hg, Option.map_none, Option.bind_none, reduceCtorEq] at h
    | some p =>
      simp only [hg, Option.map_some, Option.bind_some] at h
      cases hrest : rest.mapM (fun t => (g t).map (·, t)) with
      | none => simp only [hrest, Option.bind_none, reduceCtorEq] at h
      | some M' =>
        simp only [hrest, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hsnd, hall⟩ := ih hrest
        refine ⟨by simp only [List.map_cons, hsnd], fun pt hpt => ?_⟩
        rcases List.mem_cons.mp hpt with rfl | hmem
        · exact hg
        · exact hall pt hmem

/-- `List.mapM` on `Option` returns `some` whenever every element maps to `some`. -/
private theorem mapM_option_isSome {α β : Type*} (l : List α) (g : α → Option β)
    (h : ∀ x ∈ l, (g x).isSome) : (l.mapM g).isSome := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
    simp only [List.mapM_cons, hb, hbs, bind, Option.bind_some, pure, Option.isSome_some]

/-- Number of elements of `Fin m` whose value belongs to a duplicate-free list `l` with all entries
`< m`. -/
private theorem card_filter_mem_list {m : ℕ} {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ x ∈ l, x < m) :
    (Finset.univ.filter fun u : Fin m => u.1 ∈ l).card = l.length := by
  induction l with
  | nil => simp only [List.not_mem_nil, Finset.filter_false, Finset.card_empty, List.length_nil]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha_not, hrest⟩ := hl
    have ha_lt : a < m := hlt a List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x < m := fun x hx => hlt x (List.mem_cons_of_mem a hx)
    let aFin : Fin m := ⟨a, ha_lt⟩
    have hset : (Finset.univ.filter fun u : Fin m => u.1 ∈ a :: rest) =
        insert aFin (Finset.univ.filter fun u : Fin m => u.1 ∈ rest) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_cons,
        Fin.ext_iff, aFin]
    have hnot : aFin ∉ Finset.univ.filter (fun u : Fin m => u.1 ∈ rest) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, aFin]
      exact ha_not
    rw [hset, Finset.card_insert_of_notMem hnot, ih hrest hrest_lt, List.length_cons]

/-- If a sum of values bounded above by `1` over a finite set `S` is at least `S.card`, then every
element of `S` attains `1`. -/
private theorem eq_one_of_sum_ge_card {α : Type*} {S : Finset α} {g : α → ℕ}
    (hle : ∀ x ∈ S, g x ≤ 1) (hge : S.card ≤ ∑ x ∈ S, g x) {a : α} (ha : a ∈ S) :
    g a = 1 := by
  classical
  have hga := hle a ha
  by_contra hne
  have hzero : g a = 0 := by omega
  have hsum : ∑ x ∈ S, g x = ∑ x ∈ S.erase a, g x := by
    rw [← Finset.add_sum_erase S g ha, hzero, zero_add]
  have hbound : ∑ x ∈ S.erase a, g x ≤ (S.erase a).card := by
    calc ∑ x ∈ S.erase a, g x
        ≤ ∑ _x ∈ S.erase a, 1 := Finset.sum_le_sum fun x hx => hle x (Finset.mem_of_mem_erase hx)
      _ = (S.erase a).card := by simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
  omega

end Helpers

section NetworkProperties

/-- Arc list constructed by `terminalMatching`. -/
private def matchingArcs (adj : List (List ℕ)) (ps ts : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let n := adj.length
  ps.map (fun p => (n, p, 1)) ++
    ps.flatMap (fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)) ++
    ts.map (fun t => (t, n + 1, 1))

/-- Capacity matrix constructed by `terminalMatching`. -/
private def matchingCap (adj : List (List ℕ)) (ps ts : List ℕ) : List (List ℕ) :=
  matrixOfArcs (adj.length + 2) (matchingArcs adj ps ts)

/-- Every positive entry of `matchingCap` comes from one of the three layers `{n} → ps`,
`ps → ts` along an edge of `adj`, or `ts → {n + 1}`. -/
private theorem pos_entry_matchingCap_cases {adj : List (List ℕ)} {ps ts : List ℕ}
    {u w : ℕ} (hu : u < adj.length + 2) (hw : w < adj.length + 2)
    (hpos : 0 < entry (matchingCap adj ps ts) u w) :
    (u = adj.length ∧ w ∈ ps) ∨
      (u ∈ ps ∧ w ∈ ts ∧ w ∈ adj.getD u []) ∨
      (u ∈ ts ∧ w = adj.length + 1) := by
  unfold matchingCap matchingArcs at hpos
  rw [entry_matrixOfArcs _ hu hw, List.map_append, List.sum_append, List.map_append,
    List.sum_append] at hpos
  have hcase : 0 < ((ps.map fun p => (adj.length, p, 1)).map
        fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum ∨
      0 < ((ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
        fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum ∨
      0 < ((ts.map fun t => (t, adj.length + 1, 1)).map
        fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum := by omega
  rcases hcase with h1 | h2 | h3
  · rw [List.map_map] at h1
    obtain ⟨p, hp, hu1, hw1⟩ := (pos_sum_map_ite_one_iff ps
      (fun p => adj.length = u ∧ p = w)).mp h1
    exact Or.inl ⟨hu1.symm, hw1 ▸ hp⟩
  · rw [sum_map_flatMap] at h2
    have hex : ∃ p ∈ ps, 0 < ((((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
        fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum := by
      by_contra hno
      push Not at hno
      have hzero : (ps.map fun p =>
          ((((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
            fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum).sum = 0 :=
        List.sum_eq_zero_iff.mpr (by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact Nat.eq_zero_of_le_zero (hno p hp))
      omega
    obtain ⟨p, hp, h2'⟩ := hex
    rw [List.map_map] at h2'
    obtain ⟨t, ht, hpu, htw⟩ := (pos_sum_map_ite_one_iff ((adj.getD p []).filter (· ∈ ts))
      (fun t => p = u ∧ t = w)).mp h2'
    rw [List.mem_filter, decide_eq_true_eq] at ht
    subst hpu; subst htw
    exact Or.inr (Or.inl ⟨hp, ht.right, ht.left⟩)
  · rw [List.map_map] at h3
    obtain ⟨t, ht, htu, hwn⟩ := (pos_sum_map_ite_one_iff ts
      (fun t => t = u ∧ adj.length + 1 = w)).mp h3
    exact Or.inr (Or.inr ⟨htu ▸ ht, hwn.symm⟩)

/-- Source-layer capacities when `ps` is duplicate-free and all entries are `< adj.length`. -/
private theorem entry_matchingCap_source {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {w : ℕ} (hw : w < adj.length + 2) :
    entry (matchingCap adj ps ts) adj.length w = if w ∈ ps then 1 else 0 := by
  unfold matchingCap matchingArcs
  rw [entry_matrixOfArcs _ (by omega) hw, List.map_append, List.sum_append, List.map_append,
    List.sum_append]
  have hmid : ((ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
      fun a => if a.1 = adj.length ∧ a.2.1 = w then a.2.2 else 0).sum = 0 := by
    apply sum_map_ite_eq_zero
    intro a ha ⟨h1, _⟩
    obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha'
    have := hps_lt p hp
    omega
  have hsink : ((ts.map fun t => (t, adj.length + 1, 1)).map
      fun a => if a.1 = adj.length ∧ a.2.1 = w then a.2.2 else 0).sum = 0 := by
    apply sum_map_ite_eq_zero
    intro a ha ⟨h1, _⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have := hts_lt t ht
    omega
  rw [hmid, hsink, Nat.add_zero, List.map_map]
  have hsrc : (ps.map ((fun a : ℕ × ℕ × ℕ => if a.1 = adj.length ∧ a.2.1 = w then a.2.2 else 0) ∘
      fun p => (adj.length, p, 1))) = ps.map (fun p => if p = w then 1 else 0) := by
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, true_and]
  rw [hsrc, sum_map_ite_one_of_nodup hps w]

/-- Source-layer capacity is at least `1` for every `p ∈ ps` (without requiring `ps.Nodup`). -/
private theorem one_le_entry_matchingCap_source {adj : List (List ℕ)} {ps ts : List ℕ}
    {p : ℕ} (hp : p ∈ ps) (hp_lt : p < adj.length) :
    1 ≤ entry (matchingCap adj ps ts) adj.length p := by
  unfold matchingCap matchingArcs
  rw [entry_matrixOfArcs _ (by omega) (by omega), List.map_append, List.sum_append,
    List.map_append, List.sum_append, List.map_map]
  have hpos : 0 < (ps.map fun x => if adj.length = adj.length ∧ x = p then 1 else 0).sum :=
    (pos_sum_map_ite_one_iff ps (fun x => adj.length = adj.length ∧ x = p)).mpr
      ⟨p, hp, rfl, rfl⟩
  have hsrc : (ps.map ((fun a : ℕ × ℕ × ℕ => if a.1 = adj.length ∧ a.2.1 = p then a.2.2 else 0) ∘
      fun x => (adj.length, x, 1))) =
      ps.map (fun x => if adj.length = adj.length ∧ x = p then 1 else 0) :=
    List.map_congr_left fun _ _ => rfl
  rw [hsrc]
  omega

/-- Middle-layer capacity is at least `1` for every valid edge `(p, t)` with `p ∈ ps`, `t ∈ ts`. -/
private theorem one_le_entry_matchingCap_mid {adj : List (List ℕ)} {ps ts : List ℕ}
    {p t : ℕ} (hp : p ∈ ps) (ht : t ∈ ts) (hedge : t ∈ adj.getD p [])
    (hp_lt : p < adj.length) (ht_lt : t < adj.length) :
    1 ≤ entry (matchingCap adj ps ts) p t := by
  unfold matchingCap matchingArcs
  rw [entry_matrixOfArcs _ (by omega) (by omega), List.map_append, List.sum_append,
    List.map_append, List.sum_append, sum_map_flatMap]
  have hinner : 0 < ((((adj.getD p []).filter (· ∈ ts)).map fun x => (p, x, 1)).map
      fun a => if a.1 = p ∧ a.2.1 = t then a.2.2 else 0).sum := by
    rw [List.map_map]
    exact (pos_sum_map_ite_one_iff ((adj.getD p []).filter (· ∈ ts))
      (fun x => p = p ∧ x = t)).mpr ⟨t, List.mem_filter.mpr ⟨hedge, decide_eq_true ht⟩, rfl, rfl⟩
  have hle : ((((adj.getD p []).filter (· ∈ ts)).map fun x => (p, x, 1)).map
        fun a => if a.1 = p ∧ a.2.1 = t then a.2.2 else 0).sum ≤
      (ps.map fun q => ((((adj.getD q []).filter (· ∈ ts)).map fun x => (q, x, 1)).map
        fun a => if a.1 = p ∧ a.2.1 = t then a.2.2 else 0).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hp)
  omega

/-- Sink-layer capacities when `ts` is duplicate-free and all entries are `< adj.length`. -/
private theorem entry_matchingCap_sink {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {u : ℕ} (hu : u < adj.length + 2) :
    entry (matchingCap adj ps ts) u (adj.length + 1) = if u ∈ ts then 1 else 0 := by
  unfold matchingCap matchingArcs
  rw [entry_matrixOfArcs _ hu (by omega), List.map_append, List.sum_append, List.map_append,
    List.sum_append]
  have hsrc : ((ps.map fun p => (adj.length, p, 1)).map
      fun a => if a.1 = u ∧ a.2.1 = adj.length + 1 then a.2.2 else 0).sum = 0 := by
    apply sum_map_ite_eq_zero
    intro a ha ⟨_, h2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    dsimp only at h2
    have := hps_lt p hp
    omega
  have hmid : ((ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
      fun a => if a.1 = u ∧ a.2.1 = adj.length + 1 then a.2.2 else 0).sum = 0 := by
    apply sum_map_ite_eq_zero
    intro a ha ⟨_, h2⟩
    obtain ⟨p, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha'
    dsimp only at h2
    have := hts_lt t (of_decide_eq_true (List.mem_filter.mp ht).right)
    omega
  rw [hsrc, hmid, Nat.zero_add, List.map_map]
  have hsink : (ts.map ((fun a : ℕ × ℕ × ℕ =>
        if a.1 = u ∧ a.2.1 = adj.length + 1 then a.2.2 else 0) ∘
      fun t => (t, adj.length + 1, 1))) = ts.map (fun t => if t = u then 1 else 0) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, and_true]
  rw [hsink, sum_map_ite_one_of_nodup hts u]

/-- No arc enters `p ∈ ps` except from the source `adj.length`. -/
private theorem entry_matchingCap_in_ps_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hdisj : List.Disjoint ps ts) (hps_lt : ∀ p ∈ ps, p < adj.length)
    {u p : ℕ} (hu : u < adj.length + 2) (hp : p ∈ ps) (hne : u ≠ adj.length) :
    entry (matchingCap adj ps ts) u p = 0 := by
  by_contra hnz
  have hp_lt := hps_lt p hp
  rcases pos_entry_matchingCap_cases hu (by omega) (Nat.pos_of_ne_zero hnz) with
    ⟨rfl, _⟩ | ⟨_, hpts, _⟩ | ⟨_, hpeq⟩
  · exact hne rfl
  · exact hdisj hp hpts
  · omega

/-- No arc leaves `t ∈ ts` except to the sink `adj.length + 1`. -/
private theorem entry_matchingCap_out_ts_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hdisj : List.Disjoint ps ts) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {t w : ℕ} (hw : w < adj.length + 2) (ht : t ∈ ts) (hne : w ≠ adj.length + 1) :
    entry (matchingCap adj ps ts) t w = 0 := by
  by_contra hnz
  have ht_lt := hts_lt t ht
  rcases pos_entry_matchingCap_cases (by omega) hw (Nat.pos_of_ne_zero hnz) with
    ⟨hteq, _⟩ | ⟨htps, _, _⟩ | ⟨_, rfl⟩
  · omega
  · exact hdisj htps ht
  · exact hne rfl

/-- No arc leaves the sink `adj.length + 1`. -/
private theorem entry_matchingCap_out_sink_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {w : ℕ} (hw : w < adj.length + 2) :
    entry (matchingCap adj ps ts) (adj.length + 1) w = 0 := by
  by_contra hnz
  rcases pos_entry_matchingCap_cases (by omega) hw (Nat.pos_of_ne_zero hnz) with
    ⟨heq, _⟩ | ⟨hmem, _, _⟩ | ⟨hmem, _⟩
  · omega
  · have := hps_lt _ hmem; omega
  · have := hts_lt _ hmem; omega

end NetworkProperties

section FlowConstruction

/-- Every second component of a pair in a terminal matching belongs to `ts`. -/
private theorem snd_mem_of_isTerminalMatching {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : IsTerminalMatching adj ps ts M) {pt : ℕ × ℕ} (hpt : pt ∈ M) :
    pt.2 ∈ ts :=
  hM.map_snd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩

/-- Arc flow function induced by a terminal matching `M`. -/
private def matchingFlowFun (n : ℕ) (ts : List ℕ) (M : List (ℕ × ℕ)) (u w : ℕ) : ℕ :=
  if u = n ∧ w ∈ M.map Prod.fst then 1
  else if (u, w) ∈ M then 1
  else if u ∈ ts ∧ w = n + 1 then 1
  else 0

/-- Flow conservation for `matchingFlowFun` at a matched first vertex `v ∈ M.map Prod.fst`. -/
private theorem matchingFlowFun_conserve_fst {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : IsTerminalMatching adj ps ts M) (hdisj : List.Disjoint ps ts)
    (hts_lt : ∀ t ∈ ts, t < adj.length) {s : Fin (matchingCap adj ps ts).length}
    (hs : s.1 = adj.length) {v : Fin (matchingCap adj ps ts).length}
    (hv_lt : v.1 < adj.length) (hv_fst : v.1 ∈ M.map Prod.fst) :
    ∑ u : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M u.1 v.1 =
      ∑ w : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M v.1 w.1 := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  obtain ⟨⟨p0, t0⟩, hmem, hp0⟩ := List.mem_map.mp hv_fst
  dsimp only at hp0
  have hv_ps : v.1 ∈ ps := hp0 ▸ hM.fst_mem (p0, t0) hmem
  have hv_nots : v.1 ∉ ts := hdisj hv_ps
  have ht0_ts : t0 ∈ ts := by rw [← hM.map_snd]; exact List.mem_map.mpr ⟨(p0, t0), hmem, rfl⟩
  have ht0_lt : t0 < (matchingCap adj ps ts).length := by have := hts_lt t0 ht0_ts; omega
  have hin : ∑ u : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M u.1 v.1 =
      1 := by
    rw [Finset.sum_eq_single s]
    · unfold matchingFlowFun; rw [ite_eq_left ⟨hs, hv_fst⟩]
    · intro u _ hus
      unfold matchingFlowFun
      have h1 : ¬(u.1 = adj.length ∧ v.1 ∈ M.map Prod.fst) :=
        fun h => hus (Fin.ext (h.left.trans hs.symm))
      have h2 : (u.1, v.1) ∉ M := fun h => hv_nots (snd_mem_of_isTerminalMatching hM h)
      have h3 : ¬(u.1 ∈ ts ∧ v.1 = adj.length + 1) := fun h => by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    · intro h; exact absurd (Finset.mem_univ s) h
  let tFin : Fin (matchingCap adj ps ts).length := ⟨t0, ht0_lt⟩
  have hout : ∑ w : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M v.1 w.1 =
      1 := by
    rw [Finset.sum_eq_single tFin]
    · unfold matchingFlowFun
      have h1 : ¬(v.1 = adj.length ∧ tFin.1 ∈ M.map Prod.fst) := fun h => by omega
      have h2 : (v.1, tFin.1) ∈ M := by dsimp only [tFin]; rwa [← hp0]
      rw [ite_eq_right h1, ite_eq_left h2]
    · intro w _ hwt
      unfold matchingFlowFun
      have h1 : ¬(v.1 = adj.length ∧ w.1 ∈ M.map Prod.fst) := fun h => by omega
      have h2 : (v.1, w.1) ∉ M := fun hmem' => by
        have hnod := hM.nodup_fst
        have hpw : (p0, w.1) ∈ M := hp0 ▸ hmem'
        have hne : (p0, w.1) ≠ (p0, t0) := fun h => hwt (Fin.ext (Prod.mk.inj h).right)
        have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnod)).mp hnod
        exact hne (hinj _ hpw _ hmem rfl)
      have h3 : ¬(v.1 ∈ ts ∧ w.1 = adj.length + 1) := fun h => hv_nots h.left
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    · intro h; exact absurd (Finset.mem_univ tFin) h
  rw [hin, hout]

/-- Flow conservation for `matchingFlowFun` at a terminal `v ∈ ts`. -/
private theorem matchingFlowFun_conserve_ts {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : IsTerminalMatching adj ps ts M) (hts : ts.Nodup)
    (hps_lt : ∀ p ∈ ps, p < adj.length) {t : Fin (matchingCap adj ps ts).length}
    (ht : t.1 = adj.length + 1) {v : Fin (matchingCap adj ps ts).length}
    (hv_lt : v.1 < adj.length) (hv_notfst : v.1 ∉ M.map Prod.fst) (hv_ts : v.1 ∈ ts) :
    ∑ u : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M u.1 v.1 =
      ∑ w : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M v.1 w.1 := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hmem_snd : v.1 ∈ M.map Prod.snd := by rwa [hM.map_snd]
  obtain ⟨⟨p0, t0⟩, hmem, ht0⟩ := List.mem_map.mp hmem_snd
  dsimp only at ht0
  have hp0_lt : p0 < (matchingCap adj ps ts).length := by
    have := hps_lt p0 (hM.fst_mem (p0, t0) hmem); omega
  let pFin : Fin (matchingCap adj ps ts).length := ⟨p0, hp0_lt⟩
  have hin : ∑ u : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M u.1 v.1 =
      1 := by
    rw [Finset.sum_eq_single pFin]
    · unfold matchingFlowFun
      have h1 : ¬(pFin.1 = adj.length ∧ v.1 ∈ M.map Prod.fst) := fun h => hv_notfst h.right
      have h2 : (pFin.1, v.1) ∈ M := by dsimp only [pFin]; rwa [← ht0]
      rw [ite_eq_right h1, ite_eq_left h2]
    · intro u _ hup
      unfold matchingFlowFun
      have h1 : ¬(u.1 = adj.length ∧ v.1 ∈ M.map Prod.fst) := fun h => hv_notfst h.right
      have h2 : (u.1, v.1) ∉ M := fun hmem' => by
        have hnod_snd : (M.map Prod.snd).Nodup := hM.map_snd.symm ▸ hts
        have hmem'' : (u.1, t0) ∈ M := ht0 ▸ hmem'
        have hne : (u.1, t0) ≠ (p0, t0) := fun h => hup (Fin.ext (Prod.mk.inj h).left)
        have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd hnod_snd)).mp hnod_snd
        exact hne (hinj _ hmem'' _ hmem rfl)
      have h3 : ¬(u.1 ∈ ts ∧ v.1 = adj.length + 1) := fun h => by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    · intro h; exact absurd (Finset.mem_univ pFin) h
  have hout : ∑ w : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M v.1 w.1 =
      1 := by
    rw [Finset.sum_eq_single t]
    · unfold matchingFlowFun
      have h1 : ¬(v.1 = adj.length ∧ t.1 ∈ M.map Prod.fst) := fun h => by omega
      have h2 : (v.1, t.1) ∉ M := fun h => hv_notfst (List.mem_map.mpr ⟨(v.1, t.1), h, rfl⟩)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨hv_ts, ht⟩]
    · intro w _ hwt
      unfold matchingFlowFun
      have h1 : ¬(v.1 = adj.length ∧ w.1 ∈ M.map Prod.fst) := fun h => by omega
      have h2 : (v.1, w.1) ∉ M := fun h => hv_notfst (List.mem_map.mpr ⟨(v.1, w.1), h, rfl⟩)
      have h3 : ¬(v.1 ∈ ts ∧ w.1 = adj.length + 1) := fun h => hwt (Fin.ext (h.right.trans ht.symm))
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hin, hout]

/-- Flow conservation for `matchingFlowFun` at any vertex neither matched in `ps` nor in `ts`. -/
private theorem matchingFlowFun_conserve_other {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : IsTerminalMatching adj ps ts M)
    {v : Fin (matchingCap adj ps ts).length} (hv_lt : v.1 < adj.length)
    (hv_notfst : v.1 ∉ M.map Prod.fst) (hv_notts : v.1 ∉ ts) :
    ∑ u : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M u.1 v.1 =
      ∑ w : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M v.1 w.1 := by
  have hin : ∑ u : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M u.1 v.1 =
      0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold matchingFlowFun
    have h1 : ¬(u.1 = adj.length ∧ v.1 ∈ M.map Prod.fst) := fun h => hv_notfst h.right
    have h2 : (u.1, v.1) ∉ M := fun h => hv_notts (snd_mem_of_isTerminalMatching hM h)
    have h3 : ¬(u.1 ∈ ts ∧ v.1 = adj.length + 1) := fun h => by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have hout : ∑ w : Fin (matchingCap adj ps ts).length, matchingFlowFun adj.length ts M v.1 w.1 =
      0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    unfold matchingFlowFun
    have h1 : ¬(v.1 = adj.length ∧ w.1 ∈ M.map Prod.fst) := fun h => by omega
    have h2 : (v.1, w.1) ∉ M := fun h => hv_notfst (List.mem_map.mpr ⟨(v.1, w.1), h, rfl⟩)
    have h3 : ¬(v.1 ∈ ts ∧ w.1 = adj.length + 1) := fun h => hv_notts h.left
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  rw [hin, hout]

/-- A terminal matching `M` induces a feasible unit flow on the matching network. -/
private def matchingToFlow {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : IsTerminalMatching adj ps ts M) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (s t : Fin (matchingCap adj ps ts).length)
    (hs : s.1 = adj.length) (ht : t.1 = adj.length + 1) :
    (network (matchingCap adj ps ts) s t).Flow where
  toFun u w := matchingFlowFun adj.length ts M u.1 w.1
  le_cap u w := by
    have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
    dsimp only [network]
    unfold matchingFlowFun
    split_ifs with h1 h2 h3
    · obtain ⟨hu_eq, hw⟩ := h1
      obtain ⟨pt, hpt, hpt1⟩ := List.mem_map.mp hw
      have hp := hM.fst_mem pt hpt
      rw [hu_eq, ← hpt1]
      exact one_le_entry_matchingCap_source hp (hps_lt pt.1 hp)
    · have hp : u.1 ∈ ps := hM.fst_mem (u.1, w.1) h2
      have hwt : w.1 ∈ ts := snd_mem_of_isTerminalMatching hM h2
      exact one_le_entry_matchingCap_mid hp hwt (hM.is_edge (u.1, w.1) h2)
        (hps_lt u.1 hp) (hts_lt w.1 hwt)
    · rw [h3.right, entry_matchingCap_sink hts hps_lt hts_lt (by omega), ite_eq_left h3.left]
    · exact Nat.zero_le _
  conserve v hvs hvt := by
    have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
    have hv_lt : v.1 < adj.length := by
      have h1 : v.1 ≠ adj.length := fun h => hvs (Fin.ext (h.trans hs.symm))
      have h2 : v.1 ≠ adj.length + 1 := fun h => hvt (Fin.ext (h.trans ht.symm))
      omega
    by_cases hv_fst : v.1 ∈ M.map Prod.fst
    · exact matchingFlowFun_conserve_fst hM hdisj hts_lt hs hv_lt hv_fst
    · by_cases hv_ts : v.1 ∈ ts
      · exact matchingFlowFun_conserve_ts hM hts hps_lt ht hv_lt hv_fst hv_ts
      · exact matchingFlowFun_conserve_other hM hv_lt hv_fst hv_ts

end FlowConstruction

section SpecAndCompleteness

/-- In any feasible flow on the matching network, total outflow from `p ∈ ps` is at most `1`. -/
private theorem sum_out_le_one_of_mem_ps {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {s t : Fin (matchingCap adj ps ts).length}
    (hs : s.1 = adj.length) (ht : t.1 = adj.length + 1)
    (f : (network (matchingCap adj ps ts) s t).Flow)
    {p : Fin (matchingCap adj ps ts).length} (hp : p.1 ∈ ps) :
    ∑ w : Fin (matchingCap adj ps ts).length, f p w ≤ 1 := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hp_lt : p.1 < adj.length := hps_lt p.1 hp
  have hps_ne : p ≠ s := fun h => by have := congrArg Fin.val h; omega
  have hpt_ne : p ≠ t := fun h => by have := congrArg Fin.val h; omega
  rw [← f.conserve p hps_ne hpt_ne]
  rw [Finset.sum_eq_single s]
  · have hle : f s p ≤ entry (matchingCap adj ps ts) s.1 p.1 := f.le_cap s p
    rw [hs, entry_matchingCap_source hps hps_lt hts_lt (by omega), ite_eq_left hp] at hle
    exact hle
  · intro u _ hus
    have hune : u.1 ≠ adj.length := fun h => hus (Fin.ext (h.trans hs.symm))
    have h0 := entry_matchingCap_in_ps_eq_zero hdisj hps_lt (by omega) hp hune
    have hle : f u p ≤ entry (matchingCap adj ps ts) u.1 p.1 := f.le_cap u p
    omega
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Every feasible flow on the matching network has value equal to the total flow entering `t`. -/
private theorem flow_value_eq_sum_in_sink {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {s t : Fin (matchingCap adj ps ts).length}
    (hs : s.1 = adj.length) (ht : t.1 = adj.length + 1)
    (f : (network (matchingCap adj ps ts) s t).Flow) :
    f.value = ∑ u : Fin (matchingCap adj ps ts).length, (f u t : ℤ) := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hst : s ≠ t := fun h => by have := congrArg Fin.val h; omega
  let S : Finset (Fin (matchingCap adj ps ts).length) := Finset.univ.erase t
  have hcut : (network (matchingCap adj ps ts) s t).IsCut S :=
    ⟨Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩, Finset.notMem_erase t _⟩
  rw [f.value_eq_netFlow_across_cut hcut]
  have hsdiff : Finset.univ \ S = {t} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, not_and,
      not_true_eq_false, imp_false, not_not, Finset.mem_singleton, S]
  rw [hsdiff]
  have hout : (∑ u ∈ S, ∑ v ∈ ({t} : Finset _), (f v u : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Finset.sum_singleton]
    have h0 := entry_matchingCap_out_sink_eq_zero hps_lt hts_lt (w := u.1) (by omega)
    have hle : f t u ≤ entry (matchingCap adj ps ts) t.1 u.1 := f.le_cap t u
    rw [ht] at hle
    have : f t u = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hout, sub_zero]
  have htt : f t t = 0 := by
    have h0 := entry_matchingCap_out_sink_eq_zero hps_lt hts_lt (w := adj.length + 1) (by omega)
    have hle : f t t ≤ entry (matchingCap adj ps ts) t.1 t.1 := f.le_cap t t
    rw [ht] at hle
    omega
  have hsum : (∑ u ∈ S, ∑ v ∈ ({t} : Finset _), (f u v : ℤ)) =
      ∑ u ∈ S, (f u t : ℤ) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_singleton _ _
  rw [hsum, ← Finset.add_sum_erase Finset.univ (fun u => (f u t : ℤ)) (Finset.mem_univ t),
    htt, Nat.cast_zero, zero_add]

/-- The flow constructed from a terminal matching `M` has value `ts.length`. -/
private theorem value_matchingToFlow {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : IsTerminalMatching adj ps ts M) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (s t : Fin (matchingCap adj ps ts).length)
    (hs : s.1 = adj.length) (ht : t.1 = adj.length + 1) :
    (matchingToFlow hM hts hdisj hps_lt hts_lt s t hs ht).value = (ts.length : ℤ) := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  rw [flow_value_eq_sum_in_sink hps_lt hts_lt hs ht]
  have hterm : ∀ u : Fin (matchingCap adj ps ts).length,
      (matchingToFlow hM hts hdisj hps_lt hts_lt s t hs ht u t : ℤ) =
        if u.1 ∈ ts then (1 : ℤ) else 0 := by
    intro u
    dsimp only [matchingToFlow, matchingFlowFun]
    have h1 : ¬(u.1 = adj.length ∧ t.1 ∈ M.map Prod.fst) := by
      intro ⟨_, hmem⟩
      obtain ⟨pt, hpt, hpt1⟩ := List.mem_map.mp hmem
      have := hps_lt pt.1 (hM.fst_mem pt hpt)
      omega
    have h2 : (u.1, t.1) ∉ M := by
      intro hmem
      have hts_t : t.1 ∈ ts := snd_mem_of_isTerminalMatching hM hmem
      have := hts_lt t.1 hts_t
      omega
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hu : u.1 ∈ ts
    · rw [ite_eq_left ⟨hu, ht⟩, ite_eq_left hu, Nat.cast_one]
    · rw [ite_eq_right (fun h => hu h.left), ite_eq_right hu, Nat.cast_zero]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun u : Fin (matchingCap adj ps ts).length => u.1 ∈ ts).card =
      ts.length :=
    card_filter_mem_list hts (fun x hx => by have := hts_lt x hx; omega)
  rw [hcard]

/-- In a flow of value at least `ts.length`, every terminal `x ∈ ts` sends `1` unit of flow to the
sink `t`. -/
private theorem sink_flow_eq_one_of_value_ge {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {s t : Fin (matchingCap adj ps ts).length}
    (hs : s.1 = adj.length) (ht : t.1 = adj.length + 1)
    (f : (network (matchingCap adj ps ts) s t).Flow) (hf_ge : (ts.length : ℤ) ≤ f.value)
    {xF : Fin (matchingCap adj ps ts).length} (hx : xF.1 ∈ ts) :
    f xF t = 1 := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  let S_ts : Finset (Fin (matchingCap adj ps ts).length) := Finset.univ.filter fun u => u.1 ∈ ts
  have hcard : S_ts.card = ts.length :=
    card_filter_mem_list hts (fun y hy => by have := hts_lt y hy; omega)
  have hval_sum : f.value = ((∑ u ∈ S_ts, f u t : ℕ) : ℤ) := by
    rw [flow_value_eq_sum_in_sink hps_lt hts_lt hs ht f, Nat.cast_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ S_ts) fun u _ hu_not => ?_
    have hu_nots : u.1 ∉ ts := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, S_ts] using hu_not
    have h0 : entry (matchingCap adj ps ts) u.1 (adj.length + 1) = 0 := by
      rw [entry_matchingCap_sink hts hps_lt hts_lt (by omega), ite_eq_right hu_nots]
    have hle : f u t ≤ entry (matchingCap adj ps ts) u.1 t.1 := f.le_cap u t
    rw [ht] at hle
    have : f u t = 0 := by omega
    rw [this, Nat.cast_zero]
  have hsum_ge : S_ts.card ≤ ∑ u ∈ S_ts, f u t := by
    rw [hcard]; exact Int.ofNat_le.mp (hval_sum ▸ hf_ge)
  have hle_one : ∀ u ∈ S_ts, f u t ≤ 1 := by
    intro u hu
    have hu_ts : u.1 ∈ ts := (Finset.mem_filter.mp hu).right
    have hle : f u t ≤ entry (matchingCap adj ps ts) u.1 t.1 := f.le_cap u t
    rw [ht, entry_matchingCap_sink hts hps_lt hts_lt (by omega), ite_eq_left hu_ts] at hle
    exact hle
  exact eq_one_of_sum_ge_card hle_one hsum_ge (Finset.mem_filter.mpr ⟨Finset.mem_univ xF, hx⟩)

/-- In a flow of value at least `ts.length`, every terminal `x ∈ ts` receives positive flow from
some vertex `p ∈ ps`. -/
private theorem exists_pos_flow_to_terminal {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {s t : Fin (matchingCap adj ps ts).length}
    (hs : s.1 = adj.length) (ht : t.1 = adj.length + 1)
    (f : (network (matchingCap adj ps ts) s t).Flow) (hf_ge : (ts.length : ℤ) ≤ f.value)
    {x : ℕ} (hx : x ∈ ts) :
    ∃ (pF xF : Fin (matchingCap adj ps ts).length),
      pF.1 ∈ ps ∧ xF.1 = x ∧ 0 < f pF xF := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hx_lt : x < adj.length := hts_lt x hx
  let xF : Fin (matchingCap adj ps ts).length := ⟨x, by omega⟩
  have hxF_val : xF.1 = x := rfl
  have hfx_one : f xF t = 1 :=
    sink_flow_eq_one_of_value_ge hts hps_lt hts_lt hs ht f hf_ge hx
  have hxs : xF ≠ s := fun h => by have := congrArg Fin.val h; rw [hxF_val] at this; omega
  have hxt : xF ≠ t := fun h => by have := congrArg Fin.val h; rw [hxF_val] at this; omega
  have hin_one : ∑ u : Fin (matchingCap adj ps ts).length, f u xF = 1 := by
    rw [f.conserve xF hxs hxt, Finset.sum_eq_single t]
    · exact hfx_one
    · intro w _ hwt
      have hwne : w.1 ≠ adj.length + 1 := fun h => hwt (Fin.ext (h.trans ht.symm))
      have h0 := entry_matchingCap_out_ts_eq_zero hdisj hts_lt (w := w.1) (by omega) hx hwne
      have hle : f xF w ≤ entry (matchingCap adj ps ts) xF.1 w.1 := f.le_cap xF w
      rw [hxF_val] at hle
      omega
    · intro h; exact absurd (Finset.mem_univ t) h
  have hex_u : ∃ u : Fin (matchingCap adj ps ts).length, 0 < f u xF := by
    by_contra hno
    push Not at hno
    have : ∑ u : Fin (matchingCap adj ps ts).length, f u xF = 0 :=
      Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hno u)
    omega
  obtain ⟨u, hfu_pos⟩ := hex_u
  have hcap_pos : 0 < entry (matchingCap adj ps ts) u.1 x := by
    have hle : f u xF ≤ entry (matchingCap adj ps ts) u.1 xF.1 := f.le_cap u xF
    rw [hxF_val] at hle
    omega
  have hu_ps : u.1 ∈ ps := by
    rcases pos_entry_matchingCap_cases (by omega) (by omega) hcap_pos with
      ⟨_, hxp⟩ | ⟨hups, _, _⟩ | ⟨_, hxeq⟩
    · exact absurd hx (hdisj hxp)
    · exact hups
    · omega
  exact ⟨u, xF, hu_ps, rfl, hfu_pos⟩

/-- Every pair `(p, t)` chosen by `terminalMatching` carries positive flow in the maximum flow `f`
associated with `maxFlowResidual`. -/
private theorem mem_matching_pos_flow {adj : List (List ℕ)} {ps ts : List ℕ}
    (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {s t : Fin (matchingCap adj ps ts).length}
    (f : (network (matchingCap adj ps ts) s t).Flow)
    (hres : ∀ u w : Fin (matchingCap adj ps ts).length,
      entry (maxFlowResidual (matchingCap adj ps ts) adj.length (adj.length + 1)) u w + f u w =
        entry (matchingCap adj ps ts) u w + f w u)
    {pt : ℕ × ℕ} (hpt_ts : pt.2 ∈ ts)
    (hfpt : (ps.find? fun p => 0 < flowOn (matchingCap adj ps ts)
      (maxFlowResidual (matchingCap adj ps ts) adj.length (adj.length + 1)) p pt.2) = some pt.1) :
    pt.1 ∈ ps ∧ ∃ (pF tF : Fin (matchingCap adj ps ts).length),
      pF.1 = pt.1 ∧ tF.1 = pt.2 ∧ 0 < f pF tF := by
  have hlen : (matchingCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hpt_ps : pt.1 ∈ ps := List.mem_of_find?_eq_some hfpt
  have hdec := List.find?_some (p := fun p => decide (0 < flowOn (matchingCap adj ps ts)
    (maxFlowResidual (matchingCap adj ps ts) adj.length (adj.length + 1)) p pt.2)) hfpt
  have hflow_pos : 0 < flowOn (matchingCap adj ps ts)
      (maxFlowResidual (matchingCap adj ps ts) adj.length (adj.length + 1)) pt.1 pt.2 :=
    of_decide_eq_true hdec
  let pF : Fin (matchingCap adj ps ts).length := ⟨pt.1, by have := hps_lt pt.1 hpt_ps; omega⟩
  let tF : Fin (matchingCap adj ps ts).length := ⟨pt.2, by have := hts_lt pt.2 hpt_ts; omega⟩
  have hanti : entry (matchingCap adj ps ts) tF pF = 0 := by
    have hp_lt := hps_lt pt.1 hpt_ps
    exact entry_matchingCap_out_ts_eq_zero hdisj hts_lt
      (by dsimp only [pF]; omega) hpt_ts (by dsimp only [pF]; omega)
  have hfeq : flowOn (matchingCap adj ps ts)
      (maxFlowResidual (matchingCap adj ps ts) adj.length (adj.length + 1)) pF tF = f pF tF :=
    flowOn_eq_of_residual f (hres pF tF) hanti
  exact ⟨hpt_ps, pF, tF, rfl, rfl, hfeq ▸ hflow_pos⟩

/-- Any `some M` returned by `terminalMatching adj ps ts` is a valid terminal matching from `ps`
to `ts` in `adj`. -/
theorem terminalMatching_spec {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hM : terminalMatching adj ps ts = some M) :
    IsTerminalMatching adj ps ts M := by
  let cap := matchingCap adj ps ts
  let res := maxFlowResidual cap adj.length (adj.length + 1)
  have hlen : cap.length = adj.length + 2 := length_matrixOfArcs _ _
  have hsq : IsSquare cap := isSquare_matrixOfArcs _ _
  let s : Fin cap.length := ⟨adj.length, by omega⟩
  let t : Fin cap.length := ⟨adj.length + 1, by omega⟩
  have hst : s ≠ t := fun h => by have := congrArg Fin.val h; dsimp only [s, t] at this; omega
  obtain ⟨f, _, hres⟩ := exists_isMaxFlow_maxFlowResidual hsq hst
  obtain ⟨hsnd, hfind⟩ := mapM_pair_spec ts (fun x => ps.find? fun p => 0 < flowOn cap res p x) hM
  have hmem_pos : ∀ pt ∈ M, pt.1 ∈ ps ∧ pt.2 ∈ ts ∧
      ∃ (pF tF : Fin cap.length), pF.1 = pt.1 ∧ tF.1 = pt.2 ∧ 0 < f pF tF := by
    intro pt hpt
    have hpt_ts : pt.2 ∈ ts := by rw [← hsnd]; exact List.mem_map.mpr ⟨pt, hpt, rfl⟩
    obtain ⟨hpt_ps, hex⟩ := mem_matching_pos_flow hdisj hps_lt hts_lt f hres hpt_ts (hfind pt hpt)
    exact ⟨hpt_ps, hpt_ts, hex⟩
  refine ⟨hsnd, ?_, fun pt hpt => (hmem_pos pt hpt).left, fun pt hpt => ?_⟩
  · have hpair_snd : M.Pairwise fun a b => a.2 ≠ b.2 := List.pairwise_map.mp (hsnd.symm ▸ hts)
    have hpair_fst : M.Pairwise fun a b => a.1 ≠ b.1 := by
      refine hpair_snd.imp_of_mem fun {a b} ha hb hab hfst => ?_
      obtain ⟨ha_ps, _, paF, taF, hpa, hta, hfa⟩ := hmem_pos a ha
      obtain ⟨_, _, pbF, tbF, hpb, htb, hfb⟩ := hmem_pos b hb
      have hp_eq : paF = pbF := Fin.ext (hpa.trans (hfst.trans hpb.symm))
      have ht_ne : taF ≠ tbF := fun h => hab (hta.symm.trans ((congrArg Fin.val h).trans htb))
      have hsum_le : ∑ w : Fin cap.length, f paF w ≤ 1 :=
        sum_out_le_one_of_mem_ps hps hdisj hps_lt hts_lt rfl rfl f (hpa.symm ▸ ha_ps)
      have hpair_le : f paF taF + f paF tbF ≤ ∑ w : Fin cap.length, f paF w := by
        have h1 := Finset.sum_le_sum_of_subset (Finset.subset_univ ({taF, tbF} : Finset _))
          (f := fun w => f paF w)
        rwa [Finset.sum_pair ht_ne] at h1
      rw [← hp_eq] at hfb
      omega
    exact List.pairwise_map.mpr hpair_fst
  · obtain ⟨hpt_ps, hpt_ts, pF, tF, hpa, hta, hfpos⟩ := hmem_pos pt hpt
    have hcap_pos : 0 < entry cap pt.1 pt.2 := by
      have hle : f pF tF ≤ entry cap pF.1 tF.1 := f.le_cap pF tF
      rw [hpa, hta] at hle; omega
    have hpt1_lt : pt.1 < adj.length := hps_lt pt.1 hpt_ps
    have hpt2_lt : pt.2 < adj.length := hts_lt pt.2 hpt_ts
    rcases pos_entry_matchingCap_cases (by omega) (by omega) hcap_pos with
      ⟨_, _⟩ | ⟨_, _, hedge⟩ | ⟨_, _⟩
    · omega
    · exact hedge
    · omega

/-- If some terminal matching from `ps` to `ts` exists in `adj`, then `terminalMatching adj ps ts`
succeeds (`isSome`). -/
theorem terminalMatching_isSome {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hex : ∃ M, IsTerminalMatching adj ps ts M) :
    (terminalMatching adj ps ts).isSome := by
  obtain ⟨M, hM⟩ := hex
  let cap := matchingCap adj ps ts
  let res := maxFlowResidual cap adj.length (adj.length + 1)
  have hlen : cap.length = adj.length + 2 := length_matrixOfArcs _ _
  have hsq : IsSquare cap := isSquare_matrixOfArcs _ _
  let s : Fin cap.length := ⟨adj.length, by omega⟩
  let t : Fin cap.length := ⟨adj.length + 1, by omega⟩
  have hst : s ≠ t := fun h => by have := congrArg Fin.val h; dsimp only [s, t] at this; omega
  obtain ⟨f, hf_max, hres⟩ := exists_isMaxFlow_maxFlowResidual hsq hst
  have hf_ge : (ts.length : ℤ) ≤ f.value := by
    rw [← value_matchingToFlow hM hts hdisj hps_lt hts_lt s t rfl rfl]
    exact hf_max (matchingToFlow hM hts hdisj hps_lt hts_lt s t rfl rfl)
  refine mapM_option_isSome ts
    (fun x => (ps.find? fun p => 0 < flowOn cap res p x).map (·, x)) fun x hx => ?_
  obtain ⟨u, xF, hu_ps, hxF, hfu_pos⟩ :=
    exists_pos_flow_to_terminal hts hdisj hps_lt hts_lt rfl rfl f hf_ge hx
  have hanti : entry cap xF u = 0 := by
    have hu_lt := hps_lt u.1 hu_ps
    rw [hxF]
    exact entry_matchingCap_out_ts_eq_zero hdisj hts_lt (by omega) hx (by omega)
  have hflow_pos : 0 < flowOn cap res u.1 x := by
    have heq := flowOn_eq_of_residual f (hres u xF) hanti
    rw [hxF] at heq
    rwa [heq]
  have hfind_some : (ps.find? fun p => 0 < flowOn cap res p x).isSome := by
    rw [List.find?_isSome]
    exact ⟨u.1, hu_ps, decide_eq_true hflow_pos⟩
  obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp hfind_some
  simp only [hp0, Option.map_some, Option.isSome_some]

end SpecAndCompleteness

section NonVacuity

/-- Non-vacuity witness for `IsTerminalMatching`, `terminalMatching_spec`, and
`terminalMatching_isSome` on a 4-vertex bipartite graph with two pre-terminals `{0, 1}` and two
terminals `{2, 3}`. -/
example :
    let adj : List (List ℕ) := [[2, 3], [2], [], []]
    let ps : List ℕ := [0, 1]
    let ts : List ℕ := [2, 3]
    ps.Nodup ∧ ts.Nodup ∧ List.Disjoint ps ts ∧
      (∀ p ∈ ps, p < adj.length) ∧ (∀ t ∈ ts, t < adj.length) ∧
      ∃ M, IsTerminalMatching adj ps ts M ∧ (terminalMatching adj ps ts).isSome := by
  have hps : ([0, 1] : List ℕ).Nodup := by decide
  have hts : ([2, 3] : List ℕ).Nodup := by decide
  have hdisj : List.Disjoint ([0, 1] : List ℕ) [2, 3] := by
    intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    omega
  have hps_lt : ∀ p ∈ ([0, 1] : List ℕ), p < ([[2, 3], [2], [], []] : List (List ℕ)).length := by
    decide
  have hts_lt : ∀ t ∈ ([2, 3] : List ℕ), t < ([[2, 3], [2], [], []] : List (List ℕ)).length := by
    decide
  have hM : IsTerminalMatching [[2, 3], [2], [], []] [0, 1] [2, 3] [(1, 2), (0, 3)] :=
    ⟨rfl, by decide, by decide, by decide⟩
  exact ⟨hps, hts, hdisj, hps_lt, hts_lt, [(1, 2), (0, 3)], hM,
    terminalMatching_isSome hts hdisj hps_lt hts_lt ⟨_, hM⟩⟩

end NonVacuity

end Papers.arxiv_2608_30945.Algorithm

end
