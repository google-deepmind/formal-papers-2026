/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Flow.MinCostNetwork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Flow.Augment

/-!
# Bipartite assignment flow networks

Shared properties of the three-layer bipartite flow network used both by
`GLWState.minCostSplitAssignment` (Algorithm 1, Proposition 3.6) and by `findAssignment` (proof
of Theorem 2):

* Source `n` has arcs `(n, v)` of capacity `w v` to each non-terminal `v ∈ nt`.
* Each eligible pair `(v, t)` (`v ∈ nt`, `t ∈ ts`, `pred v t = true`) has arc `(v, t)` of
  capacity `w v` and cost `crt v t`.
* Each terminal `t ∈ ts` with capacity `c_t` has arc `(t, n + 1)` of capacity `c_t` to sink
  `n + 1`.

Under `IsValidAssignNetwork` (`nt` and `ts` duplicate-free, disjoint, and `< n`, with
`cs.length = ts.length`), this file gives exact entry formulas for the capacity and cost matrices,
proves `NoAntiparallel`, and derives flow-value, conservation, and saturation identities for any
feasible flow on the network.
-/

public section

namespace Papers.arxiv_2608_30945.Assign

open MaxFlow Cslib.Algorithms.Lean.MaxFlow Finset

section Definitions

/-- Eligible non-terminal/terminal pairs `(v, t)` with `v ∈ nt`, `t ∈ ts`, and `pred v t = true`. -/
@[expose] def assignPairs (nt ts : List ℕ) (pred : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  nt.flatMap fun v => (ts.filter fun t => pred v t).map (v, ·)

/-- Capacity matrix of the three-layer assignment network on `n + 2` nodes (source `n`,
sink `n + 1`). -/
@[expose] def assignCap (n : ℕ) (nt ts cs : List ℕ) (w : ℕ → ℕ) (pred : ℕ → ℕ → Bool) :
    List (List ℕ) :=
  matrixOfArcs (n + 2)
    (nt.map (fun v => (n, v, w v)) ++
      (assignPairs nt ts pred).map (fun vt => (vt.1, vt.2, w vt.1)) ++
      (ts.zip cs).map (fun tc => (tc.1, n + 1, tc.2)))

/-- Cost matrix of the three-layer assignment network on `n + 2` nodes. -/
@[expose] def assignCost (n : ℕ) (nt ts : List ℕ) (pred : ℕ → ℕ → Bool) (crt : ℕ → ℕ → ℕ) :
    List (List ℕ) :=
  matrixOfArcs (n + 2)
    ((assignPairs nt ts pred).map fun vt => (vt.1, vt.2, crt vt.1 vt.2))

/-- Well-formedness of the vertex and capacity lists of an assignment network on `n` vertices. -/
structure IsValidAssignNetwork (n : ℕ) (nt ts cs : List ℕ) : Prop where
  /-- The non-terminal list is duplicate-free. -/
  nt_nodup : nt.Nodup
  /-- The terminal list is duplicate-free. -/
  ts_nodup : ts.Nodup
  /-- Non-terminals and terminals are disjoint. -/
  disj : List.Disjoint nt ts
  /-- Every non-terminal is `< n`. -/
  nt_lt : ∀ v ∈ nt, v < n
  /-- Every terminal is `< n`. -/
  ts_lt : ∀ t ∈ ts, t < n
  /-- There is one capacity per terminal. -/
  cs_length : cs.length = ts.length

/-- The source node `n` in `Fin (assignCap ...).length`. -/
@[expose] def srcNode {n : ℕ} {nt ts cs : List ℕ} {w : ℕ → ℕ} {pred : ℕ → ℕ → Bool} :
    Fin (assignCap n nt ts cs w pred).length :=
  ⟨n, by rw [assignCap, length_matrixOfArcs]; omega⟩

/-- The sink node `n + 1` in `Fin (assignCap ...).length`. -/
@[expose] def sinkNode {n : ℕ} {nt ts cs : List ℕ} {w : ℕ → ℕ} {pred : ℕ → ℕ → Bool} :
    Fin (assignCap n nt ts cs w pred).length :=
  ⟨n + 1, by rw [assignCap, length_matrixOfArcs]; omega⟩

end Definitions

section ListSumHelpers

/-- Indicator sum over a list is `0` when no element satisfies the predicate. -/
private theorem sum_map_ite_eq_zero {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) (h : ∀ x ∈ l, ¬ P x) :
    (l.map fun x => if P x then f x else 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ite_eq_right (h a List.mem_cons_self), Nat.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

/-- Indicator sum over a duplicate-free list evaluates `f` at the unique matching element,
or `0`. -/
private theorem sum_map_ite_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) (a : α) :
    (l.map fun x => if x = a then f x else 0).sum = if a ∈ l then f a else 0 := by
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

/-- Indicator sum over a zipped list `(ts.zip cs)` when `ts` is duplicate-free. -/
private theorem sum_zip_ite_of_nodup {ts cs : List ℕ} (hts : ts.Nodup)
    (hlen : cs.length = ts.length) (u : ℕ) :
    ((ts.zip cs).map fun tc => if tc.1 = u then tc.2 else 0).sum =
      if u ∈ ts then cs.getD (ts.idxOf u) 0 else 0 := by
  induction ts generalizing cs with
  | nil =>
    cases cs with
    | nil => simp only [List.zip_nil_left, List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons a ts' ih =>
    cases cs with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b cs' =>
      rw [List.nodup_cons] at hts
      obtain ⟨ha_not, hts'⟩ := hts
      have hlen' : cs'.length = ts'.length := by
        simp only [List.length_cons] at hlen; omega
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih hts' hlen']
      by_cases hau : a = u
      · subst hau
        simp only [List.mem_cons, true_or, ha_not, ↓reduceIte, Nat.add_zero, List.idxOf_cons_self,
          List.getD_cons_zero]
      · have hua : u ≠ a := Ne.symm hau
        have hidx : (a :: ts').idxOf u = ts'.idxOf u + 1 :=
          List.idxOf_cons_ne _ hau
        simp only [hau, hua, List.mem_cons, false_or, ↓reduceIte, Nat.zero_add, hidx,
          List.getD_cons_succ]

/-- Mapping a function over `flatMap` and summing equals summing the inner mapped sums. -/
private theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

/-- Indicator sum over `assignPairs` for a general pair weight `g`. -/
private theorem sum_pairs_ite_of_nodup {nt ts : List ℕ} (hnt : nt.Nodup) (hts : ts.Nodup)
    (pred : ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ) (u w : ℕ) :
    ((assignPairs nt ts pred).map fun vt =>
        if vt.1 = u ∧ vt.2 = w then g vt.1 vt.2 else 0).sum =
      if u ∈ nt ∧ w ∈ ts ∧ pred u w = true then g u w else 0 := by
  unfold assignPairs
  rw [sum_map_flatMap]
  have hinner : ∀ v : ℕ,
      (((ts.filter fun t => pred v t).map (v, ·)).map fun vt =>
          if vt.1 = u ∧ vt.2 = w then g vt.1 vt.2 else 0).sum =
        if v = u then (if w ∈ ts ∧ pred v w = true then g v w else 0) else 0 := by
    intro v
    rw [List.map_map]
    by_cases hvu : v = u
    · subst hvu
      have hcong : ((ts.filter fun t => pred v t).map
            ((fun vt : ℕ × ℕ => if vt.1 = v ∧ vt.2 = w then g vt.1 vt.2 else 0) ∘ (v, ·))) =
          (ts.filter fun t => pred v t).map (fun t => if t = w then g v t else 0) :=
        List.map_congr_left fun t _ => by simp only [Function.comp_apply, true_and]
      rw [hcong, sum_map_ite_of_nodup (hts.filter _) (fun t => g v t) w]
      simp only [List.mem_filter, ↓reduceIte]
    · simp only [hvu, ↓reduceIte]
      apply sum_map_ite_eq_zero (ts.filter fun t => pred v t) (fun t => v = u ∧ t = w)
      intro _ _ h; exact hvu h.left
  have houter : (nt.map fun v =>
        (((ts.filter fun t => pred v t).map (v, ·)).map fun vt =>
          if vt.1 = u ∧ vt.2 = w then g vt.1 vt.2 else 0).sum) =
      nt.map fun v => if v = u then (if w ∈ ts ∧ pred v w = true then g v w else 0) else 0 :=
    List.map_congr_left fun v _ => hinner v
  rw [houter, sum_map_ite_of_nodup hnt (fun v => if w ∈ ts ∧ pred v w = true then g v w else 0) u]
  by_cases hu : u ∈ nt <;> by_cases hw : w ∈ ts ∧ pred u w = true <;>
    simp only [hu, hw, and_self, and_false, false_and, ↓reduceIte]

/-- If `f x ≤ g x` on `S` and `∑ g ≤ ∑ f`, then `f = g` everywhere on `S`. -/
theorem eq_of_le_of_sum_le {α : Type*} {S : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ S, f x ≤ g x) (hsum : ∑ x ∈ S, g x ≤ ∑ x ∈ S, f x) {a : α} (ha : a ∈ S) :
    f a = g a := by
  classical
  have hrest : ∑ x ∈ S.erase a, f x ≤ ∑ x ∈ S.erase a, g x :=
    Finset.sum_le_sum fun x hx => hle x (Finset.mem_of_mem_erase hx)
  have hf := Finset.add_sum_erase S f ha
  have hg := Finset.add_sum_erase S g ha
  have hfa := hle a ha
  omega

/-- Summing a function over `List.range n` equals summing over `Fin n`. -/
theorem sum_map_range_eq_sum_fin (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.1 := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, univ_eq_empty, sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]
    rfl

/-- Summing a function over a duplicate-free list `l` of entries `< m` equals summing over the
matching filter of `Fin m`. -/
theorem sum_filter_fin_eq_list_map_sum {m : ℕ} {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ x ∈ l, x < m) (f : ℕ → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.1 ∈ l), f u.1 = (l.map f).sum := by
  rw [← List.sum_toFinset f hl]
  refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
  · intro u hu
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).right
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro x hx
    have hxm : x ∈ l := List.mem_toFinset.mp hx
    exact ⟨⟨x, hlt x hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm⟩, rfl⟩
  · intro _ _
    rfl

end ListSumHelpers

section MatrixProperties

variable {n : ℕ} {nt ts cs : List ℕ} {w : ℕ → ℕ} {pred : ℕ → ℕ → Bool} {crt : ℕ → ℕ → ℕ}

/-- `assignCap` has `n + 2` rows. -/
theorem length_assignCap : (assignCap n nt ts cs w pred).length = n + 2 :=
  length_matrixOfArcs _ _

/-- `assignCap` is square. -/
theorem isSquare_assignCap : IsSquare (assignCap n nt ts cs w pred) :=
  isSquare_matrixOfArcs _ _

/-- `assignCost` has `n + 2` rows. -/
theorem length_assignCost : (assignCost n nt ts pred crt).length = n + 2 :=
  length_matrixOfArcs _ _

/-- `assignCost` is square. -/
theorem isSquare_assignCost : IsSquare (assignCost n nt ts pred crt) :=
  isSquare_matrixOfArcs _ _

/-- `srcNode` and `sinkNode` are distinct. -/
theorem srcNode_ne_sinkNode :
    (srcNode (n := n) (nt := nt) (ts := ts) (cs := cs) (w := w) (pred := pred)) ≠
      sinkNode := by
  intro h
  have := congrArg Fin.val h
  dsimp only [srcNode, sinkNode] at this
  omega

/-- Membership characterization for `assignPairs`. -/
theorem mem_assignPairs {v t : ℕ} :
    (v, t) ∈ assignPairs nt ts pred ↔ v ∈ nt ∧ t ∈ ts ∧ pred v t = true := by
  unfold assignPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨v', hv', t', ⟨ht', hp⟩, rfl, rfl⟩
    exact ⟨hv', ht', hp⟩
  · rintro ⟨hv, ht, hp⟩
    exact ⟨v, hv, t, ⟨ht, hp⟩, rfl, rfl⟩

/-- Exact entry formula for `assignCap` at any in-bounds pair `(u, v)`. -/
theorem entry_assignCap (hv : IsValidAssignNetwork n nt ts cs) {u v : ℕ}
    (hu : u < n + 2) (hw : v < n + 2) :
    entry (assignCap n nt ts cs w pred) u v =
      (if u = n ∧ v ∈ nt then w v else 0) +
      (if u ∈ nt ∧ v ∈ ts ∧ pred u v = true then w u else 0) +
      (if u ∈ ts ∧ v = n + 1 then cs.getD (ts.idxOf u) 0 else 0) := by
  unfold assignCap
  rw [entry_matrixOfArcs _ hu hw, List.map_append, List.sum_append, List.map_append,
    List.sum_append]
  congr 1
  · congr 1
    · rw [List.map_map]
      by_cases hun : u = n
      · rw [hun]
        have hc : (nt.map ((fun a : ℕ × ℕ × ℕ => if a.1 = n ∧ a.2.1 = v then a.2.2 else 0) ∘
            fun x => (n, x, w x))) = nt.map fun x => if x = v then w x else 0 :=
          List.map_congr_left fun x _ => by simp only [Function.comp_apply, true_and]
        rw [hc, sum_map_ite_of_nodup hv.nt_nodup w v]
        simp only [true_and]
      · simp only [hun, false_and, ↓reduceIte]
        apply sum_map_ite_eq_zero nt (fun x => n = u ∧ x = v)
        intro _ _ h; exact hun h.left.symm
    · rw [List.map_map]
      exact sum_pairs_ite_of_nodup hv.nt_nodup hv.ts_nodup pred (fun a _ => w a) u v
  · rw [List.map_map]
    by_cases hvn : v = n + 1
    · rw [hvn]
      have hc : ((ts.zip cs).map ((fun a : ℕ × ℕ × ℕ =>
            if a.1 = u ∧ a.2.1 = n + 1 then a.2.2 else 0) ∘
          fun tc => (tc.1, n + 1, tc.2))) =
          (ts.zip cs).map fun tc => if tc.1 = u then tc.2 else 0 :=
        List.map_congr_left fun tc _ => by simp only [Function.comp_apply, and_true]
      rw [hc, sum_zip_ite_of_nodup hv.ts_nodup hv.cs_length u]
      simp only [and_true]
    · simp only [hvn, and_false, ↓reduceIte]
      apply sum_map_ite_eq_zero (ts.zip cs) (fun tc => tc.1 = u ∧ n + 1 = v)
      intro _ _ h; exact hvn h.right.symm

/-- Every positive entry of `assignCap` belongs to one of the three layers `{n} → nt`,
`nt → ts` (with `pred = true`), or `ts → {n + 1}`. -/
theorem pos_entry_assignCap_cases (hv : IsValidAssignNetwork n nt ts cs) {u v : ℕ}
    (hu : u < n + 2) (hw : v < n + 2)
    (hpos : 0 < entry (assignCap n nt ts cs w pred) u v) :
    (u = n ∧ v ∈ nt) ∨ (u ∈ nt ∧ v ∈ ts ∧ pred u v = true) ∨ (u ∈ ts ∧ v = n + 1) := by
  rw [entry_assignCap hv hu hw] at hpos
  by_cases h1 : u = n ∧ v ∈ nt
  · exact Or.inl h1
  · by_cases h2 : u ∈ nt ∧ v ∈ ts ∧ pred u v = true
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : u ∈ ts ∧ v = n + 1
      · exact Or.inr (Or.inr h3)
      · simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero] at hpos
        omega

/-- Source-layer capacity in `assignCap`. -/
theorem entry_assignCap_source (hv : IsValidAssignNetwork n nt ts cs) {v : ℕ} (hw : v < n + 2) :
    entry (assignCap n nt ts cs w pred) n v = if v ∈ nt then w v else 0 := by
  rw [entry_assignCap hv (by omega) hw]
  have h1 : n ∉ nt := fun h => by have := hv.nt_lt n h; omega
  have h2 : n ∉ ts := fun h => by have := hv.ts_lt n h; omega
  simp only [true_and, h1, h2, false_and, ↓reduceIte, Nat.add_zero]

/-- Middle-layer capacity in `assignCap` between `u ∈ nt` and `v ∈ ts`. -/
theorem entry_assignCap_mid (hv : IsValidAssignNetwork n nt ts cs) {u v : ℕ}
    (hu : u ∈ nt) (ht : v ∈ ts) :
    entry (assignCap n nt ts cs w pred) u v = if pred u v = true then w u else 0 := by
  have hult := hv.nt_lt u hu
  have hvlt := hv.ts_lt v ht
  rw [entry_assignCap hv (by omega) (by omega)]
  have h1 : ¬ (u = n ∧ v ∈ nt) := fun h => by omega
  have h3 : ¬ (u ∈ ts ∧ v = n + 1) := fun h => by omega
  simp only [h1, h3, hu, ht, true_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]

/-- Sink-layer capacity in `assignCap`. -/
theorem entry_assignCap_sink (hv : IsValidAssignNetwork n nt ts cs) {u : ℕ} (hu : u < n + 2) :
    entry (assignCap n nt ts cs w pred) u (n + 1) =
      if u ∈ ts then cs.getD (ts.idxOf u) 0 else 0 := by
  rw [entry_assignCap hv hu (by omega)]
  have h1 : n + 1 ∉ nt := fun h => by have := hv.nt_lt _ h; omega
  have h2 : n + 1 ∉ ts := fun h => by have := hv.ts_lt _ h; omega
  simp only [h1, h2, and_false, false_and, and_true, ↓reduceIte, Nat.zero_add]

/-- No arc enters the source `n`. -/
theorem entry_assignCap_in_source_eq_zero (hv : IsValidAssignNetwork n nt ts cs) {u : ℕ}
    (hu : u < n + 2) : entry (assignCap n nt ts cs w pred) u n = 0 := by
  by_contra hnz
  rcases pos_entry_assignCap_cases hv hu (by omega) (Nat.pos_of_ne_zero hnz) with
    ⟨_, hmem⟩ | ⟨_, hmem, _⟩ | ⟨_, heq⟩
  · have := hv.nt_lt n hmem; omega
  · have := hv.ts_lt n hmem; omega
  · omega

/-- No arc leaves the sink `n + 1`. -/
theorem entry_assignCap_out_sink_eq_zero (hv : IsValidAssignNetwork n nt ts cs) {v : ℕ}
    (hw : v < n + 2) : entry (assignCap n nt ts cs w pred) (n + 1) v = 0 := by
  by_contra hnz
  rcases pos_entry_assignCap_cases hv (by omega) hw (Nat.pos_of_ne_zero hnz) with
    ⟨heq, _⟩ | ⟨hmem, _, _⟩ | ⟨hmem, _⟩
  · omega
  · have := hv.nt_lt _ hmem; omega
  · have := hv.ts_lt _ hmem; omega

/-- No arc enters a non-terminal `v ∈ nt` except from source `n`. -/
theorem entry_assignCap_in_nt_eq_zero (hv : IsValidAssignNetwork n nt ts cs) {u v : ℕ}
    (hu : u < n + 2) (hvm : v ∈ nt) (hne : u ≠ n) :
    entry (assignCap n nt ts cs w pred) u v = 0 := by
  by_contra hnz
  have hvlt := hv.nt_lt v hvm
  rcases pos_entry_assignCap_cases hv hu (by omega) (Nat.pos_of_ne_zero hnz) with
    ⟨rfl, _⟩ | ⟨_, hvts, _⟩ | ⟨_, hveq⟩
  · exact hne rfl
  · exact hv.disj hvm hvts
  · omega

/-- No arc leaves a non-terminal `v ∈ nt` except to terminals `ts`. -/
theorem entry_assignCap_out_nt_eq_zero (hv : IsValidAssignNetwork n nt ts cs) {v u : ℕ}
    (hu : u < n + 2) (hvm : v ∈ nt) (hnot : u ∉ ts) :
    entry (assignCap n nt ts cs w pred) v u = 0 := by
  by_contra hnz
  have hvlt := hv.nt_lt v hvm
  rcases pos_entry_assignCap_cases hv (by omega) hu (Nat.pos_of_ne_zero hnz) with
    ⟨hveq, _⟩ | ⟨_, huts, _⟩ | ⟨hvts, _⟩
  · omega
  · exact hnot huts
  · exact hv.disj hvm hvts

/-- No arc enters a terminal `t ∈ ts` except from non-terminals `nt`. -/
theorem entry_assignCap_in_ts_eq_zero (hv : IsValidAssignNetwork n nt ts cs) {u t : ℕ}
    (hu : u < n + 2) (htm : t ∈ ts) (hnot : u ∉ nt) :
    entry (assignCap n nt ts cs w pred) u t = 0 := by
  by_contra hnz
  have htlt := hv.ts_lt t htm
  rcases pos_entry_assignCap_cases hv hu (by omega) (Nat.pos_of_ne_zero hnz) with
    ⟨_, htnt⟩ | ⟨hunt, _, _⟩ | ⟨_, hteq⟩
  · exact hv.disj htnt htm
  · exact hnot hunt
  · omega

/-- No arc leaves a terminal `t ∈ ts` except to sink `n + 1`. -/
theorem entry_assignCap_out_ts_eq_zero (hv : IsValidAssignNetwork n nt ts cs) {t u : ℕ}
    (hu : u < n + 2) (htm : t ∈ ts) (hne : u ≠ n + 1) :
    entry (assignCap n nt ts cs w pred) t u = 0 := by
  by_contra hnz
  have htlt := hv.ts_lt t htm
  rcases pos_entry_assignCap_cases hv (by omega) hu (Nat.pos_of_ne_zero hnz) with
    ⟨hteq, _⟩ | ⟨htnt, _, _⟩ | ⟨_, rfl⟩
  · omega
  · exact hv.disj htnt htm
  · exact hne rfl

/-- `assignCap` has no antiparallel positive-capacity arcs (its layers are strictly ordered). -/
theorem noAntiparallel_assignCap (hv : IsValidAssignNetwork n nt ts cs) :
    NoAntiparallel (assignCap n nt ts cs w pred) := by
  intro u v
  by_cases h1 : entry (assignCap n nt ts cs w pred) u v = 0
  · exact Or.inl h1
  · right
    by_contra h2
    have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
    have hu : u.1 < n + 2 := hlen ▸ u.2
    have hw : v.1 < n + 2 := hlen ▸ v.2
    rcases pos_entry_assignCap_cases hv hu hw (Nat.pos_of_ne_zero h1) with
      ⟨hu_eq, _⟩ | ⟨hunt, hvts, _⟩ | ⟨_, hv_eq⟩
    · rw [hu_eq] at h2
      exact h2 (entry_assignCap_in_source_eq_zero (w := w) (pred := pred) hv hw)
    · have := entry_assignCap_out_ts_eq_zero (w := w) (pred := pred) hv hu hvts
        (by have := hv.nt_lt _ hunt; omega)
      exact h2 this
    · rw [hv_eq] at h2
      exact h2 (entry_assignCap_out_sink_eq_zero (w := w) (pred := pred) hv hu)

/-- Exact entry formula for `assignCost` at any in-bounds pair `(u, v)`. -/
theorem entry_assignCost (hv : IsValidAssignNetwork n nt ts cs) {u v : ℕ}
    (hu : u < n + 2) (hw : v < n + 2) :
    entry (assignCost n nt ts pred crt) u v =
      if u ∈ nt ∧ v ∈ ts ∧ pred u v = true then crt u v else 0 := by
  unfold assignCost
  rw [entry_matrixOfArcs _ hu hw, List.map_map]
  exact sum_pairs_ite_of_nodup hv.nt_nodup hv.ts_nodup pred crt u v

/-- If `crt` is bounded by `C` on eligible pairs, every entry of `assignCost` is at most `C`. -/
theorem entry_assignCost_le (hv : IsValidAssignNetwork n nt ts cs) {C : ℕ}
    (hcrt : ∀ v ∈ nt, ∀ t ∈ ts, pred v t = true → crt v t ≤ C)
    (u v : Fin (assignCap n nt ts cs w pred).length) :
    entry (assignCost n nt ts pred crt) u v ≤ C := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  rw [entry_assignCost hv (hlen ▸ u.2) (hlen ▸ v.2)]
  split_ifs with h
  · obtain ⟨hu_nt, hv_ts, hpred⟩ := h
    exact hcrt u.1 hu_nt v.1 hv_ts hpred
  · exact Nat.zero_le C

end MatrixProperties

section FlowProperties

variable {n : ℕ} {nt ts cs : List ℕ} {w : ℕ → ℕ} {pred : ℕ → ℕ → Bool}

/-- The value of any flow on `assignCap` equals the total outflow from `srcNode` to `nt`. -/
theorem flow_value_eq_sum_nt (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow) :
    f.value =
      ((∑ v ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ nt),
        f srcNode v : ℕ) : ℤ) := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  unfold Network.Flow.value Network.Flow.netOut
  dsimp only [network]
  have hin : (∑ u : Fin (assignCap n nt ts cs w pred).length, (f u srcNode : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hu_lt : u.1 < n + 2 := hlen ▸ u.2
    have hle : f u srcNode ≤ entry (assignCap n nt ts cs w pred) u.1 n := f.le_cap u srcNode
    have h0 := entry_assignCap_in_source_eq_zero (w := w) (pred := pred) hv hu_lt
    have : f u srcNode = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hin, sub_zero, Nat.cast_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  have hunot : u.1 ∉ nt := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
  have hle : f srcNode u ≤ entry (assignCap n nt ts cs w pred) n u.1 := f.le_cap srcNode u
  rw [entry_assignCap_source hv (hlen ▸ u.2), ite_eq_right hunot] at hle
  have : f srcNode u = 0 := by omega
  rw [this, Nat.cast_zero]

/-- The value of any flow on `assignCap` equals the total inflow from `ts` to `sinkNode`. -/
theorem flow_value_eq_sum_ts (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow) :
    f.value =
      ((∑ t ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ ts),
        f t sinkNode : ℕ) : ℤ) := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  let S : Finset (Fin (assignCap n nt ts cs w pred).length) := Finset.univ.erase sinkNode
  have hcut : (network (assignCap n nt ts cs w pred) srcNode sinkNode).IsCut S :=
    ⟨Finset.mem_erase.mpr ⟨srcNode_ne_sinkNode, Finset.mem_univ _⟩, Finset.notMem_erase _ _⟩
  rw [f.value_eq_netFlow_across_cut hcut]
  have hsdiff : Finset.univ \ S = {sinkNode} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, not_and,
      not_true_eq_false, imp_false, not_not, Finset.mem_singleton, S]
  rw [hsdiff]
  have hout : (∑ u ∈ S, ∑ v ∈ ({sinkNode} : Finset _), (f v u : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Finset.sum_singleton]
    have hu_lt : u.1 < n + 2 := hlen ▸ u.2
    have hle : f sinkNode u ≤ entry (assignCap n nt ts cs w pred) (n + 1) u.1 := f.le_cap sinkNode u
    have h0 := entry_assignCap_out_sink_eq_zero (w := w) (pred := pred) hv hu_lt
    have : f sinkNode u = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hout, sub_zero]
  have hself : f sinkNode sinkNode = 0 := by
    have hle : f sinkNode sinkNode ≤ entry (assignCap n nt ts cs w pred) (n + 1) (n + 1) :=
      f.le_cap sinkNode sinkNode
    have h0 := entry_assignCap_out_sink_eq_zero (w := w) (pred := pred) hv (v := n + 1) (by omega)
    omega
  have hsum : (∑ u ∈ S, ∑ v ∈ ({sinkNode} : Finset _), (f u v : ℤ)) =
      ∑ u : Fin (assignCap n nt ts cs w pred).length, (f u sinkNode : ℤ) := by
    have h1 : (∑ u ∈ S, ∑ v ∈ ({sinkNode} : Finset _), (f u v : ℤ)) =
        ∑ u ∈ S, (f u sinkNode : ℤ) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_singleton _ _
    rw [h1, ← Finset.add_sum_erase Finset.univ (fun u => (f u sinkNode : ℤ)) (Finset.mem_univ _),
      hself, Nat.cast_zero, zero_add]
  rw [hsum, Nat.cast_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  have hunot : u.1 ∉ ts := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
  have hle : f u sinkNode ≤ entry (assignCap n nt ts cs w pred) u.1 (n + 1) := f.le_cap u sinkNode
  rw [entry_assignCap_sink hv (hlen ▸ u.2), ite_eq_right hunot] at hle
  have : f u sinkNode = 0 := by omega
  rw [this, Nat.cast_zero]

/-- Every feasible flow on `assignCap` has value at most the total supply `(nt.map w).sum`. -/
theorem flow_value_le_totalWeight (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow) :
    f.value ≤ ((nt.map w).sum : ℤ) := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  rw [flow_value_eq_sum_nt hv f]
  have hsum :
      ∑ v ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ nt),
        f srcNode v ≤ (nt.map w).sum := by
    rw [← sum_filter_fin_eq_list_map_sum (m := (assignCap n nt ts cs w pred).length) hv.nt_nodup
      (fun x hx => by have := hv.nt_lt x hx; omega) w]
    refine Finset.sum_le_sum fun v hvm => ?_
    have hvnt : v.1 ∈ nt := (Finset.mem_filter.mp hvm).right
    have hle : f srcNode v ≤ entry (assignCap n nt ts cs w pred) n v.1 := f.le_cap srcNode v
    rwa [entry_assignCap_source hv (hlen ▸ v.2), ite_eq_left hvnt] at hle
  exact Int.ofNat_le.mpr hsum

/-- A flow achieving total supply `(nt.map w).sum` saturates every source arc `(n, v)`. -/
theorem source_saturated_of_value_ge (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow)
    (hge : ((nt.map w).sum : ℤ) ≤ f.value)
    {v : Fin (assignCap n nt ts cs w pred).length} (hvm : v.1 ∈ nt) :
    f srcNode v = w v.1 := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  let S := Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ nt)
  have hle : ∀ u ∈ S, f srcNode u ≤ w u.1 := fun u hu => by
    have hunt : u.1 ∈ nt := (Finset.mem_filter.mp hu).right
    have hcap : f srcNode u ≤ entry (assignCap n nt ts cs w pred) n u.1 := f.le_cap srcNode u
    rwa [entry_assignCap_source hv (hlen ▸ u.2), ite_eq_left hunt] at hcap
  have hsum : ∑ u ∈ S, w u.1 ≤ ∑ u ∈ S, f srcNode u := by
    rw [sum_filter_fin_eq_list_map_sum hv.nt_nodup
      (fun x hx => by have := hv.nt_lt x hx; omega) w]
    exact Int.ofNat_le.mp (flow_value_eq_sum_nt hv f ▸ hge)
  exact eq_of_le_of_sum_le hle hsum (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvm⟩)

/-- A flow achieving total terminal capacity `cs.sum` saturates every sink arc `(t, n + 1)`. -/
theorem sink_saturated_of_value_ge (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow)
    (hge : (cs.sum : ℤ) ≤ f.value)
    {t : Fin (assignCap n nt ts cs w pred).length} (htm : t.1 ∈ ts) :
    f t sinkNode = cs.getD (ts.idxOf t.1) 0 := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  let S := Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ ts)
  have hle : ∀ u ∈ S, f u sinkNode ≤ cs.getD (ts.idxOf u.1) 0 := fun u hu => by
    have huts : u.1 ∈ ts := (Finset.mem_filter.mp hu).right
    have hcap : f u sinkNode ≤ entry (assignCap n nt ts cs w pred) u.1 (n + 1) :=
      f.le_cap u sinkNode
    rwa [entry_assignCap_sink hv (hlen ▸ u.2), ite_eq_left huts] at hcap
  have hcs_sum : ∑ u ∈ S, cs.getD (ts.idxOf u.1) 0 = cs.sum := by
    rw [sum_filter_fin_eq_list_map_sum hv.ts_nodup
      (fun x hx => by have := hv.ts_lt x hx; omega) (fun x => cs.getD (ts.idxOf x) 0)]
    have hmap : ts.map (fun x => cs.getD (ts.idxOf x) 0) = cs := by
      refine List.ext_getElem (by rw [List.length_map, hv.cs_length]) fun i hi _ => ?_
      have hi' : i < ts.length := by rwa [List.length_map] at hi
      rw [List.getElem_map, List.Nodup.idxOf_getElem hv.ts_nodup i hi',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv.cs_length.symm ▸ hi'),
        Option.getD_some]
    rw [hmap]
  have hsum : ∑ u ∈ S, cs.getD (ts.idxOf u.1) 0 ≤ ∑ u ∈ S, f u sinkNode := by
    rw [hcs_sum]
    exact Int.ofNat_le.mp (flow_value_eq_sum_ts hv f ▸ hge)
  exact eq_of_le_of_sum_le hle hsum (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htm⟩)

/-- By flow conservation at `v ∈ nt`, its total flow to terminals equals `f srcNode v`. -/
theorem sum_mid_out_eq_source (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow)
    {v : Fin (assignCap n nt ts cs w pred).length} (hvm : v.1 ∈ nt) :
    ∑ t ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ ts),
      f v t = f srcNode v := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  have hvlt := hv.nt_lt v.1 hvm
  have hvs : v ≠ srcNode := fun h => by
    have := congrArg Fin.val h; dsimp only [srcNode] at this; omega
  have hvt : v ≠ sinkNode := fun h => by
    have := congrArg Fin.val h; dsimp only [sinkNode] at this; omega
  have hout :
      ∑ t ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ ts),
        f v t = ∑ u : Fin (assignCap n nt ts cs w pred).length, f v u := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have hunot : u.1 ∉ ts := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
    have hle : f v u ≤ entry (assignCap n nt ts cs w pred) v.1 u.1 := f.le_cap v u
    have h0 := entry_assignCap_out_nt_eq_zero (w := w) (pred := pred) hv (hlen ▸ u.2) hvm hunot
    omega
  have hin : ∑ u : Fin (assignCap n nt ts cs w pred).length, f u v = f srcNode v := by
    rw [Finset.sum_eq_single srcNode]
    · intro u _ hus
      have hune : u.1 ≠ n := fun h => hus (Fin.ext h)
      have hle : f u v ≤ entry (assignCap n nt ts cs w pred) u.1 v.1 := f.le_cap u v
      have h0 := entry_assignCap_in_nt_eq_zero (w := w) (pred := pred) hv (hlen ▸ u.2) hvm hune
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hout, ← f.conserve v hvs hvt, hin]

/-- By flow conservation at `t ∈ ts`, its total flow from non-terminals equals `f t sinkNode`. -/
theorem sum_mid_in_eq_sink (hv : IsValidAssignNetwork n nt ts cs)
    (f : (network (assignCap n nt ts cs w pred) srcNode sinkNode).Flow)
    {t : Fin (assignCap n nt ts cs w pred).length} (htm : t.1 ∈ ts) :
    ∑ v ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ nt),
      f v t = f t sinkNode := by
  have hlen : (assignCap n nt ts cs w pred).length = n + 2 := length_assignCap
  have htlt := hv.ts_lt t.1 htm
  have hts_ne : t ≠ srcNode := fun h => by
    have := congrArg Fin.val h; dsimp only [srcNode] at this; omega
  have htt_ne : t ≠ sinkNode := fun h => by
    have := congrArg Fin.val h; dsimp only [sinkNode] at this; omega
  have hin :
      ∑ v ∈ Finset.univ.filter (fun u : Fin (assignCap n nt ts cs w pred).length => u.1 ∈ nt),
        f v t = ∑ u : Fin (assignCap n nt ts cs w pred).length, f u t := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have hunot : u.1 ∉ nt := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
    have hle : f u t ≤ entry (assignCap n nt ts cs w pred) u.1 t.1 := f.le_cap u t
    have h0 := entry_assignCap_in_ts_eq_zero (w := w) (pred := pred) hv (hlen ▸ u.2) htm hunot
    omega
  have hout : ∑ u : Fin (assignCap n nt ts cs w pred).length, f t u = f t sinkNode := by
    rw [Finset.sum_eq_single sinkNode]
    · intro u _ hut
      have hune : u.1 ≠ n + 1 := fun h => hut (Fin.ext h)
      have hle : f t u ≤ entry (assignCap n nt ts cs w pred) t.1 u.1 := f.le_cap t u
      have h0 := entry_assignCap_out_ts_eq_zero (w := w) (pred := pred) hv (hlen ▸ u.2) htm hune
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hin, f.conserve t hts_ne htt_ne, hout]

end FlowProperties

end Papers.arxiv_2608_30945.Assign

end
