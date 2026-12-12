/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.Compact
public import Papers.arxiv_2608_30945.Basic.Network
import Mathlib.Data.List.Count
import Mathlib.Data.List.Range
import Papers.arxiv_2608_30945.Flow.Augment

/-!
# Shape, nodes, and capacities of the Lemma A.12 network `H_{v,t}`

Establishes the structural properties of `Algorithm.compactNetwork adj ts v t`, the vertex-splitting
network `H_{v,t}` constructed in the proof of Lemma A.12 (Appendix A):
it is a square `(2n + 2) × (2n + 2)` matrix (`n = adj.length`), with split arcs `(2x, 2x + 1)` of
capacity `k = ts.length` for `x ∈ {v, t}` and `1` otherwise, source arc `(2n, 2v)` of capacity `k`,
edge arcs `(2x + 1, 2y)` of capacity `k`, and terminal arcs `(2t' + 1, 2n + 1)` of capacity `k`.

## Main results

* `length_compactNetwork`, `isSquare_compactNetwork`: `compactNetwork adj ts v t` is square of size
  `2 * adj.length + 2`.
* `cmpInNode`, `cmpOutNode`, `cmpSrcNode`, `cmpSinkNode`, `cmpNode_cases`: node constructors and
  exhaustiveness for `compactNetwork adj ts v t`.
* `entry_compactNetwork_in`, `entry_compactNetwork_src`, `entry_compactNetwork_out_in`,
  `entry_compactNetwork_out_sink`, `entry_compactNetwork_out_out`, `entry_compactNetwork_into_src`,
  `entry_compactNetwork_from_sink`: exact entry formulas for `compactNetwork adj ts v t`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.Compact

open Algorithm MaxFlow

section ShapeAndEntries

private theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_eq_default {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem entry_of_not_lt {a : List (List ℕ)} (ha : IsSquare a) {u w : ℕ}
    (h : ¬(u < a.length ∧ w < a.length)) : entry a u w = 0 := by
  unfold entry
  by_cases hu : u < a.length
  · have hw : a.length ≤ w := Nat.le_of_not_lt fun hw => h ⟨hu, hw⟩
    have hrowlen : (a.getD u []).length = a.length := by
      rw [getD_eq_getElem _ _ _ hu]
      exact ha a[u] (List.getElem_mem hu)
    exact getD_eq_default _ _ _ (hrowlen ▸ hw)
  · rw [getD_eq_default _ _ _ (Nat.le_of_not_lt hu)]
    rfl

/-- The network `H_{v,t}` of Lemma A.12 has `2 * adj.length + 2` nodes. -/
theorem length_compactNetwork (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) :
    (compactNetwork adj ts v t).length = 2 * adj.length + 2 :=
  MaxFlow.length_matrixOfArcs _ _

/-- The network `H_{v,t}` of Lemma A.12 is a square matrix. -/
theorem isSquare_compactNetwork (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) :
    IsSquare (compactNetwork adj ts v t) :=
  MaxFlow.isSquare_matrixOfArcs _ _

private theorem sum_map_eq_zero_of_forall {α : Type*} {l : List α} {f : α → ℕ}
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem sum_map_flatMap_eq {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih]

private theorem sum_nodup_single {α : Type*} {l : List α} (hnd : l.Nodup) {x : α} (hx : x ∈ l)
    (f : α → ℕ) (hzero : ∀ y ∈ l, y ≠ x → f y = 0) : (l.map f).sum = f x := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hx
  | cons a rest ih =>
    obtain ⟨ha_nm, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · rw [sum_map_eq_zero_of_forall fun y hy =>
        hzero y (List.mem_cons_of_mem x hy) fun h => ha_nm (h ▸ hy), add_zero]
    · rw [hzero a List.mem_cons_self fun h => ha_nm (h ▸ hx_rest), zero_add]
      exact ih hnd_rest hx_rest fun y hy => hzero y (List.mem_cons_of_mem a hy)

private theorem sum_range_single {n x : ℕ} (hx : x < n) (f : ℕ → ℕ)
    (hzero : ∀ y < n, y ≠ x → f y = 0) : ((List.range n).map f).sum = f x :=
  sum_nodup_single List.nodup_range (List.mem_range.mpr hx) f fun y hy =>
    hzero y (List.mem_range.mp hy)

private theorem sum_map_ite_const (l : List ℕ) (y c : ℕ) :
    (l.map fun z => if z = y then c else 0).sum = l.count y * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.count_nil, Nat.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases h : a = y
    · subst h
      simp only [↓reduceIte, beq_self_eq_true, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · have hbeq : (a == y) = false := beq_false_of_ne h
      simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]

private theorem sum_map_ite_double_const (l : List ℕ) (y c : ℕ) :
    (l.map fun z => if 2 * z = 2 * y then c else 0).sum = l.count y * c := by
  have heq : (l.map fun z => if 2 * z = 2 * y then c else 0) =
      l.map fun z => if z = y then c else 0 := by
    refine List.map_congr_left fun z _ => ?_
    by_cases h : z = y
    · subst h
      simp only [↓reduceIte]
    · have h2 : 2 * z ≠ 2 * y := by omega
      simp only [h, h2, ↓reduceIte]
  rw [heq, sum_map_ite_const]

private theorem sum_map_ite_odd_const (l : List ℕ) (x c : ℕ) :
    (l.map fun z => if 2 * z + 1 = 2 * x + 1 then c else 0).sum = l.count x * c := by
  have heq : (l.map fun z => if 2 * z + 1 = 2 * x + 1 then c else 0) =
      l.map fun z => if z = x then c else 0 := by
    refine List.map_congr_left fun z _ => ?_
    by_cases h : z = x
    · subst h
      simp only [↓reduceIte]
    · have h2 : 2 * z + 1 ≠ 2 * x + 1 := by omega
      simp only [h, h2, ↓reduceIte]
  rw [heq, sum_map_ite_const]

/-- Decomposition of `entry (compactNetwork adj ts v t) u w` into the four arc groups. -/
private theorem entry_compactNetwork_split (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    {u w : ℕ} (hu : u < 2 * adj.length + 2) (hw : w < 2 * adj.length + 2) :
    let n := adj.length
    let k := ts.length
    entry (compactNetwork adj ts v t) u w =
      ((List.range n).map fun x =>
        if 2 * x = u ∧ 2 * x + 1 = w then (if x = v ∨ x = t then k else 1) else 0).sum +
      (if 2 * n = u ∧ 2 * v = w then k else 0) +
      ((List.range n).map fun x =>
        ((adj.getD x []).map fun y => if 2 * x + 1 = u ∧ 2 * y = w then k else 0).sum).sum +
      (ts.map fun t' => if 2 * t' + 1 = u ∧ 2 * n + 1 = w then k else 0).sum := by
  unfold compactNetwork
  rw [MaxFlow.entry_matrixOfArcs _ hu hw]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.map_map, Function.comp_def, sum_map_flatMap_eq]

/-- Entry from an entry node `2 * x` (`x < adj.length`) to any node `w < 2 * adj.length + 2`:
only the split arc `(2 * x, 2 * x + 1)` has positive capacity (`k` if `x ∈ {v, t}`, `1`
otherwise). -/
theorem entry_compactNetwork_in (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    {x w : ℕ} (hx : x < adj.length) (hw : w < 2 * adj.length + 2) :
    entry (compactNetwork adj ts v t) (2 * x) w =
      if w = 2 * x + 1 then (if x = v ∨ x = t then ts.length else 1) else 0 := by
  rw [entry_compactNetwork_split adj ts v t (by omega) hw]
  have h1 : ((List.range adj.length).map fun z =>
      if 2 * z = 2 * x ∧ 2 * z + 1 = w then (if z = v ∨ z = t then ts.length else 1) else 0).sum =
      if w = 2 * x + 1 then (if x = v ∨ x = t then ts.length else 1) else 0 := by
    rw [sum_range_single hx]
    · by_cases hwx : w = 2 * x + 1
      · simp only [hwx, and_self, ↓reduceIte]
      · have hwx' : 2 * x + 1 ≠ w := fun h => hwx h.symm
        simp only [hwx, hwx', and_false, ↓reduceIte]
    · intro z _ hzx
      have hne : 2 * z ≠ 2 * x := by omega
      simp only [hne, false_and, ↓reduceIte]
  have h2 : (if 2 * adj.length = 2 * x ∧ 2 * v = w then ts.length else 0) = 0 := by
    have hne : 2 * adj.length ≠ 2 * x := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h3 : ((List.range adj.length).map fun z =>
      ((adj.getD z []).map fun y =>
        if 2 * z + 1 = 2 * x ∧ 2 * y = w then ts.length else 0).sum).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun z _ => sum_map_eq_zero_of_forall fun _ _ => ?_
    have hne : 2 * z + 1 ≠ 2 * x := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h4 : (ts.map fun t' =>
      if 2 * t' + 1 = 2 * x ∧ 2 * adj.length + 1 = w then ts.length else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun t' _ => ?_
    have hne : 2 * t' + 1 ≠ 2 * x := by omega
    simp only [hne, false_and, ↓reduceIte]
  rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]

/-- Entry from the source `2 * adj.length` to any node `w < 2 * adj.length + 2`:
only the arc `(2 * n, 2 * v)` has capacity `k = ts.length`. -/
theorem entry_compactNetwork_src (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    {w : ℕ} (hw : w < 2 * adj.length + 2) :
    entry (compactNetwork adj ts v t) (2 * adj.length) w =
      if w = 2 * v then ts.length else 0 := by
  rw [entry_compactNetwork_split adj ts v t (by omega) hw]
  have h1 : ((List.range adj.length).map fun z =>
      if 2 * z = 2 * adj.length ∧ 2 * z + 1 = w then
        (if z = v ∨ z = t then ts.length else 1) else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun z hz => ?_
    have hz_lt : z < adj.length := List.mem_range.mp hz
    have hne : 2 * z ≠ 2 * adj.length := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h2 : (if 2 * adj.length = 2 * adj.length ∧ 2 * v = w then ts.length else 0) =
      if w = 2 * v then ts.length else 0 := by
    by_cases h : w = 2 * v
    · simp only [h, and_self, ↓reduceIte]
    · have h' : 2 * v ≠ w := fun hc => h hc.symm
      simp only [h, h', and_false, ↓reduceIte]
  have h3 : ((List.range adj.length).map fun z =>
      ((adj.getD z []).map fun y =>
        if 2 * z + 1 = 2 * adj.length ∧ 2 * y = w then ts.length else 0).sum).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun z _ => sum_map_eq_zero_of_forall fun _ _ => ?_
    have hne : 2 * z + 1 ≠ 2 * adj.length := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h4 : (ts.map fun t' =>
      if 2 * t' + 1 = 2 * adj.length ∧ 2 * adj.length + 1 = w then ts.length else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun t' _ => ?_
    have hne : 2 * t' + 1 ≠ 2 * adj.length := by omega
    simp only [hne, false_and, ↓reduceIte]
  rw [h1, h2, h3, h4, zero_add, add_zero, add_zero]

/-- Entry from an exit node `2 * x + 1` to an entry node `2 * y` (`x, y < adj.length`):
equals `(adj.getD x []).count y * ts.length`. -/
theorem entry_compactNetwork_out_in (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    {x y : ℕ} (hx : x < adj.length) (hy : y < adj.length) :
    entry (compactNetwork adj ts v t) (2 * x + 1) (2 * y) =
      (adj.getD x []).count y * ts.length := by
  rw [entry_compactNetwork_split adj ts v t (by omega) (by omega)]
  have h1 : ((List.range adj.length).map fun z =>
      if 2 * z = 2 * x + 1 ∧ 2 * z + 1 = 2 * y then
        (if z = v ∨ z = t then ts.length else 1) else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun z _ => ?_
    have hne : 2 * z ≠ 2 * x + 1 := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h2 : (if 2 * adj.length = 2 * x + 1 ∧ 2 * v = 2 * y then ts.length else 0) = 0 := by
    have hne : 2 * adj.length ≠ 2 * x + 1 := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h3 : ((List.range adj.length).map fun z =>
      ((adj.getD z []).map fun u =>
        if 2 * z + 1 = 2 * x + 1 ∧ 2 * u = 2 * y then ts.length else 0).sum).sum =
      (adj.getD x []).count y * ts.length := by
    rw [sum_range_single hx]
    · simp only [true_and]
      exact sum_map_ite_double_const (adj.getD x []) y ts.length
    · intro z _ hzx
      refine sum_map_eq_zero_of_forall fun _ _ => ?_
      have hne : 2 * z + 1 ≠ 2 * x + 1 := by omega
      simp only [hne, false_and, ↓reduceIte]
  have h4 : (ts.map fun t' =>
      if 2 * t' + 1 = 2 * x + 1 ∧ 2 * adj.length + 1 = 2 * y then ts.length else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun _ _ => ?_
    have hne : 2 * adj.length + 1 ≠ 2 * y := by omega
    simp only [hne, and_false, ↓reduceIte]
  rw [h1, h2, h3, h4, zero_add, zero_add, add_zero]

/-- Entry from an exit node `2 * x + 1` (`x < adj.length`) to the sink `2 * adj.length + 1`:
equals `ts.count x * ts.length`. -/
theorem entry_compactNetwork_out_sink (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    {x : ℕ} (hx : x < adj.length) :
    entry (compactNetwork adj ts v t) (2 * x + 1) (2 * adj.length + 1) =
      ts.count x * ts.length := by
  rw [entry_compactNetwork_split adj ts v t (by omega) (by omega)]
  have h1 : ((List.range adj.length).map fun z =>
      if 2 * z = 2 * x + 1 ∧ 2 * z + 1 = 2 * adj.length + 1 then
        (if z = v ∨ z = t then ts.length else 1) else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun z _ => ?_
    have hne : 2 * z ≠ 2 * x + 1 := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h2 : (if 2 * adj.length = 2 * x + 1 ∧ 2 * v = 2 * adj.length + 1 then
      ts.length else 0) = 0 := by
    have hne : 2 * adj.length ≠ 2 * x + 1 := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h3 : ((List.range adj.length).map fun z =>
      ((adj.getD z []).map fun u =>
        if 2 * z + 1 = 2 * x + 1 ∧ 2 * u = 2 * adj.length + 1 then
          ts.length else 0).sum).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun _ _ => sum_map_eq_zero_of_forall fun u _ => ?_
    have hne : 2 * u ≠ 2 * adj.length + 1 := by omega
    simp only [hne, and_false, ↓reduceIte]
  have h4 : (ts.map fun t' =>
      if 2 * t' + 1 = 2 * x + 1 ∧ 2 * adj.length + 1 = 2 * adj.length + 1 then
        ts.length else 0).sum = ts.count x * ts.length := by
    simp only [and_true]
    exact sum_map_ite_odd_const ts x ts.length
  rw [h1, h2, h3, h4, zero_add, zero_add, zero_add]

/-- No arc goes from an exit node `2 * x + 1` to another exit node `2 * y + 1`. -/
theorem entry_compactNetwork_out_out (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    {x y : ℕ} (hx : x < adj.length) (hy : y < adj.length) :
    entry (compactNetwork adj ts v t) (2 * x + 1) (2 * y + 1) = 0 := by
  rw [entry_compactNetwork_split adj ts v t (by omega) (by omega)]
  have h1 : ((List.range adj.length).map fun z =>
      if 2 * z = 2 * x + 1 ∧ 2 * z + 1 = 2 * y + 1 then
        (if z = v ∨ z = t then ts.length else 1) else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun z _ => ?_
    have hne : 2 * z ≠ 2 * x + 1 := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h2 : (if 2 * adj.length = 2 * x + 1 ∧ 2 * v = 2 * y + 1 then ts.length else 0) = 0 := by
    have hne : 2 * adj.length ≠ 2 * x + 1 := by omega
    simp only [hne, false_and, ↓reduceIte]
  have h3 : ((List.range adj.length).map fun z =>
      ((adj.getD z []).map fun u =>
        if 2 * z + 1 = 2 * x + 1 ∧ 2 * u = 2 * y + 1 then ts.length else 0).sum).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun _ _ => sum_map_eq_zero_of_forall fun u _ => ?_
    have hne : 2 * u ≠ 2 * y + 1 := by omega
    simp only [hne, and_false, ↓reduceIte]
  have h4 : (ts.map fun t' =>
      if 2 * t' + 1 = 2 * x + 1 ∧ 2 * adj.length + 1 = 2 * y + 1 then
        ts.length else 0).sum = 0 := by
    refine sum_map_eq_zero_of_forall fun _ _ => ?_
    have hne : 2 * adj.length + 1 ≠ 2 * y + 1 := by omega
    simp only [hne, and_false, ↓reduceIte]
  rw [h1, h2, h3, h4]

/-- When all entries of `adj` are `< adj.length` and `v < adj.length`, no arc enters the source
`2 * adj.length`. -/
theorem entry_compactNetwork_into_src {adj : List (List ℕ)}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length) (ts : List ℕ) {v : ℕ} (hv : v < adj.length)
    (t u : ℕ) :
    entry (compactNetwork adj ts v t) u (2 * adj.length) = 0 := by
  by_cases hu : u < 2 * adj.length + 2
  · rw [entry_compactNetwork_split adj ts v t hu (by omega)]
    have h1 : ((List.range adj.length).map fun z =>
        if 2 * z = u ∧ 2 * z + 1 = 2 * adj.length then
          (if z = v ∨ z = t then ts.length else 1) else 0).sum = 0 := by
      refine sum_map_eq_zero_of_forall fun z _ => ?_
      have hne : 2 * z + 1 ≠ 2 * adj.length := by omega
      simp only [hne, and_false, ↓reduceIte]
    have h2 : (if 2 * adj.length = u ∧ 2 * v = 2 * adj.length then ts.length else 0) = 0 := by
      have hne : 2 * v ≠ 2 * adj.length := by omega
      simp only [hne, and_false, ↓reduceIte]
    have h3 : ((List.range adj.length).map fun z =>
        ((adj.getD z []).map fun y =>
          if 2 * z + 1 = u ∧ 2 * y = 2 * adj.length then ts.length else 0).sum).sum = 0 := by
      refine sum_map_eq_zero_of_forall fun z hz => sum_map_eq_zero_of_forall fun y hy => ?_
      have hz_lt : z < adj.length := List.mem_range.mp hz
      rw [getD_eq_getElem _ _ _ hz_lt] at hy
      have hy_lt : y < adj.length := hadj adj[z] (List.getElem_mem hz_lt) y hy
      have hne : 2 * y ≠ 2 * adj.length := by omega
      simp only [hne, and_false, ↓reduceIte]
    have h4 : (ts.map fun t' =>
        if 2 * t' + 1 = u ∧ 2 * adj.length + 1 = 2 * adj.length then ts.length else 0).sum = 0 := by
      refine sum_map_eq_zero_of_forall fun _ _ => ?_
      have hne : 2 * adj.length + 1 ≠ 2 * adj.length := by omega
      simp only [hne, and_false, ↓reduceIte]
    rw [h1, h2, h3, h4]
  · exact entry_of_not_lt (isSquare_compactNetwork adj ts v t)
      (by rw [length_compactNetwork]; intro h; exact hu h.left)

/-- When all entries of `ts` are `< adj.length`, no arc leaves the sink `2 * adj.length + 1`. -/
theorem entry_compactNetwork_from_sink (adj : List (List ℕ)) {ts : List ℕ}
    (hts : ∀ t' ∈ ts, t' < adj.length) (v t w : ℕ) :
    entry (compactNetwork adj ts v t) (2 * adj.length + 1) w = 0 := by
  by_cases hw : w < 2 * adj.length + 2
  · rw [entry_compactNetwork_split adj ts v t (by omega) hw]
    have h1 : ((List.range adj.length).map fun z =>
        if 2 * z = 2 * adj.length + 1 ∧ 2 * z + 1 = w then
          (if z = v ∨ z = t then ts.length else 1) else 0).sum = 0 := by
      refine sum_map_eq_zero_of_forall fun z _ => ?_
      have hne : 2 * z ≠ 2 * adj.length + 1 := by omega
      simp only [hne, false_and, ↓reduceIte]
    have h2 : (if 2 * adj.length = 2 * adj.length + 1 ∧ 2 * v = w then ts.length else 0) = 0 := by
      have hne : 2 * adj.length ≠ 2 * adj.length + 1 := by omega
      simp only [hne, false_and, ↓reduceIte]
    have h3 : ((List.range adj.length).map fun z =>
        ((adj.getD z []).map fun y =>
          if 2 * z + 1 = 2 * adj.length + 1 ∧ 2 * y = w then ts.length else 0).sum).sum = 0 := by
      refine sum_map_eq_zero_of_forall fun z hz => sum_map_eq_zero_of_forall fun _ _ => ?_
      have hz_lt : z < adj.length := List.mem_range.mp hz
      have hne : 2 * z + 1 ≠ 2 * adj.length + 1 := by omega
      simp only [hne, false_and, ↓reduceIte]
    have h4 : (ts.map fun t' =>
        if 2 * t' + 1 = 2 * adj.length + 1 ∧ 2 * adj.length + 1 = w then
          ts.length else 0).sum = 0 := by
      refine sum_map_eq_zero_of_forall fun t' ht' => ?_
      have ht'_lt : t' < adj.length := hts t' ht'
      have hne : 2 * t' + 1 ≠ 2 * adj.length + 1 := by omega
      simp only [hne, false_and, ↓reduceIte]
    rw [h1, h2, h3, h4]
  · exact entry_of_not_lt (isSquare_compactNetwork adj ts v t)
      (by rw [length_compactNetwork]; intro h; exact hw h.right)

end ShapeAndEntries

section Nodes

/-- The entry copy `x_in = 2x` of vertex `x` in `compactNetwork adj ts v t`. -/
@[expose] def cmpInNode (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) (x : Fin adj.length) :
    Fin (compactNetwork adj ts v t).length :=
  ⟨2 * x.val, by rw [length_compactNetwork]; omega⟩

/-- The exit copy `x_out = 2x + 1` of vertex `x` in `compactNetwork adj ts v t`. -/
@[expose] def cmpOutNode (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) (x : Fin adj.length) :
    Fin (compactNetwork adj ts v t).length :=
  ⟨2 * x.val + 1, by rw [length_compactNetwork]; omega⟩

/-- The source node `s_in = 2n` of `compactNetwork adj ts v t`. -/
@[expose] def cmpSrcNode (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) :
    Fin (compactNetwork adj ts v t).length :=
  ⟨2 * adj.length, by rw [length_compactNetwork]; omega⟩

/-- The sink node `s_out = 2n + 1` of `compactNetwork adj ts v t`. -/
@[expose] def cmpSinkNode (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) :
    Fin (compactNetwork adj ts v t).length :=
  ⟨2 * adj.length + 1, by rw [length_compactNetwork]; omega⟩

variable {adj : List (List ℕ)} {ts : List ℕ} {v t : ℕ}

/-- Entry nodes `cmpInNode` are injective. -/
theorem cmpInNode_injective : Function.Injective (cmpInNode adj ts v t) := by
  intro x y h
  have hval : 2 * x.val = 2 * y.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Exit nodes `cmpOutNode` are injective. -/
theorem cmpOutNode_injective : Function.Injective (cmpOutNode adj ts v t) := by
  intro x y h
  have hval : 2 * x.val + 1 = 2 * y.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Entry nodes are distinct from exit nodes. -/
theorem cmpInNode_ne_cmpOutNode (x y : Fin adj.length) :
    cmpInNode adj ts v t x ≠ cmpOutNode adj ts v t y := by
  intro h
  have hval : 2 * x.val = 2 * y.val + 1 := congrArg Fin.val h
  omega

/-- Entry nodes are distinct from the source node. -/
theorem cmpInNode_ne_cmpSrcNode (x : Fin adj.length) :
    cmpInNode adj ts v t x ≠ cmpSrcNode adj ts v t := by
  intro h
  have hval : 2 * x.val = 2 * adj.length := congrArg Fin.val h
  omega

/-- Entry nodes are distinct from the sink node. -/
theorem cmpInNode_ne_cmpSinkNode (x : Fin adj.length) :
    cmpInNode adj ts v t x ≠ cmpSinkNode adj ts v t := by
  intro h
  have hval : 2 * x.val = 2 * adj.length + 1 := congrArg Fin.val h
  omega

/-- Exit nodes are distinct from the source node. -/
theorem cmpOutNode_ne_cmpSrcNode (x : Fin adj.length) :
    cmpOutNode adj ts v t x ≠ cmpSrcNode adj ts v t := by
  intro h
  have hval : 2 * x.val + 1 = 2 * adj.length := congrArg Fin.val h
  omega

/-- Exit nodes are distinct from the sink node. -/
theorem cmpOutNode_ne_cmpSinkNode (x : Fin adj.length) :
    cmpOutNode adj ts v t x ≠ cmpSinkNode adj ts v t := by
  intro h
  have hval : 2 * x.val + 1 = 2 * adj.length + 1 := congrArg Fin.val h
  omega

/-- The source node is distinct from the sink node. -/
theorem cmpSrcNode_ne_cmpSinkNode : cmpSrcNode adj ts v t ≠ cmpSinkNode adj ts v t := by
  intro h
  have hval : 2 * adj.length = 2 * adj.length + 1 := congrArg Fin.val h
  omega

/-- Every node of `compactNetwork adj ts v t` is the source, the sink, an entry node, or an exit
node. -/
theorem cmpNode_cases (z : Fin (compactNetwork adj ts v t).length) :
    z = cmpSrcNode adj ts v t ∨ z = cmpSinkNode adj ts v t ∨
      (∃ x, z = cmpInNode adj ts v t x) ∨ (∃ x, z = cmpOutNode adj ts v t x) := by
  have hz : z.val < 2 * adj.length + 2 := length_compactNetwork adj ts v t ▸ z.isLt
  by_cases hsrc : z.val = 2 * adj.length
  · exact .inl (Fin.ext hsrc)
  · by_cases hsink : z.val = 2 * adj.length + 1
    · exact .inr (.inl (Fin.ext hsink))
    · by_cases heven : z.val % 2 = 0
      · refine .inr (.inr (.inl ⟨⟨z.val / 2, by omega⟩, Fin.ext ?_⟩))
        dsimp only [cmpInNode]
        omega
      · refine .inr (.inr (.inr ⟨⟨z.val / 2, by omega⟩, Fin.ext ?_⟩))
        dsimp only [cmpOutNode]
        omega

end Nodes

end Papers.arxiv_2608_30945.Compact

end
