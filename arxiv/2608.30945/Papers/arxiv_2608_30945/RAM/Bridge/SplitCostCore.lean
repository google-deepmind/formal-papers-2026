/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Network
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.RAM.Bridge.ReturnArc
import Papers.arxiv_2608_30945.RAM.Call.Oracle

/-!
# Abstract bipartite correspondence for `splitCostFlowInstance` (Proposition 3.6)

Proves the list-level flow/split-assignment correspondence for `splitCostFlowInstance n ps ts caps
weight crt ess` (the bipartite network in the proof of Proposition 3.6, with sink capacities
`min c_t W`):

* `splitCostFlowInstance_isValid`: well-formedness under `SplitCostNetValid`.
* `splitCostFlowInstance_m`, `splitCostFlowInstance_maxCapacity_le`,
  `splitCostFlowInstance_maxCost_le`: edge count, capacity bound `≤ W`, and cost bound.
* `abstractSplitWitness_of_feasible`, `splitCost_cost_eq_abstractSplitCost`: any integral feasible
  flow induces an `AbstractSplitWitness` of equal cost.
* `exists_feasible_of_abstractSplitWitness`: every `AbstractSplitWitness` induces a feasible flow
  of equal cost (respecting the sink capacities `min c_t W`).
* `splitCostFlowInstance_infeasible_iff`, `abstractSplitWitness_minCost`: feasibility and
  optimality equivalence.

`RAM/Bridge/SplitCost.lean` instantiates this correspondence for `SplitCostInput` and for the live
graph of a `GLWState`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow MaxFlow Finset

section CoreDefs

/-- Validity preconditions on the vertex, capacity, and essential-terminal lists of
`splitCostFlowInstance n ps ts caps weight crt ess`. -/
structure SplitCostNetValid (n : ℕ) (ps ts caps : List ℕ) (ess : ℕ → List ℕ) : Prop where
  /-- Non-terminals are pairwise distinct. -/
  ps_nodup : ps.Nodup
  /-- Terminals are pairwise distinct. -/
  ts_nodup : ts.Nodup
  /-- Non-terminals and terminals are disjoint. -/
  disj : List.Disjoint ps ts
  /-- Non-terminals are valid vertex indices `< n`. -/
  ps_lt : ∀ v ∈ ps, v < n
  /-- Terminals are valid vertex indices `< n`. -/
  ts_lt : ∀ t ∈ ts, t < n
  /-- There is one capacity per terminal. -/
  caps_length : caps.length = ts.length
  /-- Each essential-terminal list is duplicate-free. -/
  ess_nodup : ∀ v ∈ ps, (ess v).Nodup
  /-- Every listed essential terminal belongs to `ts`. -/
  ess_subset : ∀ v ∈ ps, ∀ t ∈ ess v, t ∈ ts

/-- Total flow carried from `u` to `w` by the edges of `edges` with integer flow values `vals`. -/
@[expose] def edgeFlowOn (edges : List Edge) (vals : List ℤ) (u w : ℕ) : ℕ :=
  ((edges.zip vals).map fun ef =>
    if ef.1.tail = u ∧ ef.1.head = w then ef.2.toNat else 0).sum

/-- The `n × n` split-assignment matrix read off a flow vector `vals` of
`splitCostFlowInstance n ps ts caps weight crt ess`. -/
@[expose] def splitMatrixOfFlow (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) (vals : List ℤ) : List (List ℕ) :=
  let edges := (splitCostFlowInstance n ps ts caps weight crt ess).edges
  (List.range n).map fun v => (List.range n).map fun t => edgeFlowOn edges vals v t

/-- List-level split-assignment witness predicate for `splitCostFlowInstance`. -/
structure AbstractSplitWitness (ps ts caps : List ℕ) (weight : ℕ → ℕ) (ess : ℕ → List ℕ)
    (α : ℕ → ℕ → ℕ) : Prop where
  /-- Every non-terminal splits its full weight among the terminals. -/
  row_sum : ∀ v ∈ ps, (ts.map (α v)).sum = weight v
  /-- Positive weight is sent only to terminals listed in `ess v`. -/
  mem_ess : ∀ v ∈ ps, ∀ t ∈ ts, 0 < α v t → t ∈ ess v
  /-- Every terminal receives total weight at most its capacity. -/
  col_sum : ∀ t ∈ ts, (ps.map fun v => α v t).sum ≤ caps.getD (ts.idxOf t) 0

/-- Total cost `∑_{v ∈ ps} ∑_{t ∈ ts} α(v, t) * crt(v, t)` of a split-assignment. -/
@[expose] def abstractSplitCost (ps ts : List ℕ) (crt α : ℕ → ℕ → ℕ) : ℕ :=
  (ps.map fun v => (ts.map fun t => α v t * crt v t).sum).sum

end CoreDefs

section ListHelpers

private theorem sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ] (l : List α)
    (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil]
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

private theorem sum_map_eq_zero_of_forall {α β : Type*} [AddCommMonoid β] {l : List α} {f : α → β}
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem sum_map_ite_of_nodup {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {l : List α} (hl : l.Nodup) (f : α → β) (a : α) :
    (l.map fun x => if x = a then f x else 0).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
  | cons b rest ih =>
    obtain ⟨hb_not, hrest⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, ih hrest]
    by_cases hba : b = a
    · subst hba
      simp only [List.mem_cons, true_or, hb_not, ↓reduceIte, add_zero]
    · have hab : a ≠ b := Ne.symm hba
      simp only [hba, hab, List.mem_cons, false_or, ↓reduceIte, zero_add]

private theorem sum_map_ite_of_nodup_symm {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {l : List α} (hl : l.Nodup) (f : α → β) (a : α) :
    (l.map fun x => if a = x then f x else 0).sum = if a ∈ l then f a else 0 := by
  have heq : (l.map fun x => if a = x then f x else 0) =
      l.map fun x => if x = a then f x else 0 :=
    List.map_congr_left fun x _ => by
      by_cases h : x = a
      · subst h; simp only [↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte]
  rw [heq, sum_map_ite_of_nodup hl]

private theorem sum_zip_fst_eq {α β γ : Type*} [AddCommMonoid γ] {l₁ : List α} {l₂ : List β}
    (hlen : l₂.length = l₁.length) (f : α → γ) :
    ((l₁.zip l₂).map fun p => f p.1).sum = (l₁.map f).sum := by
  have hmap : (l₁.zip l₂).map (fun p => f p.1) = ((l₁.zip l₂).map Prod.fst).map f := by
    rw [List.map_map]; rfl
  rw [hmap, List.map_fst_zip (by omega)]

private theorem getD_idxOf_of_mem_zip {ts caps : List ℕ} (hts : ts.Nodup)
    (hlen : caps.length = ts.length) {t c : ℕ} (hmem : (t, c) ∈ ts.zip caps) :
    c = caps.getD (ts.idxOf t) 0 := by
  induction ts generalizing caps with
  | nil => simp only [List.zip_nil_left, List.not_mem_nil] at hmem
  | cons a rest ih =>
    cases caps with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b brest =>
      obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hts
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · simp only [List.idxOf_cons_self, List.getD_cons_zero]
      · have ht_mem : t ∈ rest := (List.of_mem_zip htail).left
        have hta : a ≠ t := fun h => ha_not (h ▸ ht_mem)
        rw [List.idxOf_cons_ne _ hta, List.getD_cons_succ]
        exact ih hrest hlen htail

private theorem sum_zip_ite_of_nodup {ts caps : List ℕ} (hts : ts.Nodup)
    (hlen : caps.length = ts.length) (g : ℕ → ℕ) (u : ℕ) :
    ((ts.zip caps).map fun tc => if tc.1 = u then g tc.2 else 0).sum =
      if u ∈ ts then g (caps.getD (ts.idxOf u) 0) else 0 := by
  induction ts generalizing caps with
  | nil =>
    cases caps with
    | nil => simp only [List.zip_nil_left, List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons a rest ih =>
    cases caps with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons b brest =>
      obtain ⟨ha_not, hrest⟩ := List.nodup_cons.mp hts
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih hrest hlen]
      by_cases hau : a = u
      · subst hau
        simp only [List.mem_cons, true_or, ha_not, ↓reduceIte, add_zero, List.idxOf_cons_self,
          List.getD_cons_zero]
      · have hua : u ≠ a := Ne.symm hau
        rw [List.idxOf_cons_ne _ hau, List.getD_cons_succ]
        simp only [hau, hua, List.mem_cons, false_or, ↓reduceIte, zero_add]

private theorem sum_list_comm {α β γ : Type*} [AddCommMonoid γ] (l₁ : List α) (l₂ : List β)
    (f : α → β → γ) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    exact sum_map_eq_zero_of_forall fun _ _ => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l₂ with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons b brest ih2 =>
      simp only [List.map_cons, List.sum_cons, ← ih2]
      ac_rfl

private theorem sum_sublist_eq_of_zero {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂)
    {f : α → ℕ} (hzero : ∀ x ∈ l₂, x ∉ l₁ → f x = 0) :
    (l₁.map f).sum = (l₂.map f).sum := by
  classical
  have h1s : (l₁.map f).sum = ∑ x ∈ l₁.toFinset, f x := by
    rw [List.sum_toFinset _ h1]
  have h2s : (l₂.map f).sum = ∑ x ∈ l₂.toFinset, f x := by
    rw [List.sum_toFinset _ h2]
  rw [h1s, h2s]
  refine Finset.sum_subset (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
    fun x hx2 hx1 => hzero x (List.mem_toFinset.mp hx2) (fun h => hx1 (List.mem_toFinset.mpr h))

/-- Sum over `Fin N` filtered by membership in a duplicate-free list `l` equals `(l.map f).sum`. -/
theorem sum_filter_fin_eq_list_map {N : ℕ} {l : List ℕ} (hl : l.Nodup)
    (hlt : ∀ x ∈ l, x < N) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin N => x.1 ∈ l), f x.1) = (l.map f).sum := by
  rw [← List.sum_toFinset _ hl]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).right
  · intro a _ b _ hab; exact Fin.ext hab
  · intro y hy
    have hyl := List.mem_toFinset.mp hy
    exact ⟨⟨y, hlt y hyl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyl⟩, rfl⟩
  · intro _ _; rfl

private theorem list_sum_le_of_forall_le {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hr := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

private theorem eq_of_le_of_sum_eq {α : Type*} {l : List α} {f g : α → ℕ}
    (hle : ∀ x ∈ l, f x ≤ g x) (hsum : (l.map f).sum = (l.map g).sum) {x : α} (hx : x ∈ l) :
    f x = g x := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha := hle a List.mem_cons_self
    have hrest_le : (rest.map f).sum ≤ (rest.map g).sum := by
      have hsub : ∀ y ∈ rest, f y ≤ g y := fun y hy => hle y (List.mem_cons_of_mem a hy)
      clear ih hsum ha hx hle
      induction rest with
      | nil => exact le_rfl
      | cons b brest ihb =>
        simp only [List.map_cons, List.sum_cons]
        have hb := hsub b List.mem_cons_self
        have hbr := ihb fun y hy => hsub y (List.mem_cons_of_mem b hy)
        omega
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) (by omega) hx'

private theorem sum_fin_eq_list_map_zip {I : MinCostFlow.Instance} {β : Type*} [AddCommMonoid β]
    (f : Fin I.m → ℤ) (G : Edge → ℤ → β) :
    (∑ j : Fin I.m, G (I.edge j) (f j)) =
      ((I.edges.zip ((List.finRange I.m).map f)).map fun ef => G ef.1 ef.2).sum := by
  have hziplen : (I.edges.zip ((List.finRange I.m).map f)).length = I.m := by
    rw [List.length_zip, List.length_map, List.length_finRange]; exact min_self I.m
  rw [sum_map_eq_sum_fin]
  rw [← Fin.sum_congr' (fun j : Fin I.m => G (I.edge j) (f j)) hziplen]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, MinCostFlow.Instance.edge,
    Fin.val_cast]
  congr 1

private theorem sum_fin_eq_list_map_edges {I : MinCostFlow.Instance} {β : Type*} [AddCommMonoid β]
    (G : Edge → β) :
    (∑ j : Fin I.m, G (I.edge j)) = (I.edges.map G).sum :=
  (sum_map_eq_sum_fin I.edges G).symm

private theorem sum_map_sub {α : Type*} (l : List α) (a b : α → ℝ) :
    (l.map fun v => a v - b v).sum = (l.map a).sum - (l.map b).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, sub_self]
  | cons y rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

end ListHelpers

section SplitCostBasic

variable {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}

/-- `splitCostFlowInstance` is a valid minimum-cost flow instance under `SplitCostNetValid`. -/
theorem splitCostFlowInstance_isValid (hv : SplitCostNetValid n ps ts caps ess) :
    (splitCostFlowInstance n ps ts caps weight crt ess).IsValid := by
  refine ⟨fun e he => ?_, by simp only [splitCostFlowInstance, List.length_map, List.length_range]⟩
  simp only [splitCostFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨v, hvp, rfl⟩ | ⟨v, hvp, t, hte, rfl⟩) | ⟨⟨t, c⟩, htc, rfl⟩
  · have := hv.ps_lt v hvp; dsimp only [splitCostFlowInstance, arc]; omega
  · have := hv.ps_lt v hvp; have := hv.ts_lt t (hv.ess_subset v hvp t hte)
    dsimp only [splitCostFlowInstance, arc]; omega
  · have := hv.ts_lt t (List.of_mem_zip htc).left; dsimp only [splitCostFlowInstance, arc]; omega

/-- Demand of vertex `x < n + 2` in `splitCostFlowInstance`. -/
theorem splitCostFlowInstance_d {x : ℕ} (hx : x < n + 2) :
    (splitCostFlowInstance n ps ts caps weight crt ess).d x =
      if x = n then ((ps.map weight).sum : ℤ)
      else if x = n + 1 then -((ps.map weight).sum : ℤ) else 0 := by
  unfold MinCostFlow.Instance.d splitCostFlowInstance
  dsimp only
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hx),
    Option.getD_some, List.getElem_map, List.getElem_range]

/-- Number of edges in `splitCostFlowInstance`. -/
theorem splitCostFlowInstance_m (hcaps : caps.length = ts.length) :
    (splitCostFlowInstance n ps ts caps weight crt ess).m =
      ps.length + (ps.map fun v => (ess v).length).sum + ts.length := by
  have hmid : (ps.flatMap fun v => (ess v).map fun t => arc v t (weight v) (crt v t)).length =
      (ps.map fun v => (ess v).length).sum := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun v _ => List.length_map _
  simp only [MinCostFlow.Instance.m, splitCostFlowInstance, List.length_append, List.length_map,
    hmid, List.length_zip, hcaps, min_self]

/-- Every capacity and demand in `splitCostFlowInstance` has absolute value at most
`W = (ps.map weight).sum`. -/
theorem splitCostFlowInstance_maxCapacity_le :
    (splitCostFlowInstance n ps ts caps weight crt ess).maxCapacity ≤ (ps.map weight).sum := by
  unfold MinCostFlow.Instance.maxCapacity
  refine foldr_max_le_of_forall fun x hx => ?_
  simp only [splitCostFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨d, ⟨u, _, rfl⟩, rfl⟩
  · rcases he with (⟨v, hvp, rfl⟩ | ⟨v, hvp, _, _, rfl⟩) | ⟨⟨_, c⟩, _, rfl⟩
    · simp only [arc, Int.natAbs_zero, Int.natAbs_natCast, Nat.zero_max]
      exact List.le_sum_of_mem (List.mem_map_of_mem hvp)
    · simp only [arc, Int.natAbs_zero, Int.natAbs_natCast, Nat.zero_max]
      exact List.le_sum_of_mem (List.mem_map_of_mem hvp)
    · simp only [arc, Int.natAbs_zero, Int.natAbs_natCast, Nat.zero_max]
      exact Nat.min_le_right c _
  · split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_zero, le_refl,
      Nat.zero_le]

/-- Every cost in `splitCostFlowInstance` has absolute value at most `B` whenever `crt v t ≤ B`
on every pair `(v, t)` with `v ∈ ps` and `t ∈ ess v`. -/
theorem splitCostFlowInstance_maxCost_le {B : ℕ}
    (hcrt : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ B) :
    (splitCostFlowInstance n ps ts caps weight crt ess).maxCost ≤ B := by
  unfold MinCostFlow.Instance.maxCost
  refine foldr_max_le_of_forall fun x hx => ?_
  simp only [splitCostFlowInstance, List.mem_map, List.mem_append, List.mem_flatMap] at hx
  obtain ⟨e, he, rfl⟩ := hx
  rcases he with (⟨_, _, rfl⟩ | ⟨v, hvp, t, hte, rfl⟩) | ⟨_, _, rfl⟩
  · simp only [arc, Int.natAbs_zero, Nat.zero_le]
  · simp only [arc, Int.natAbs_natCast]; exact hcrt v hvp t hte
  · simp only [arc, Int.natAbs_zero, Nat.zero_le]

/-- `splitMatrixOfFlow` is a square `n × n` matrix. -/
theorem splitMatrixOfFlow_shape (vals : List ℤ) :
    let M := splitMatrixOfFlow n ps ts caps weight crt ess vals
    M.length = n ∧ IsSquare M := by
  intro M
  have hlen : M.length = n := by
    simp only [M, splitMatrixOfFlow, List.length_map, List.length_range]
  refine ⟨hlen, fun row hrow => ?_⟩
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
  simp only [List.length_map, List.length_range, hlen]

/-- In-bounds entry `(v, t)` of `splitMatrixOfFlow` equals `edgeFlowOn`. -/
theorem entry_splitMatrixOfFlow (vals : List ℤ) {v t : ℕ} (hv : v < n) (ht : t < n) :
    entry (splitMatrixOfFlow n ps ts caps weight crt ess vals) v t =
      edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v t := by
  let M := splitMatrixOfFlow n ps ts caps weight crt ess vals
  have hv' : v < M.length := by
    simp only [M, splitMatrixOfFlow, List.length_map, List.length_range]; exact hv
  have hrow : M.getD v [] = (List.range n).map fun t =>
      edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges vals v t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
    simp only [M, splitMatrixOfFlow, List.getElem_map, List.getElem_range]
  rw [entry, hrow, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact ht),
    Option.getD_some, List.getElem_map, List.getElem_range]

end SplitCostBasic

section FlowToWitness

variable {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}

private theorem edgeFlowOn_le_cap_sum {I : MinCostFlow.Instance} {f : Fin I.m → ℤ}
    (hf : I.IsFeasible (fun j => (f j : ℝ)))
    (hlow : ∀ e ∈ I.edges, e.lower = 0 ∧ 0 ≤ e.upper) (u w : ℕ) :
    edgeFlowOn I.edges ((List.finRange I.m).map f) u w ≤
      (I.edges.map fun e => if e.tail = u ∧ e.head = w then e.upper.toNat else 0).sum := by
  unfold edgeFlowOn
  rw [← sum_fin_eq_list_map_zip (I := I)
      (G := fun e z => if e.tail = u ∧ e.head = w then z.toNat else 0),
    ← sum_fin_eq_list_map_edges (I := I)
      (G := fun e => if e.tail = u ∧ e.head = w then e.upper.toNat else 0)]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · have hfj := hf.right j
    dsimp only at hfj
    have hlu := hlow (I.edge j) (List.getElem_mem j.2)
    have h1 : 0 ≤ f j := by
      have : (0 : ℝ) ≤ (f j : ℝ) := by simpa only [hlu.left, Int.cast_zero] using hfj.left
      exact_mod_cast this
    have h2 : f j ≤ (I.edge j).upper := by exact_mod_cast hfj.right
    omega
  · exact le_rfl

private theorem splitCost_edge_bounds (e : Edge)
    (he : e ∈ (splitCostFlowInstance n ps ts caps weight crt ess).edges) :
    e.lower = 0 ∧ 0 ≤ e.upper := by
  simp only [splitCostFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
    exact ⟨rfl, Int.natCast_nonneg _⟩

private theorem splitCost_cap_sum_eq (hv : SplitCostNetValid n ps ts caps ess) (u w : ℕ) :
    ((splitCostFlowInstance n ps ts caps weight crt ess).edges.map
      fun e => if e.tail = u ∧ e.head = w then e.upper.toNat else 0).sum =
    (if u = n ∧ w ∈ ps then weight w else 0) +
    (if u ∈ ps ∧ w ∈ ess u then weight u else 0) +
    (if u ∈ ts ∧ w = n + 1 then min (caps.getD (ts.idxOf u) 0) (ps.map weight).sum else 0) := by
  simp only [splitCostFlowInstance, List.map_append, List.sum_append, List.map_map,
    sum_map_flatMap, Function.comp_def, arc, Int.toNat_natCast]
  congr 1
  · congr 1
    · by_cases hun : u = n
      · subst hun
        simp only [true_and, sum_map_ite_of_nodup hv.ps_nodup]
      · have hnu : n ≠ u := Ne.symm hun
        simp only [hun, hnu, false_and, ↓reduceIte]
        exact sum_map_eq_zero_of_forall fun _ _ => rfl
    · by_cases hup : u ∈ ps
      · have hinner : ∀ v ∈ ps,
            ((ess v).map fun t => if v = u ∧ t = w then weight v else 0).sum =
              if v = u then (if w ∈ ess v then weight v else 0) else 0 := fun v hvp => by
          by_cases hvu : v = u
          · subst hvu
            simp only [true_and, ↓reduceIte]
            exact sum_map_ite_of_nodup (hv.ess_nodup v hvp) (fun _ => weight v) w
          · simp only [hvu, false_and, ↓reduceIte]
            exact sum_map_eq_zero_of_forall fun _ _ => rfl
        rw [List.map_congr_left hinner, sum_map_ite_of_nodup hv.ps_nodup]
        simp only [hup, true_and, ↓reduceIte]
      · simp only [hup, false_and, ↓reduceIte]
        refine sum_map_eq_zero_of_forall fun v hvp => sum_map_eq_zero_of_forall fun _ _ => ?_
        have hvu : v ≠ u := fun h => hup (h ▸ hvp)
        simp only [hvu, false_and, ↓reduceIte]
  · by_cases hwn : w = n + 1
    · subst hwn
      simp only [and_true]
      exact sum_zip_ite_of_nodup hv.ts_nodup hv.caps_length (fun c => min c (ps.map weight).sum) u
    · have hnw : n + 1 ≠ w := Ne.symm hwn
      simp only [hwn, hnw, and_false, ↓reduceIte]
      exact sum_map_eq_zero_of_forall fun _ _ => rfl

private theorem splitCost_edgeFlowOn_le_cases (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    (u w : ℕ) :
    edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
      ((List.finRange _).map f) u w ≤
      (if u = n ∧ w ∈ ps then weight w else 0) +
      (if u ∈ ps ∧ w ∈ ess u then weight u else 0) +
      (if u ∈ ts ∧ w = n + 1 then min (caps.getD (ts.idxOf u) 0) (ps.map weight).sum else 0) :=
  (edgeFlowOn_le_cap_sum hf splitCost_edge_bounds u w).trans_eq (splitCost_cap_sum_eq hv u w)

/-- Outgoing aggregated flow sum at vertex `x` equals the sum of edge flows leaving `x`. -/
private theorem splitCost_sum_out_eq (hv : SplitCostNetValid n ps ts caps ess)
    (f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ) (x : Fin (n + 2)) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    (∑ w : Fin (n + 2), edgeFlowOn I.edges ((List.finRange I.m).map f) x.1 w.1) =
      ∑ j : Fin I.m, if x.1 = (I.edge j).tail then (f j).toNat else 0 := by
  intro I
  have hvalid := splitCostFlowInstance_isValid (weight := weight) (crt := crt) hv
  have hrew : ∀ w : Fin (n + 2), edgeFlowOn I.edges ((List.finRange I.m).map f) x.1 w.1 =
      ∑ j : Fin I.m, if (I.edge j).tail = x.1 ∧ (I.edge j).head = w.1 then (f j).toNat else 0 :=
    fun w => (sum_fin_eq_list_map_zip (I := I) f
      (fun e z => if e.tail = x.1 ∧ e.head = w.1 then z.toNat else 0)).symm
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt := (hvalid.left (I.edge j) (List.getElem_mem j.2)).right
  rw [Finset.sum_eq_single ⟨(I.edge j).head, hlt⟩]
  · by_cases hx : x.1 = (I.edge j).tail
    · simp only [hx, and_self, ↓reduceIte]
    · have hx' : (I.edge j).tail ≠ x.1 := Ne.symm hx
      simp only [hx, hx', false_and, ↓reduceIte]
  · intro w _ hne
    have hne' : (I.edge j).head ≠ w.1 := fun h => hne (Fin.ext h.symm)
    simp only [hne', and_false, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Incoming aggregated flow sum at vertex `x` equals the sum of edge flows entering `x`. -/
private theorem splitCost_sum_in_eq (hv : SplitCostNetValid n ps ts caps ess)
    (f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ) (x : Fin (n + 2)) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    (∑ u : Fin (n + 2), edgeFlowOn I.edges ((List.finRange I.m).map f) u.1 x.1) =
      ∑ j : Fin I.m, if x.1 = (I.edge j).head then (f j).toNat else 0 := by
  intro I
  have hvalid := splitCostFlowInstance_isValid (weight := weight) (crt := crt) hv
  have hrew : ∀ u : Fin (n + 2), edgeFlowOn I.edges ((List.finRange I.m).map f) u.1 x.1 =
      ∑ j : Fin I.m, if (I.edge j).tail = u.1 ∧ (I.edge j).head = x.1 then (f j).toNat else 0 :=
    fun u => (sum_fin_eq_list_map_zip (I := I) f
      (fun e z => if e.tail = u.1 ∧ e.head = x.1 then z.toNat else 0)).symm
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt := (hvalid.left (I.edge j) (List.getElem_mem j.2)).left
  rw [Finset.sum_eq_single ⟨(I.edge j).tail, hlt⟩]
  · by_cases hx : x.1 = (I.edge j).head
    · simp only [hx, and_self, ↓reduceIte]
    · have hx' : (I.edge j).head ≠ x.1 := Ne.symm hx
      simp only [hx, hx', and_false, ↓reduceIte]
  · intro u _ hne
    have hne' : (I.edge j).tail ≠ u.1 := fun h => hne (Fin.ext h.symm)
    simp only [hne', false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem splitCost_routes_eq_edgeFlowOn (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    (x : Fin (n + 2)) :
    ((∑ w : Fin (n + 2),
        edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
          ((List.finRange _).map f) x.1 w.1 : ℕ) : ℝ) -
      ((∑ u : Fin (n + 2),
        edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
          ((List.finRange _).map f) u.1 x.1 : ℕ) : ℝ) =
      ((splitCostFlowInstance n ps ts caps weight crt ess).d x.1 : ℝ) := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  have hroute := hf.left x
  have hnn : ∀ j : Fin I.m, ((f j).toNat : ℝ) = (f j : ℝ) := fun j => by
    have hfj : ((I.edge j).lower : ℝ) ≤ (f j : ℝ) := (hf.right j).left
    have hlow := (splitCost_edge_bounds (I.edge j) (List.getElem_mem j.2)).left
    have h0 : 0 ≤ f j := by
      have : (0 : ℝ) ≤ (f j : ℝ) := by simpa only [hlow, Int.cast_zero] using hfj
      exact_mod_cast this
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [splitCost_sum_out_eq hv f x, splitCost_sum_in_eq hv f x,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← hroute]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Edge.b]
  rw [b_mul_eq_ite_sub, Nat.cast_ite, Nat.cast_ite, Nat.cast_zero, hnn j]

private theorem splitCost_source_saturated (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    {v : ℕ} (hvp : v ∈ ps) :
    edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
      ((List.finRange _).map f) n v = weight v := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  let F := edgeFlowOn I.edges ((List.finRange I.m).map f)
  have hreq := splitCost_routes_eq_edgeFlowOn hv hf ⟨n, by omega⟩
  dsimp only at hreq
  rw [splitCostFlowInstance_d (by omega), ite_eq_left rfl, Int.cast_natCast] at hreq
  have hin0 : (∑ u : Fin (n + 2), F u.1 n) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hle := splitCost_edgeFlowOn_le_cases hv hf u.1 n
    have h1 : ¬ (u.1 = n ∧ n ∈ ps) := fun h => absurd (hv.ps_lt n h.right) (Nat.lt_irrefl n)
    have h2 : ¬ (u.1 ∈ ps ∧ n ∈ ess u.1) := fun h =>
      absurd (hv.ts_lt n (hv.ess_subset u.1 h.left n h.right)) (Nat.lt_irrefl n)
    have h3 : ¬ (u.1 ∈ ts ∧ n = n + 1) := fun h => by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hout : (∑ w : Fin (n + 2), F n w.1) = (ps.map (F n)).sum := by
    rw [← sum_filter_fin_eq_list_map (N := n + 2) hv.ps_nodup
        (fun x hx => by have := hv.ps_lt x hx; omega)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    have hwnot : w.1 ∉ ps := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hw
    have hle := splitCost_edgeFlowOn_le_cases hv hf n w.1
    have h1 : ¬ (n = n ∧ w.1 ∈ ps) := fun h => hwnot h.right
    have h2 : ¬ (n ∈ ps ∧ w.1 ∈ ess n) := fun h => absurd (hv.ps_lt n h.left) (Nat.lt_irrefl n)
    have h3 : ¬ (n ∈ ts ∧ w.1 = n + 1) := fun h => absurd (hv.ts_lt n h.left) (Nat.lt_irrefl n)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [hin0, hout, Nat.cast_zero, sub_zero] at hreq
  have hsum_eq : (ps.map (F n)).sum = (ps.map weight).sum := Nat.cast_injective hreq
  have hle_pt : ∀ u ∈ ps, F n u ≤ weight u := fun u hup => by
    have hle := splitCost_edgeFlowOn_le_cases hv hf n u
    have h2 : ¬ (n ∈ ps ∧ u ∈ ess n) := fun h => absurd (hv.ps_lt n h.left) (Nat.lt_irrefl n)
    have h3 : ¬ (n ∈ ts ∧ u = n + 1) := fun h => absurd (hv.ts_lt n h.left) (Nat.lt_irrefl n)
    rw [ite_eq_left ⟨rfl, hup⟩, ite_eq_right h2, ite_eq_right h3] at hle
    omega
  exact eq_of_le_of_sum_eq hle_pt hsum_eq hvp

/-- Conservation at `v ∈ ps` shows the outgoing flow to `ts` equals `weight v`. -/
private theorem abstractSplitWitness_row_sum (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    {v : ℕ} (hvp : v ∈ ps) :
    (ts.map (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
      ((List.finRange _).map f) v)).sum = weight v := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  let F := edgeFlowOn I.edges ((List.finRange I.m).map f)
  have hvlt := hv.ps_lt v hvp
  have hreq := splitCost_routes_eq_edgeFlowOn hv hf ⟨v, by omega⟩
  dsimp only at hreq
  rw [splitCostFlowInstance_d (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    Int.cast_zero] at hreq
  have hin : (∑ u : Fin (n + 2), F u.1 v) = weight v := by
    rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · exact splitCost_source_saturated hv hf hvp
    · intro u _ hne
      have hle := splitCost_edgeFlowOn_le_cases hv hf u.1 v
      have h1 : ¬ (u.1 = n ∧ v ∈ ps) := fun h => hne (Fin.ext h.left)
      have h2 : ¬ (u.1 ∈ ps ∧ v ∈ ess u.1) := fun h =>
        hv.disj hvp (hv.ess_subset u.1 h.left v h.right)
      have h3 : ¬ (u.1 ∈ ts ∧ v = n + 1) := fun h => by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
      exact Nat.eq_zero_of_le_zero hle
    · intro h; exact absurd (Finset.mem_univ _) h
  have hout : (∑ w : Fin (n + 2), F v w.1) = (ts.map (F v)).sum := by
    rw [← sum_filter_fin_eq_list_map (N := n + 2) hv.ts_nodup
        (fun x hx => by have := hv.ts_lt x hx; omega)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    have hwnot : w.1 ∉ ts := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hw
    have hle := splitCost_edgeFlowOn_le_cases hv hf v w.1
    have h1 : ¬ (v = n ∧ w.1 ∈ ps) := fun h => by omega
    have h2 : ¬ (v ∈ ps ∧ w.1 ∈ ess v) := fun h => hwnot (hv.ess_subset v hvp w.1 h.right)
    have h3 : ¬ (v ∈ ts ∧ w.1 = n + 1) := fun h => hv.disj hvp h.left
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [hin, hout] at hreq
  have hnat : ((ts.map (F v)).sum : ℝ) = (weight v : ℝ) := by linarith
  exact Nat.cast_injective hnat

/-- Conservation at `t ∈ ts` bounds the total flow received from `ps` by `caps[idxOf t]`. -/
private theorem abstractSplitWitness_col_sum (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    {t : ℕ} (htt : t ∈ ts) :
    (ps.map fun v => edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
      ((List.finRange _).map f) v t).sum ≤ caps.getD (ts.idxOf t) 0 := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  let F := edgeFlowOn I.edges ((List.finRange I.m).map f)
  have htlt := hv.ts_lt t htt
  have hreq := splitCost_routes_eq_edgeFlowOn hv hf ⟨t, by omega⟩
  dsimp only at hreq
  rw [splitCostFlowInstance_d (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    Int.cast_zero] at hreq
  have hout : (∑ w : Fin (n + 2), F t w.1) = F t (n + 1) := by
    rw [Finset.sum_eq_single ⟨n + 1, by omega⟩]
    · intro w _ hne
      have hle := splitCost_edgeFlowOn_le_cases hv hf t w.1
      have h1 : ¬ (t = n ∧ w.1 ∈ ps) := fun h => by omega
      have h2 : ¬ (t ∈ ps ∧ w.1 ∈ ess t) := fun h => hv.disj h.left htt
      have h3 : ¬ (t ∈ ts ∧ w.1 = n + 1) := fun h => hne (Fin.ext h.right)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
      exact Nat.eq_zero_of_le_zero hle
    · intro h; exact absurd (Finset.mem_univ _) h
  have hin : (∑ u : Fin (n + 2), F u.1 t) = (ps.map fun v => F v t).sum := by
    rw [← sum_filter_fin_eq_list_map (N := n + 2) hv.ps_nodup
        (fun x hx => by have := hv.ps_lt x hx; omega)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have hunot : u.1 ∉ ps := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
    have hle := splitCost_edgeFlowOn_le_cases hv hf u.1 t
    have h1 : ¬ (u.1 = n ∧ t ∈ ps) := fun h => hv.disj h.right htt
    have h2 : ¬ (u.1 ∈ ps ∧ t ∈ ess u.1) := fun h => hunot h.left
    have h3 : ¬ (u.1 ∈ ts ∧ t = n + 1) := fun h => by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [hout, hin] at hreq
  have heq_nat : (ps.map fun v => F v t).sum = F t (n + 1) := by
    have hreal : ((ps.map fun v => F v t).sum : ℝ) = (F t (n + 1) : ℝ) := by linarith
    exact Nat.cast_injective hreal
  have hcap := splitCost_edgeFlowOn_le_cases hv hf t (n + 1)
  have h1 : ¬ (t = n ∧ n + 1 ∈ ps) := fun h => by omega
  have h2 : ¬ (t ∈ ps ∧ n + 1 ∈ ess t) := fun h => hv.disj h.left htt
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨htt, rfl⟩] at hcap
  dsimp only [F, I] at heq_nat
  omega

/-- Any integral feasible flow of `splitCostFlowInstance` induces an `AbstractSplitWitness`. -/
theorem abstractSplitWitness_of_feasible (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ))) :
    AbstractSplitWitness ps ts caps weight ess
      (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
        ((List.finRange _).map f)) := by
  refine ⟨fun v hvp => abstractSplitWitness_row_sum hv hf hvp, fun v hvp t htt hpos => ?_,
    fun t htt => abstractSplitWitness_col_sum hv hf htt⟩
  by_contra hnot
  have hvlt := hv.ps_lt v hvp
  have htlt := hv.ts_lt t htt
  have hle := splitCost_edgeFlowOn_le_cases hv hf v t
  have h1 : ¬ (v = n ∧ t ∈ ps) := fun h => by omega
  have h2 : ¬ (v ∈ ps ∧ t ∈ ess v) := fun h => hnot h.right
  have h3 : ¬ (v ∈ ts ∧ t = n + 1) := fun h => by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
  omega

/-- Single-edge cost identity in `splitCostFlowInstance`: only `ps × ts` arcs carry nonzero cost. -/
private theorem splitCost_edge_cost_term (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ)))
    (j : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    ((I.edge j).cost : ℝ) * (f j : ℝ) =
      ((if (I.edge j).tail ∈ ps ∧ (I.edge j).head ∈ ts then
        (f j).toNat * crt (I.edge j).tail (I.edge j).head else 0 : ℕ) : ℝ) := by
  intro I
  have hmem : I.edge j ∈ (splitCostFlowInstance n ps ts caps weight crt ess).edges :=
    List.getElem_mem j.2
  have hfj : ((I.edge j).lower : ℝ) ≤ (f j : ℝ) := (hf.right j).left
  have hlow := (splitCost_edge_bounds (I.edge j) hmem).left
  have h0 : 0 ≤ f j := by
    have : (0 : ℝ) ≤ (f j : ℝ) := by simpa only [hlow, Int.cast_zero] using hfj
    exact_mod_cast this
  have htoNat : ((f j).toNat : ℝ) = (f j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  simp only [splitCostFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap] at hmem
  rcases hmem with (⟨v, hvp, heq⟩ | ⟨v, hvp, t, hte, heq⟩) | ⟨⟨t, c⟩, htc, heq⟩
  · rw [← heq]
    have hnp : n ∉ ps := fun h => absurd (hv.ps_lt n h) (Nat.lt_irrefl n)
    simp only [arc, hnp, false_and, ↓reduceIte, Int.cast_zero, zero_mul, Nat.cast_zero]
  · rw [← heq]
    have htt : t ∈ ts := hv.ess_subset v hvp t hte
    simp only [arc, hvp, htt, and_self, ↓reduceIte, Int.cast_natCast, Nat.cast_mul, htoNat]
    ring
  · rw [← heq]
    have hnt : n + 1 ∉ ts := fun h => by have := hv.ts_lt (n + 1) h; omega
    simp only [arc, hnt, and_false, ↓reduceIte, Int.cast_zero, zero_mul, Nat.cast_zero]

/-- Grouping edge cost contributions by endpoint pair `(u, w)` recovers `edgeFlowOn`. -/
private theorem splitCost_sum_group_eq (hv : SplitCostNetValid n ps ts caps ess)
    (f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ) :
    let I := splitCostFlowInstance n ps ts caps weight crt ess
    let F := edgeFlowOn I.edges ((List.finRange I.m).map f)
    (∑ u : Fin (n + 2), ∑ w : Fin (n + 2),
      if u.1 ∈ ps ∧ w.1 ∈ ts then F u.1 w.1 * crt u.1 w.1 else 0) =
    ∑ j : Fin I.m, if (I.edge j).tail ∈ ps ∧ (I.edge j).head ∈ ts then
      (f j).toNat * crt (I.edge j).tail (I.edge j).head else 0 := by
  intro I F
  have hvalid := splitCostFlowInstance_isValid (weight := weight) (crt := crt) hv
  have hrew : ∀ u w : Fin (n + 2),
      (if u.1 ∈ ps ∧ w.1 ∈ ts then F u.1 w.1 * crt u.1 w.1 else 0) =
      ∑ j : Fin I.m,
        if (I.edge j).tail = u.1 ∧ (I.edge j).head = w.1 then
          (if u.1 ∈ ps ∧ w.1 ∈ ts then (f j).toNat * crt u.1 w.1 else 0)
        else 0 := fun u w => by
    unfold F edgeFlowOn
    split_ifs with h
    · rw [← sum_fin_eq_list_map_zip (I := I)
          (G := fun e z => if e.tail = u.1 ∧ e.head = w.1 then z.toNat else 0),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp only [Nat.zero_mul]
    · symm; exact Finset.sum_eq_zero fun j _ => by split_ifs <;> rfl
  simp_rw [hrew]
  trans (∑ j : Fin I.m, ∑ u : Fin (n + 2), ∑ w : Fin (n + 2),
      if (I.edge j).tail = u.1 ∧ (I.edge j).head = w.1 then
        (if u.1 ∈ ps ∧ w.1 ∈ ts then (f j).toNat * crt u.1 w.1 else 0)
      else 0)
  · rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hvalid.left (I.edge j) (List.getElem_mem j.2)).left
    have h2 := (hvalid.left (I.edge j) (List.getElem_mem j.2)).right
    rw [Finset.sum_eq_single ⟨(I.edge j).tail, h1⟩]
    · rw [Finset.sum_eq_single ⟨(I.edge j).head, h2⟩]
      · simp only [and_self, ↓reduceIte]
      · intro w _ hne
        have hne' : (I.edge j).head ≠ w.1 := fun h => hne (Fin.ext h.symm)
        simp only [hne', and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hne
      refine Finset.sum_eq_zero fun w _ => ?_
      have hne' : (I.edge j).tail ≠ u.1 := fun h => hne (Fin.ext h.symm)
      simp only [hne', false_and, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The cost of an integral feasible flow of `splitCostFlowInstance` equals `abstractSplitCost`
of its extracted split-assignment. -/
theorem splitCost_cost_eq_abstractSplitCost (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hf : (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible (fun j => (f j : ℝ))) :
    (splitCostFlowInstance n ps ts caps weight crt ess).cost (fun j => (f j : ℝ)) =
      (abstractSplitCost ps ts crt
        (edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
          ((List.finRange _).map f)) : ℝ) := by
  let I := splitCostFlowInstance n ps ts caps weight crt ess
  let F := edgeFlowOn I.edges ((List.finRange I.m).map f)
  have hnat_sum :
      (∑ j : Fin I.m, if (I.edge j).tail ∈ ps ∧ (I.edge j).head ∈ ts then
        (f j).toNat * crt (I.edge j).tail (I.edge j).head else 0) =
      abstractSplitCost ps ts crt F := by
    rw [← splitCost_sum_group_eq hv f]
    dsimp only [F, I]
    unfold abstractSplitCost
    rw [← sum_filter_fin_eq_list_map (N := n + 2) hv.ps_nodup
        (fun x hx => by have := hv.ps_lt x hx; omega), Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hup : u.1 ∈ ps
    · rw [ite_eq_left hup,
        ← sum_filter_fin_eq_list_map (N := n + 2) hv.ts_nodup
          (fun x hx => by have := hv.ts_lt x hx; omega), Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hwt : w.1 ∈ ts <;> simp only [hup, hwt, and_self, and_false, ↓reduceIte]
    · rw [ite_eq_right hup]
      exact Finset.sum_eq_zero fun w _ => by simp only [hup, false_and, ↓reduceIte]
  unfold MinCostFlow.Instance.cost
  rw [Finset.sum_congr rfl fun j _ => splitCost_edge_cost_term hv hf j, ← Nat.cast_sum, hnat_sum]

end FlowToWitness

section WitnessToFlow

variable {n : ℕ} {ps ts caps : List ℕ} {weight : ℕ → ℕ} {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}

/-- Flow assigned to each edge of `splitCostFlowInstance` by an `AbstractSplitWitness`. -/
private def witnessFlowOnEdge (n : ℕ) (ps : List ℕ) (weight : ℕ → ℕ)
    (β : ℕ → ℕ → ℕ) (e : Edge) : ℝ :=
  if e.tail = n then (weight e.head : ℝ)
  else if e.head = n + 1 then ((ps.map fun v => β v e.tail).sum : ℝ)
  else (β e.tail e.head : ℝ)

private theorem witnessFlowOnEdge_src (v u : ℕ) (c : ℤ) (β : ℕ → ℕ → ℕ) :
    witnessFlowOnEdge n ps weight β (arc n v u c) = (weight v : ℝ) := by
  unfold witnessFlowOnEdge; simp only [arc, ↓reduceIte]

private theorem witnessFlowOnEdge_mid {v t : ℕ} (hv : v < n) (ht : t < n) (u : ℕ) (c : ℤ)
    (β : ℕ → ℕ → ℕ) :
    witnessFlowOnEdge n ps weight β (arc v t u c) = (β v t : ℝ) := by
  unfold witnessFlowOnEdge
  simp only [arc, show v ≠ n by omega, show t ≠ n + 1 by omega, ↓reduceIte]

private theorem witnessFlowOnEdge_sink {t : ℕ} (ht : t < n) (u : ℕ) (c : ℤ) (β : ℕ → ℕ → ℕ) :
    witnessFlowOnEdge n ps weight β (arc t (n + 1) u c) = ((ps.map fun v => β v t).sum : ℝ) := by
  unfold witnessFlowOnEdge
  simp only [arc, show t ≠ n by omega, ↓reduceIte]

private theorem witnessFlow_bounds (hv : SplitCostNetValid n ps ts caps ess)
    {β : ℕ → ℕ → ℕ} (hβ : AbstractSplitWitness ps ts caps weight ess β)
    (j : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m) :
    let e := (splitCostFlowInstance n ps ts caps weight crt ess).edge j
    (e.lower : ℝ) ≤ witnessFlowOnEdge n ps weight β e ∧
      witnessFlowOnEdge n ps weight β e ≤ (e.upper : ℝ) := by
  intro e
  have hmem : e ∈ (splitCostFlowInstance n ps ts caps weight crt ess).edges := List.getElem_mem j.2
  simp only [splitCostFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap] at hmem
  rcases hmem with (⟨v, hvp, heq⟩ | ⟨v, hvp, t, hte, heq⟩) | ⟨⟨t, c⟩, htc, heq⟩
  · rw [← heq, witnessFlowOnEdge_src]
    simp only [arc, Int.cast_zero, Int.cast_natCast, Nat.cast_nonneg, le_refl, and_self]
  · have hvlt := hv.ps_lt v hvp
    have htt := hv.ess_subset v hvp t hte
    have htlt := hv.ts_lt t htt
    rw [← heq, witnessFlowOnEdge_mid hvlt htlt]
    simp only [arc, Int.cast_zero, Int.cast_natCast, Nat.cast_nonneg, true_and]
    have hle : β v t ≤ weight v := by
      rw [← hβ.row_sum v hvp]
      exact List.le_sum_of_mem (List.mem_map_of_mem htt)
    exact_mod_cast hle
  · have htt : t ∈ ts := (List.of_mem_zip htc).left
    have htlt := hv.ts_lt t htt
    have hc_eq : c = caps.getD (ts.idxOf t) 0 :=
      getD_idxOf_of_mem_zip hv.ts_nodup hv.caps_length htc
    rw [← heq]
    dsimp only
    rw [witnessFlowOnEdge_sink htlt]
    simp only [arc, Int.cast_zero, Int.cast_natCast, Nat.cast_nonneg, true_and]
    have hle_c : (ps.map fun v => β v t).sum ≤ c := hc_eq ▸ hβ.col_sum t htt
    have hle_W : (ps.map fun v => β v t).sum ≤ (ps.map weight).sum :=
      list_sum_le_of_forall_le fun v hvp => by
        rw [← hβ.row_sum v hvp]
        exact List.le_sum_of_mem (List.mem_map_of_mem htt)
    exact_mod_cast le_min hle_c hle_W

private theorem witnessFlow_routes_E1 (hv : SplitCostNetValid n ps ts caps ess) (β : ℕ → ℕ → ℕ)
    (x : ℕ) :
    (ps.map fun v => (arc n v (weight v) 0).b x *
      witnessFlowOnEdge n ps weight β (arc n v (weight v) 0)).sum =
      (if x = n then ((ps.map weight).sum : ℝ) else 0) -
        (if x ∈ ps then (weight x : ℝ) else 0) := by
  have hpt : ∀ v ∈ ps, (arc n v (weight v) 0).b x *
      witnessFlowOnEdge n ps weight β (arc n v (weight v) 0) =
      (if x = n then (weight v : ℝ) else 0) - (if x = v then (weight v : ℝ) else 0) :=
    fun v _ => by
      rw [witnessFlowOnEdge_src]
      dsimp only [Edge.b, arc]
      exact b_mul_eq_ite_sub _ _ _ _
  rw [List.map_congr_left hpt, sum_map_sub,
    sum_map_ite_of_nodup_symm hv.ps_nodup (fun v => (weight v : ℝ)) x]
  congr 1
  by_cases hxn : x = n
  · simp only [hxn, ↓reduceIte, Nat.cast_list_sum, List.map_map, Function.comp_def]
  · simp only [hxn, ↓reduceIte]
    exact sum_map_eq_zero_of_forall fun _ _ => rfl

private theorem witnessFlow_routes_E2 (hv : SplitCostNetValid n ps ts caps ess)
    {β : ℕ → ℕ → ℕ} (hβ : AbstractSplitWitness ps ts caps weight ess β) (x : ℕ) :
    (ps.map fun v => ((ess v).map fun t => (arc v t (weight v) (crt v t)).b x *
      witnessFlowOnEdge n ps weight β (arc v t (weight v) (crt v t))).sum).sum =
      (if x ∈ ps then (weight x : ℝ) else 0) -
        (if x ∈ ts then ((ps.map fun v => β v x).sum : ℝ) else 0) := by
  have hrow : ∀ v ∈ ps, ((ess v).map fun t => (arc v t (weight v) (crt v t)).b x *
      witnessFlowOnEdge n ps weight β (arc v t (weight v) (crt v t))).sum =
      (if x = v then (weight v : ℝ) else 0) - (if x ∈ ts then (β v x : ℝ) else 0) :=
    fun v hvp => by
      have hvlt := hv.ps_lt v hvp
      have hpt : ∀ t ∈ ess v, (arc v t (weight v) (crt v t)).b x *
          witnessFlowOnEdge n ps weight β (arc v t (weight v) (crt v t)) =
          (if x = v then (β v t : ℝ) else 0) - (if x = t then (β v t : ℝ) else 0) :=
        fun t hte => by
          have htlt := hv.ts_lt t (hv.ess_subset v hvp t hte)
          rw [witnessFlowOnEdge_mid hvlt htlt]
          dsimp only [Edge.b, arc]
          exact b_mul_eq_ite_sub _ _ _ _
      rw [List.map_congr_left hpt, sum_map_sub,
        sum_map_ite_of_nodup_symm (hv.ess_nodup v hvp) (fun t => (β v t : ℝ)) x]
      congr 1
      · by_cases hxv : x = v
        · simp only [hxv, ↓reduceIte]
          have hsub := sum_sublist_eq_of_zero (hv.ess_nodup v hvp) hv.ts_nodup
            (hv.ess_subset v hvp) (fun t htt hne => by
              by_contra hnz; exact hne (hβ.mem_ess v hvp t htt (Nat.pos_of_ne_zero hnz)))
          have hsum_nat : ((ess v).map (β v)).sum = weight v := hsub.trans (hβ.row_sum v hvp)
          have hcast : ((ess v).map fun t => (β v t : ℝ)).sum = (((ess v).map (β v)).sum : ℝ) := by
            simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
          rw [hcast, hsum_nat]
        · simp only [hxv, ↓reduceIte]
          exact sum_map_eq_zero_of_forall fun _ _ => rfl
      · by_cases hxe : x ∈ ess v
        · rw [ite_eq_left hxe, ite_eq_left (hv.ess_subset v hvp x hxe)]
        · rw [ite_eq_right hxe]
          by_cases hxt : x ∈ ts
          · rw [ite_eq_left hxt]
            have h0 : β v x = 0 := by
              by_contra hnz; exact hxe (hβ.mem_ess v hvp x hxt (Nat.pos_of_ne_zero hnz))
            rw [h0, Nat.cast_zero]
          · rw [ite_eq_right hxt]
  rw [List.map_congr_left hrow, sum_map_sub,
    sum_map_ite_of_nodup_symm hv.ps_nodup (fun v => (weight v : ℝ)) x]
  congr 1
  by_cases hxt : x ∈ ts
  · simp only [hxt, ↓reduceIte, Nat.cast_list_sum, List.map_map, Function.comp_def]
  · simp only [hxt, ↓reduceIte]
    exact sum_map_eq_zero_of_forall fun _ _ => rfl

private theorem witnessFlow_routes_E3 (hv : SplitCostNetValid n ps ts caps ess)
    {β : ℕ → ℕ → ℕ} (hβ : AbstractSplitWitness ps ts caps weight ess β) (x : ℕ) :
    ((ts.zip caps).map fun tc =>
      (arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0).b x *
      witnessFlowOnEdge n ps weight β
        (arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0)).sum =
      (if x ∈ ts then ((ps.map fun v => β v x).sum : ℝ) else 0) -
        (if x = n + 1 then ((ps.map weight).sum : ℝ) else 0) := by
  have hpt : ∀ tc ∈ ts.zip caps,
      (arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0).b x *
      witnessFlowOnEdge n ps weight β
        (arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0) =
      (if x = tc.1 then ((ps.map fun v => β v tc.1).sum : ℝ) else 0) -
        (if x = n + 1 then ((ps.map fun v => β v tc.1).sum : ℝ) else 0) := fun tc htc => by
    have htlt := hv.ts_lt tc.1 (List.of_mem_zip htc).left
    rw [witnessFlowOnEdge_sink htlt]
    dsimp only [Edge.b, arc]
    exact b_mul_eq_ite_sub _ _ _ _
  rw [List.map_congr_left hpt,
    sum_zip_fst_eq hv.caps_length (f := fun t =>
      (if x = t then ((ps.map fun v => β v t).sum : ℝ) else 0) -
        (if x = n + 1 then ((ps.map fun v => β v t).sum : ℝ) else 0)),
    sum_map_sub,
    sum_map_ite_of_nodup_symm hv.ts_nodup (fun t => ((ps.map fun v => β v t).sum : ℝ)) x]
  congr 1
  by_cases hxn : x = n + 1
  · simp only [hxn, ↓reduceIte]
    have htot : (ts.map fun t => (ps.map fun v => β v t).sum).sum = (ps.map weight).sum := by
      rw [sum_list_comm]
      congr 1
      exact List.map_congr_left fun v hvp => hβ.row_sum v hvp
    rw [← htot]
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
  · simp only [hxn, ↓reduceIte]
    exact sum_map_eq_zero_of_forall fun _ _ => rfl

private theorem witnessFlow_routes (hv : SplitCostNetValid n ps ts caps ess)
    {β : ℕ → ℕ → ℕ} (hβ : AbstractSplitWitness ps ts caps weight ess β) :
    (splitCostFlowInstance n ps ts caps weight crt ess).Routes
      (fun j => witnessFlowOnEdge n ps weight β
        ((splitCostFlowInstance n ps ts caps weight crt ess).edge j)) := by
  intro x
  dsimp only
  rw [sum_fin_eq_list_map_edges (G := fun e => e.b x.1 * witnessFlowOnEdge n ps weight β e),
    splitCostFlowInstance_d x.2]
  simp only [splitCostFlowInstance, List.map_append, List.sum_append, List.map_map,
    sum_map_flatMap, Function.comp_def]
  rw [witnessFlow_routes_E1 hv β x.1, witnessFlow_routes_E2 hv hβ x.1,
    witnessFlow_routes_E3 hv hβ x.1]
  by_cases h1 : x.1 = n
  · have h2 : x.1 ≠ n + 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
    simp only [Int.cast_natCast]; ring
  · by_cases h2 : x.1 = n + 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      simp only [Int.cast_neg, Int.cast_natCast]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      simp only [Int.cast_zero]; ring

/-- Every `AbstractSplitWitness` yields a feasible flow of `splitCostFlowInstance` with cost equal
to `abstractSplitCost`. -/
theorem exists_feasible_of_abstractSplitWitness (hv : SplitCostNetValid n ps ts caps ess)
    {β : ℕ → ℕ → ℕ} (hβ : AbstractSplitWitness ps ts caps weight ess β) :
    ∃ g : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℝ,
      (splitCostFlowInstance n ps ts caps weight crt ess).IsFeasible g ∧
      (splitCostFlowInstance n ps ts caps weight crt ess).cost g =
        (abstractSplitCost ps ts crt β : ℝ) := by
  refine ⟨fun j => witnessFlowOnEdge n ps weight β
      ((splitCostFlowInstance n ps ts caps weight crt ess).edge j),
    ⟨witnessFlow_routes hv hβ, witnessFlow_bounds hv hβ⟩, ?_⟩
  unfold MinCostFlow.Instance.cost
  dsimp only
  rw [sum_fin_eq_list_map_edges (G := fun e => (e.cost : ℝ) * witnessFlowOnEdge n ps weight β e)]
  simp only [splitCostFlowInstance, List.map_append, List.sum_append, List.map_map,
    sum_map_flatMap, Function.comp_def]
  have h1 : (ps.map fun v => ((arc n v (weight v) 0).cost : ℝ) *
      witnessFlowOnEdge n ps weight β (arc n v (weight v) 0)).sum = 0 :=
    sum_map_eq_zero_of_forall fun _ _ => by simp only [arc, Int.cast_zero, zero_mul]
  have h3 : ((ts.zip caps).map fun tc =>
      ((arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0).cost : ℝ) *
      witnessFlowOnEdge n ps weight β
        (arc tc.1 (n + 1) (min tc.2 (ps.map weight).sum) 0)).sum = 0 :=
    sum_map_eq_zero_of_forall fun _ _ => by simp only [arc, Int.cast_zero, zero_mul]
  rw [h1, h3, zero_add, add_zero]
  have h2 : ∀ v ∈ ps, ((ess v).map fun t => ((arc v t (weight v) (crt v t)).cost : ℝ) *
      witnessFlowOnEdge n ps weight β (arc v t (weight v) (crt v t))).sum =
      ((ts.map fun t => β v t * crt v t).sum : ℝ) := fun v hvp => by
    have hvlt := hv.ps_lt v hvp
    have hpt : ∀ t ∈ ess v, ((arc v t (weight v) (crt v t)).cost : ℝ) *
        witnessFlowOnEdge n ps weight β (arc v t (weight v) (crt v t)) =
        ((β v t * crt v t : ℕ) : ℝ) := fun t hte => by
      have htlt := hv.ts_lt t (hv.ess_subset v hvp t hte)
      rw [witnessFlowOnEdge_mid hvlt htlt]
      dsimp only [arc]
      rw [Int.cast_natCast, Nat.cast_mul, mul_comm]
    rw [List.map_congr_left hpt]
    have hsub := sum_sublist_eq_of_zero (f := fun t => β v t * crt v t)
      (hv.ess_nodup v hvp) hv.ts_nodup
      (hv.ess_subset v hvp) (fun t htt hne => by
        have h0 : β v t = 0 := by
          by_contra hnz; exact hne (hβ.mem_ess v hvp t htt (Nat.pos_of_ne_zero hnz))
        rw [h0, Nat.zero_mul])
    rw [← hsub]
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [List.map_congr_left h2]
  unfold abstractSplitCost
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]

/-- `splitCostFlowInstance` has no feasible flow iff no `AbstractSplitWitness` exists. -/
theorem splitCostFlowInstance_infeasible_iff (hv : SplitCostNetValid n ps ts caps ess)
    {out : List ℕ}
    (hout : (splitCostFlowInstance n ps ts caps weight crt ess).IsCorrectAnswer out) :
    out = [0] ↔ ¬ ∃ β, AbstractSplitWitness ps ts caps weight ess β := by
  rcases hout with ⟨rfl, hno⟩ | ⟨f, hmin, rfl⟩
  · refine ⟨fun _ ⟨β, hβ⟩ => ?_, fun _ => rfl⟩
    obtain ⟨g, hg, _⟩ := exists_feasible_of_abstractSplitWitness (crt := crt) hv hβ
    exact hno g hg
  · refine ⟨fun h => ?_, fun hno => absurd ⟨_, abstractSplitWitness_of_feasible hv hmin.left⟩ hno⟩
    cases h

/-- An integral minimum-cost flow of `splitCostFlowInstance` yields a minimum-cost
`AbstractSplitWitness`. -/
theorem abstractSplitWitness_minCost (hv : SplitCostNetValid n ps ts caps ess)
    {f : Fin (splitCostFlowInstance n ps ts caps weight crt ess).m → ℤ}
    (hmin : (splitCostFlowInstance n ps ts caps weight crt ess).IsMinCostFlow
      (fun j => (f j : ℝ))) :
    let α := edgeFlowOn (splitCostFlowInstance n ps ts caps weight crt ess).edges
      ((List.finRange _).map f)
    AbstractSplitWitness ps ts caps weight ess α ∧
      ∀ β, AbstractSplitWitness ps ts caps weight ess β →
        abstractSplitCost ps ts crt α ≤ abstractSplitCost ps ts crt β := by
  refine ⟨abstractSplitWitness_of_feasible hv hmin.left, fun β hβ => ?_⟩
  obtain ⟨g, hg, hcost_g⟩ := exists_feasible_of_abstractSplitWitness (crt := crt) hv hβ
  have hle := hmin.right g hg
  rw [splitCost_cost_eq_abstractSplitCost hv hmin.left, hcost_g] at hle
  exact_mod_cast hle

end WitnessToFlow

end Papers.arxiv_2608_30945.RAM

end
