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
import Mathlib.Data.Nat.Digits.Lemmas
import Papers.arxiv_2608_30945.Flow.Augment

/-!
# Return-arc maximum flow reduction for minimum-cost flow instances

Proves the standard reduction of `s`–`t` maximum flow on `MaxFlow.matrixOfArcs N arcs` to a
minimum-cost circulation (`returnArcInstance N arcs s t K`): give all forward arcs from `arcs`
lower capacity `0` and cost `0`, append a return arc `(t, s)` of capacity `K` and cost `-1`, and
set every vertex demand to `0`.

Both `essentialFlowInstance` (`RAM/Bridge/Essential.lean`) and `matchingFlowInstance`
(`RAM/Bridge/Matching.lean`) have this exact form.

## Main definitions

* `returnArcInstance`: the minimum-cost flow instance with forward arcs `arcs` and return arc
  `(t, s)` of capacity `K` and cost `-1`.
* `returnArcAggFlow`: aggregates an integral feasible flow of `returnArcInstance` across parallel
  forward arcs into a `MaxFlow.network (matrixOfArcs N arcs)` flow.
* `HasResidualArc`: single-step residual reachability on an edge list and integer flow values.

## Main results

* `returnArcInstance_isValid`, `returnArcInstance_zero_isFeasible`,
  `returnArcInstance_answer_exists_minCostFlow`: validity and non-emptiness of feasible flows.
* `returnArcAggFlow_value`, `returnArcInstance_cost`: the aggregated flow value equals the return
  arc flow, and the instance cost is its negation.
* `returnArcAggFlow_isMaxFlow`: if every `s`–`t` flow on `matrixOfArcs N arcs` has value in
  `[0, K]`, then an integral minimum-cost flow of `returnArcInstance` aggregates to a maximum flow.
* `hasResidualArc_iff_resCap_pos`: residual edges of the arc list coincide with positive residual
  capacities of the aggregated flow.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow MaxFlow Cslib.Algorithms.Lean.MaxFlow

section ReturnArcDefs

/-- A minimum-cost circulation instance representing `s`–`t` maximum flow on `matrixOfArcs N arcs`:
all arcs in `arcs` have lower capacity `0` and cost `0`, followed by a single return arc `(t, s)`
of capacity `K` and cost `-1`, with zero demand at every node. -/
@[expose] def returnArcInstance (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ) :
    MinCostFlow.Instance :=
  { n := N
    edges := arcs.map (fun a => arc a.1 a.2.1 a.2.2 0) ++ [arc t s K (-1)]
    demand := List.replicate N 0 }

/-- Forward residual arc from `a` to `b` on an edge `e` carrying flow `val`:
`e` runs from `a` to `b` and is unsaturated (`val < e.upper`). -/
structure IsFwdResidualArc (e : Edge) (val : ℤ) (a b : ℕ) : Prop where
  /-- The edge starts at `a`. -/
  tail : e.tail = a
  /-- The edge ends at `b`. -/
  head : e.head = b
  /-- The flow on the edge is strictly below its upper capacity. -/
  unsaturated : val < e.upper

/-- Backward residual arc from `a` to `b` on an edge `e` carrying flow `val`:
`e` runs from `b` to `a` and carries positive flow (`0 < val`). -/
structure IsBwdResidualArc (e : Edge) (val : ℤ) (a b : ℕ) : Prop where
  /-- The edge ends at `a`. -/
  head : e.head = a
  /-- The edge starts at `b`. -/
  tail : e.tail = b
  /-- The flow on the edge is strictly positive. -/
  positive : 0 < val

/-- Single-step residual reachability from `a` to `b` on an edge list `edges` with integer flow
values `flows`: either a forward arc `(a, b)` is unsaturated (`val < upper`), or a backward arc
`(b, a)` carries positive flow (`0 < val`). -/
@[expose] def HasResidualArc (edges : List Edge) (flows : List ℤ) (a b : ℕ) : Prop :=
  ∃ ef ∈ edges.zip flows,
    IsFwdResidualArc ef.1 ef.2 a b ∨ IsBwdResidualArc ef.1 ef.2 a b

/-- Number of edges in `returnArcInstance N arcs s t K`. -/
theorem returnArcInstance_m (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ) :
    (returnArcInstance N arcs s t K).m = arcs.length + 1 := by
  simp only [MinCostFlow.Instance.m, returnArcInstance, List.length_append, List.length_map,
    List.length_singleton]

/-- Index of the return arc in `returnArcInstance`. -/
@[expose] def returnArcIdx (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ) :
    Fin (returnArcInstance N arcs s t K).m :=
  ⟨arcs.length, by rw [returnArcInstance_m]; omega⟩

/-- Embed a forward arc index into `Fin (returnArcInstance N arcs s t K).m`. -/
@[expose] def fwdArcIdx (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ) (j : Fin arcs.length) :
    Fin (returnArcInstance N arcs s t K).m :=
  ⟨j.1, by rw [returnArcInstance_m]; omega⟩

/-- Transport `IsFeasible` along an equality of instances. -/
theorem isFeasible_of_eq {I₁ I₂ : MinCostFlow.Instance} (h : I₁ = I₂)
    {f : Fin I₁.m → ℝ} (hf : I₁.IsFeasible f) :
    I₂.IsFeasible (fun j => f (j.cast (congrArg MinCostFlow.Instance.m h).symm)) := by
  cases h; exact hf

/-- Transport `IsMinCostFlow` along an equality of instances. -/
theorem isMinCostFlow_of_eq {I₁ I₂ : MinCostFlow.Instance} (h : I₁ = I₂)
    {f : Fin I₁.m → ℝ} (hf : I₁.IsMinCostFlow f) :
    I₂.IsMinCostFlow (fun j => f (j.cast (congrArg MinCostFlow.Instance.m h).symm)) := by
  cases h; exact hf

/-- Transport the zipped non-return edge/flow list along an equality of instances. -/
theorem zip_dropLast_of_eq {I₁ I₂ : MinCostFlow.Instance} (h : I₁ = I₂) (f : Fin I₁.m → ℤ) :
    I₁.edges.dropLast.zip ((List.finRange I₁.m).map f) =
      I₂.edges.dropLast.zip ((List.finRange I₂.m).map
        fun j => f (j.cast (congrArg MinCostFlow.Instance.m h).symm)) := by
  cases h; rfl

end ReturnArcDefs

section Helpers

/-- Sum of `l.map g` written as a finite sum over `Fin l.length`. -/
theorem sum_map_eq_sum_fin {α β : Type*} [AddCommMonoid β] (l : List α) (g : α → β) :
    (l.map g).sum = ∑ j : Fin l.length, g l[j.1] := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]

private theorem getD_replicate_zero (N v : ℕ) : (List.replicate N (0 : ℤ)).getD v 0 = 0 := by
  by_cases hv : v < N
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hv),
      Option.getD_some, List.getElem_replicate]
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [List.length_replicate]; omega),
      Option.getD_none]

private theorem returnArcInstance_d (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K v : ℕ) :
    (returnArcInstance N arcs s t K).d v = 0 :=
  getD_replicate_zero N v

private theorem returnArcInstance_edge_fwd {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (j : Fin arcs.length) :
    (returnArcInstance N arcs s t K).edge ⟨j.1, by rw [returnArcInstance_m]; omega⟩ =
      arc arcs[j.1].1 arcs[j.1].2.1 arcs[j.1].2.2 0 := by
  simp only [MinCostFlow.Instance.edge, returnArcInstance]
  rw [List.getElem_append_left (by simp only [List.length_map]; exact j.2), List.getElem_map]

private theorem returnArcInstance_edge_ret (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ) :
    (returnArcInstance N arcs s t K).edge
      ⟨arcs.length, by rw [returnArcInstance_m]; omega⟩ = arc t s K (-1) := by
  simp only [MinCostFlow.Instance.edge, returnArcInstance]
  rw [List.getElem_append_right (by simp only [List.length_map]; exact le_rfl)]
  simp only [List.length_map, Nat.sub_self, List.getElem_singleton]

private theorem sum_fin_returnArc {β : Type*} [AddCommMonoid β]
    {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (g : Fin (returnArcInstance N arcs s t K).m → β) :
    (∑ j : Fin (returnArcInstance N arcs s t K).m, g j) =
      (∑ j : Fin arcs.length, g (fwdArcIdx N arcs s t K j)) + g (returnArcIdx N arcs s t K) := by
  have hm := returnArcInstance_m N arcs s t K
  rw [← Fin.sum_congr' g hm.symm, Fin.sum_univ_castSucc]
  rfl

end Helpers

section ReturnArcBridge

/-- Validity of `returnArcInstance` when all arc endpoints and `s, t` are `< N`. -/
theorem returnArcInstance_isValid {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hs : s < N) (ht : t < N) :
    (returnArcInstance N arcs s t K).IsValid := by
  refine ⟨fun e he => ?_, List.length_replicate⟩
  simp only [returnArcInstance, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨a, ha, rfl⟩ | rfl
  · exact harcs a ha
  · exact ⟨ht, hs⟩

/-- The zero flow is feasible for every `returnArcInstance`. -/
theorem returnArcInstance_zero_isFeasible (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ) :
    (returnArcInstance N arcs s t K).IsFeasible (fun _ => 0) := by
  refine ⟨fun v => ?_, fun j => ?_⟩
  · simp only [mul_zero, Finset.sum_const_zero, MinCostFlow.Instance.d, returnArcInstance,
      getD_replicate_zero, Int.cast_zero]
  · have hm := returnArcInstance_m N arcs s t K
    by_cases hj : j.1 < arcs.length
    · have hj_eq : j = fwdArcIdx N arcs s t K ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hj_eq, fwdArcIdx, returnArcInstance_edge_fwd]
      simp only [arc, Int.cast_zero, le_refl, Int.cast_natCast, Nat.cast_nonneg, and_self]
    · have hj_eq : j = returnArcIdx N arcs s t K :=
        Fin.ext (by dsimp only [returnArcIdx]; omega)
      rw [hj_eq, returnArcIdx, returnArcInstance_edge_ret]
      simp only [arc, Int.cast_zero, le_refl, Int.cast_natCast, Nat.cast_nonneg, and_self]

/-- Any correct answer for `returnArcInstance` is not `[0]` and encodes an integral minimum-cost
flow. -/
theorem returnArcInstance_answer_exists_minCostFlow {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    {out : List ℕ} (hout : (returnArcInstance N arcs s t K).IsCorrectAnswer out) :
    ∃ f : Fin (returnArcInstance N arcs s t K).m → ℤ,
      (returnArcInstance N arcs s t K).IsMinCostFlow (fun j => (f j : ℝ)) ∧
        out = 1 :: (List.finRange (returnArcInstance N arcs s t K).m).flatMap
          fun j => encodeInt (returnArcInstance N arcs s t K).limbWidth (f j) := by
  rcases hout with ⟨_, hno⟩ | hsome
  · exact absurd (returnArcInstance_zero_isFeasible N arcs s t K) (hno _)
  · exact hsome

/-- Flow bounds for a feasible integral flow `f` of `returnArcInstance N arcs s t K`:
every forward arc carries flow in `[0, cap]` and the return arc carries flow in `[0, K]`. -/
structure ReturnArcFlowBounds {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (f : Fin (returnArcInstance N arcs s t K).m → ℤ) : Prop where
  /-- Every forward arc carries nonnegative flow. -/
  fwd_nonneg : ∀ j : Fin arcs.length, 0 ≤ f (fwdArcIdx N arcs s t K j)
  /-- Every forward arc carries flow at most its capacity. -/
  fwd_le_cap : ∀ j : Fin arcs.length, f (fwdArcIdx N arcs s t K j) ≤ arcs[j.1].2.2
  /-- The return arc carries nonnegative flow. -/
  ret_nonneg : 0 ≤ f (returnArcIdx N arcs s t K)
  /-- The return arc carries flow at most `K`. -/
  ret_le : f (returnArcIdx N arcs s t K) ≤ K

/-- For a feasible integral flow `f` of `returnArcInstance`, every forward arc carries flow in
`[0, cap]` and the return arc carries flow in `[0, K]`. -/
theorem returnArcInstance_flow_bounds {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ))) :
    ReturnArcFlowBounds f := by
  have hfwd : ∀ j : Fin arcs.length,
      0 ≤ f (fwdArcIdx N arcs s t K j) ∧ f (fwdArcIdx N arcs s t K j) ≤ arcs[j.1].2.2 := by
    intro j
    have h := hf.right (fwdArcIdx N arcs s t K j)
    rw [fwdArcIdx, returnArcInstance_edge_fwd] at h
    simp only [arc, Int.cast_zero, Int.cast_natCast] at h
    exact ⟨by exact_mod_cast h.left, by exact_mod_cast h.right⟩
  have hret := hf.right (returnArcIdx N arcs s t K)
  rw [returnArcIdx, returnArcInstance_edge_ret] at hret
  simp only [arc, Int.cast_zero, Int.cast_natCast] at hret
  exact ⟨fun j => (hfwd j).left, fun j => (hfwd j).right,
    by exact_mod_cast hret.left, by exact_mod_cast hret.right⟩

/-- Raw aggregated flow on `(u, w)` obtained by summing an integral feasible flow `f` over all
forward arcs from `u` to `w`. -/
@[expose] def returnArcAggFun {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (f : Fin (returnArcInstance N arcs s t K).m → ℤ) (u w : ℕ) : ℕ :=
  ∑ j : Fin arcs.length,
    if arcs[j.1].1 = u ∧ arcs[j.1].2.1 = w then (f (fwdArcIdx N arcs s t K j)).toNat else 0

private theorem returnArcAggFun_le_cap {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ)))
    {u w : ℕ} (hu : u < N) (hw : w < N) :
    returnArcAggFun f u w ≤ entry (matrixOfArcs N arcs) u w := by
  rw [entry_matrixOfArcs arcs hu hw, sum_map_eq_sum_fin]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · have hle := (returnArcInstance_flow_bounds hf).fwd_le_cap j
    omega
  · exact le_rfl

private theorem sum_aggFun_out_eq {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    (f : Fin (returnArcInstance N arcs s t K).m → ℤ) (x : ℕ) :
    (∑ w : Fin N, returnArcAggFun f x w.1) =
      ∑ j : Fin arcs.length,
        if x = arcs[j.1].1 then (f (fwdArcIdx N arcs s t K j)).toNat else 0 := by
  unfold returnArcAggFun
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt : arcs[j.1].2.1 < N := (harcs arcs[j.1] (List.getElem_mem j.2)).right
  rw [Finset.sum_eq_single ⟨arcs[j.1].2.1, hj_lt⟩]
  · by_cases hx : x = arcs[j.1].1
    · simp only [hx, and_self, ↓reduceIte]
    · have hx' : arcs[j.1].1 ≠ x := Ne.symm hx
      simp only [hx, hx', false_and, ↓reduceIte]
  · intro w _ hne
    have hne' : arcs[j.1].2.1 ≠ w.1 := fun h => hne (Fin.ext h.symm)
    simp only [hne', and_false, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_aggFun_in_eq {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    (f : Fin (returnArcInstance N arcs s t K).m → ℤ) (x : ℕ) :
    (∑ u : Fin N, returnArcAggFun f u.1 x) =
      ∑ j : Fin arcs.length,
        if x = arcs[j.1].2.1 then (f (fwdArcIdx N arcs s t K j)).toNat else 0 := by
  unfold returnArcAggFun
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt : arcs[j.1].1 < N := (harcs arcs[j.1] (List.getElem_mem j.2)).left
  rw [Finset.sum_eq_single ⟨arcs[j.1].1, hj_lt⟩]
  · by_cases hx : x = arcs[j.1].2.1
    · simp only [hx, and_self, ↓reduceIte]
    · have hx' : arcs[j.1].2.1 ≠ x := Ne.symm hx
      simp only [hx, hx', and_false, ↓reduceIte]
  · intro u _ hne
    have hne' : arcs[j.1].1 ≠ u.1 := fun h => hne (Fin.ext h.symm)
    simp only [hne', false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Distributing multiplication over the incidence indicator `(1_{x=a} - 1_{x=b}) * r`. -/
theorem b_mul_eq_ite_sub (a b x : ℕ) (r : ℝ) :
    ((if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0)) * r =
      (if x = a then r else 0) - (if x = b then r else 0) := by
  rw [sub_mul]
  congr 1 <;> (split_ifs <;> ring)

private theorem returnArc_routes_eq_agg {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ)))
    (x : Fin N) :
    ((∑ w : Fin N, returnArcAggFun f x.1 w.1 : ℕ) : ℝ) -
        ((∑ u : Fin N, returnArcAggFun f u.1 x.1 : ℕ) : ℝ) +
        (arc t s K (-1)).b x.1 * (f (returnArcIdx N arcs s t K) : ℝ) = 0 := by
  have hroute := hf.left x
  rw [returnArcInstance_d, Int.cast_zero, sum_fin_returnArc] at hroute
  have hret : (returnArcInstance N arcs s t K).edge (returnArcIdx N arcs s t K) =
      arc t s K (-1) := returnArcInstance_edge_ret N arcs s t K
  rw [hret] at hroute
  have hfwd : (∑ j : Fin arcs.length,
        ((returnArcInstance N arcs s t K).edge (fwdArcIdx N arcs s t K j)).b x.1 *
          (f (fwdArcIdx N arcs s t K j) : ℝ)) =
      ((∑ w : Fin N, returnArcAggFun f x.1 w.1 : ℕ) : ℝ) -
        ((∑ u : Fin N, returnArcAggFun f u.1 x.1 : ℕ) : ℝ) := by
    rw [sum_aggFun_out_eq harcs f x.1, sum_aggFun_in_eq harcs f x.1,
      Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnn : 0 ≤ f (fwdArcIdx N arcs s t K j) :=
      (returnArcInstance_flow_bounds hf).fwd_nonneg j
    have htoNat : ((f (fwdArcIdx N arcs s t K j)).toNat : ℝ) =
        (f (fwdArcIdx N arcs s t K j) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [fwdArcIdx, returnArcInstance_edge_fwd]
    dsimp only [Edge.b, arc]
    rw [b_mul_eq_ite_sub, Nat.cast_ite, Nat.cast_ite, Nat.cast_zero]
    simp only [fwdArcIdx] at htoNat
    rw [htoNat]
  linarith

/-- Aggregate an integral feasible flow of `returnArcInstance` into a `MaxFlow.network` flow on
`matrixOfArcs N arcs`. -/
def returnArcAggFlow {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ))) :
    (network (matrixOfArcs N arcs) sF tF).Flow where
  toFun u w := returnArcAggFun f u.1 w.1
  le_cap u w := by
    have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
    exact returnArcAggFun_le_cap hf (Nat.lt_of_lt_of_eq u.2 hlen) (Nat.lt_of_lt_of_eq w.2 hlen)
  conserve x hxs hxt := by
    have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
    have hxs' : x.1 ≠ s := fun h => hxs (Fin.ext (h.trans hs.symm))
    have hxt' : x.1 ≠ t := fun h => hxt (Fin.ext (h.trans ht.symm))
    have hreq := returnArc_routes_eq_agg harcs hf ⟨x.1, Nat.lt_of_lt_of_eq x.2 hlen⟩
    have hb0 : (arc t s K (-1)).b x.1 = 0 := by
      simp only [Edge.b, arc, hxt', hxs', ↓reduceIte, sub_self]
    rw [hb0, zero_mul, add_zero] at hreq
    have hout_eq : (∑ w : Fin (matrixOfArcs N arcs).length, returnArcAggFun f x.1 w.1) =
        ∑ w : Fin N, returnArcAggFun f x.1 w.1 :=
      Fin.sum_congr' (fun i => returnArcAggFun f x.1 i) hlen
    have hin_eq : (∑ u : Fin (matrixOfArcs N arcs).length, returnArcAggFun f u.1 x.1) =
        ∑ u : Fin N, returnArcAggFun f u.1 x.1 :=
      Fin.sum_congr' (fun i => returnArcAggFun f i x.1) hlen
    rw [hout_eq, hin_eq]
    have hnat : ((∑ w : Fin N, returnArcAggFun f x.1 w.1 : ℕ) : ℝ) =
        ((∑ u : Fin N, returnArcAggFun f u.1 x.1 : ℕ) : ℝ) := by linarith
    exact (Nat.cast_inj.mp hnat).symm

/-- The value of `returnArcAggFlow` on an arc `(u, w)` is `returnArcAggFun f u.1 w.1`. -/
theorem returnArcAggFlow_apply {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ)))
    (u w : Fin (matrixOfArcs N arcs).length) :
    returnArcAggFlow harcs hs ht hf u w = returnArcAggFun f u.1 w.1 := by
  rfl

/-- The value of the aggregated flow equals the flow on the return arc. -/
theorem returnArcAggFlow_value {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hst : s ≠ t)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ))) :
    (returnArcAggFlow harcs hs ht hf).value = f (returnArcIdx N arcs s t K) := by
  have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
  have hreq := returnArc_routes_eq_agg harcs hf ⟨s, hs ▸ Nat.lt_of_lt_of_eq sF.2 hlen⟩
  have hbs : (arc t s K (-1)).b s = -1 := by
    simp only [Edge.b, arc, hst, ↓reduceIte, zero_sub]
  rw [hbs] at hreq
  have hout_eq : (∑ w : Fin (matrixOfArcs N arcs).length, returnArcAggFun f s w.1) =
      ∑ w : Fin N, returnArcAggFun f s w.1 :=
    Fin.sum_congr' (fun i => returnArcAggFun f s i) hlen
  have hin_eq : (∑ u : Fin (matrixOfArcs N arcs).length, returnArcAggFun f u.1 s) =
      ∑ u : Fin N, returnArcAggFun f u.1 s :=
    Fin.sum_congr' (fun i => returnArcAggFun f i s) hlen
  have hval_def : (returnArcAggFlow harcs hs ht hf).value =
      ((∑ w : Fin N, returnArcAggFun f s w.1 : ℕ) : ℤ) -
        ((∑ u : Fin N, returnArcAggFun f u.1 s : ℕ) : ℤ) := by
    unfold Network.Flow.value Network.Flow.netOut
    dsimp only [network, returnArcAggFlow]
    rw [hs, ← Nat.cast_sum, ← Nat.cast_sum, hout_eq, hin_eq]
  have hreal : ((returnArcAggFlow harcs hs ht hf).value : ℝ) =
      (f (returnArcIdx N arcs s t K) : ℝ) := by
    rw [hval_def]
    dsimp only at hreq
    push_cast at hreq ⊢
    linarith
  exact Int.cast_injective hreal

/-- The cost of any flow `f` in `returnArcInstance` is minus the flow on the return arc. -/
theorem returnArcInstance_cost (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) (s t K : ℕ)
    (f : Fin (returnArcInstance N arcs s t K).m → ℝ) :
    (returnArcInstance N arcs s t K).cost f = -f (returnArcIdx N arcs s t K) := by
  unfold MinCostFlow.Instance.cost
  rw [sum_fin_returnArc]
  have hfwd : (∑ j : Fin arcs.length,
      (((returnArcInstance N arcs s t K).edge (fwdArcIdx N arcs s t K j)).cost : ℝ) *
        f (fwdArcIdx N arcs s t K j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [fwdArcIdx, returnArcInstance_edge_fwd]
    simp only [arc, Int.cast_zero, zero_mul]
  rw [hfwd, zero_add, returnArcIdx, returnArcInstance_edge_ret]
  simp only [arc, Int.cast_neg, Int.cast_one, neg_mul, one_mul]

/-- Proportional lift of any `MaxFlow.network` flow `g` to a real-valued flow on
`returnArcInstance`: splits `g u w` across parallel forward arcs `(u, w)` proportionally to their
capacities and sends `g.value` on the return arc. -/
private noncomputable def liftFlowToReturnArc {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    {sF tF : Fin (matrixOfArcs N arcs).length}
    (g : (network (matrixOfArcs N arcs) sF tF).Flow) :
    Fin (returnArcInstance N arcs s t K).m → ℝ := fun j =>
  if hj : j.1 < arcs.length then
    let a := arcs[j.1]
    let C := entry (matrixOfArcs N arcs) a.1 a.2.1
    if hC : C = 0 then 0
    else if hu : a.1 < (matrixOfArcs N arcs).length then
      if hw : a.2.1 < (matrixOfArcs N arcs).length then
        (g ⟨a.1, hu⟩ ⟨a.2.1, hw⟩ : ℝ) * (a.2.2 : ℝ) / (C : ℝ)
      else 0
    else 0
  else (g.value : ℝ)

private theorem liftFlow_sum_pair {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    {sF tF : Fin (matrixOfArcs N arcs).length}
    (g : (network (matrixOfArcs N arcs) sF tF).Flow)
    (u w : Fin (matrixOfArcs N arcs).length) :
    (∑ j : Fin arcs.length,
      if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then
        liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)
      else 0) = (g u w : ℝ) := by
  have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
  let C := entry (matrixOfArcs N arcs) u.1 w.1
  by_cases hC : C = 0
  · have hg0 : g u w = 0 := by
      have hle := g.le_cap u w
      dsimp only [network] at hle
      exact Nat.eq_zero_of_le_zero (hC ▸ hle)
    rw [hg0, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      unfold liftFlowToReturnArc
      simp only [fwdArcIdx, j.2, ↓reduceDIte, h1, h2, hC, C]
    · rfl
  · have hCpos : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC
    have hsum_cap : (∑ j : Fin arcs.length,
        if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then (arcs[j.1].2.2 : ℝ) else 0) = (C : ℝ) := by
      have hmat : C = (arcs.map fun a => if a.1 = u.1 ∧ a.2.1 = w.1 then a.2.2 else 0).sum :=
        entry_matrixOfArcs arcs (Nat.lt_of_lt_of_eq u.2 hlen) (Nat.lt_of_lt_of_eq w.2 hlen)
      rw [hmat, sum_map_eq_sum_fin, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp only [Nat.cast_zero]
    have hterm : ∀ j : Fin arcs.length,
        (if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then
          liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)
        else 0) =
        ((g u w : ℝ) / (C : ℝ)) *
          (if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then (arcs[j.1].2.2 : ℝ) else 0) := by
      intro j
      by_cases h : arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1
      · obtain ⟨h1, h2⟩ := h
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩]
        unfold liftFlowToReturnArc
        simp only [fwdArcIdx, j.2, ↓reduceDIte, h1, h2, hC, u.2, w.2, C]
        have hu_eq : (⟨u.1, u.2⟩ : Fin (matrixOfArcs N arcs).length) = u := Fin.eta u u.2
        have hw_eq : (⟨w.1, w.2⟩ : Fin (matrixOfArcs N arcs).length) = w := Fin.eta w w.2
        rw [hu_eq, hw_eq]
        ring
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, hsum_cap]
    exact div_mul_cancel₀ (g u w : ℝ) hCpos

/-- Total outgoing lifted flow from `x` equals the sum over forward arcs with tail `x`. -/
private theorem liftFlow_fwd_out {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length}
    (g : (network (matrixOfArcs N arcs) sF tF).Flow)
    (x : Fin (matrixOfArcs N arcs).length) :
    (∑ w : Fin (matrixOfArcs N arcs).length, (g x w : ℝ)) =
      ∑ j : Fin arcs.length,
        if x.1 = arcs[j.1].1 then
          liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)
        else 0 := by
  have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
  have hrewrite : (∑ w : Fin (matrixOfArcs N arcs).length, (g x w : ℝ)) =
      ∑ w : Fin (matrixOfArcs N arcs).length, ∑ j : Fin arcs.length,
        if arcs[j.1].1 = x.1 ∧ arcs[j.1].2.1 = w.1 then
          liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)
        else 0 :=
    Finset.sum_congr rfl fun w _ => (liftFlow_sum_pair g x w).symm
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt : arcs[j.1].2.1 < (matrixOfArcs N arcs).length :=
    hlen.symm ▸ (harcs arcs[j.1] (List.getElem_mem j.2)).right
  rw [Finset.sum_eq_single ⟨arcs[j.1].2.1, hj_lt⟩]
  · by_cases hx : x.1 = arcs[j.1].1
    · simp only [hx, and_self, ↓reduceIte]
    · have hx' : arcs[j.1].1 ≠ x.1 := Ne.symm hx
      simp only [hx, hx', false_and, ↓reduceIte]
  · intro w _ hne
    have hne' : arcs[j.1].2.1 ≠ w.1 := fun h => hne (Fin.ext h.symm)
    simp only [hne', and_false, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Total incoming lifted flow to `x` equals the sum over forward arcs with head `x`. -/
private theorem liftFlow_fwd_in {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length}
    (g : (network (matrixOfArcs N arcs) sF tF).Flow)
    (x : Fin (matrixOfArcs N arcs).length) :
    (∑ u : Fin (matrixOfArcs N arcs).length, (g u x : ℝ)) =
      ∑ j : Fin arcs.length,
        if x.1 = arcs[j.1].2.1 then
          liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)
        else 0 := by
  have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
  have hrewrite : (∑ u : Fin (matrixOfArcs N arcs).length, (g u x : ℝ)) =
      ∑ u : Fin (matrixOfArcs N arcs).length, ∑ j : Fin arcs.length,
        if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = x.1 then
          liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)
        else 0 :=
    Finset.sum_congr rfl fun u _ => (liftFlow_sum_pair g u x).symm
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt : arcs[j.1].1 < (matrixOfArcs N arcs).length :=
    hlen.symm ▸ (harcs arcs[j.1] (List.getElem_mem j.2)).left
  rw [Finset.sum_eq_single ⟨arcs[j.1].1, hj_lt⟩]
  · by_cases hx : x.1 = arcs[j.1].2.1
    · simp only [hx, and_self, ↓reduceIte]
    · have hx' : arcs[j.1].2.1 ≠ x.1 := Ne.symm hx
      simp only [hx, hx', and_false, ↓reduceIte]
  · intro u _ hne
    have hne' : arcs[j.1].1 ≠ u.1 := fun h => hne (Fin.ext h.symm)
    simp only [hne', false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem liftFlow_fwd_netOut {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length}
    (g : (network (matrixOfArcs N arcs) sF tF).Flow)
    (x : Fin (matrixOfArcs N arcs).length) :
    (∑ j : Fin arcs.length,
      ((returnArcInstance N arcs s t K).edge (fwdArcIdx N arcs s t K j)).b x.1 *
        liftFlowToReturnArc (K := K) (s := s) (t := t) g (fwdArcIdx N arcs s t K j)) =
    (∑ w : Fin (matrixOfArcs N arcs).length, (g x w : ℝ)) -
      (∑ u : Fin (matrixOfArcs N arcs).length, (g u x : ℝ)) := by
  rw [liftFlow_fwd_out (K := K) (s := s) (t := t) harcs g x,
    liftFlow_fwd_in (K := K) (s := s) (t := t) harcs g x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fwdArcIdx, returnArcInstance_edge_fwd]
  dsimp only [Edge.b, arc]
  exact b_mul_eq_ite_sub _ _ _ _

private theorem flow_netOut_sink_eq_neg_value {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)}
    {sF tF : Fin (matrixOfArcs N arcs).length} (hst : sF ≠ tF)
    (g : (network (matrixOfArcs N arcs) sF tF).Flow) :
    (∑ w : Fin (matrixOfArcs N arcs).length, (g tF w : ℝ)) -
      (∑ u : Fin (matrixOfArcs N arcs).length, (g u tF : ℝ)) = -(g.value : ℝ) := by
  have hzero : (∑ y : Fin (matrixOfArcs N arcs).length,
      ((∑ w, (g y w : ℝ)) - (∑ u, (g u y : ℝ)))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), sub_self]
  have hcons : ∀ y : Fin (matrixOfArcs N arcs).length, y ≠ sF → y ≠ tF →
      (∑ w, (g y w : ℝ)) - (∑ u, (g u y : ℝ)) = 0 := fun y hys hyt => by
    have hc := g.conserve y hys hyt
    have : (∑ u, (g u y : ℝ)) = (∑ w, (g y w : ℝ)) := by exact_mod_cast hc
    linarith
  have hpair : (∑ y : Fin (matrixOfArcs N arcs).length,
      ((∑ w, (g y w : ℝ)) - (∑ u, (g u y : ℝ)))) =
      ((∑ w, (g sF w : ℝ)) - (∑ u, (g u sF : ℝ))) +
      ((∑ w, (g tF w : ℝ)) - (∑ u, (g u tF : ℝ))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sF)]
    have ht_mem : tF ∈ Finset.univ.erase sF := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ tF⟩
    rw [← Finset.add_sum_erase _ _ ht_mem]
    have hrest : (∑ y ∈ (Finset.univ.erase sF).erase tF,
        ((∑ w, (g y w : ℝ)) - (∑ u, (g u y : ℝ)))) = 0 :=
      Finset.sum_eq_zero fun y hy => hcons y
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
    rw [hrest, add_zero]
  have hval : (g.value : ℝ) = (∑ w, (g sF w : ℝ)) - (∑ u, (g u sF : ℝ)) := by
    unfold Network.Flow.value Network.Flow.netOut
    dsimp only [network]
    push_cast
    rfl
  linarith

private theorem liftFlow_routes {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hst : s ≠ t)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    (g : (network (matrixOfArcs N arcs) sF tF).Flow) :
    (returnArcInstance N arcs s t K).Routes
      (liftFlowToReturnArc (K := K) (s := s) (t := t) g) := by
  have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
  have hstF : sF ≠ tF := fun h => hst (hs.symm.trans ((congrArg Fin.val h).trans ht))
  intro x
  rw [returnArcInstance_d, Int.cast_zero, sum_fin_returnArc]
  let xF : Fin (matrixOfArcs N arcs).length := ⟨x.1, hlen.symm ▸ x.2⟩
  rw [liftFlow_fwd_netOut harcs g xF, returnArcIdx, returnArcInstance_edge_ret]
  have hret_val : liftFlowToReturnArc (K := K) (s := s) (t := t) g
      ⟨arcs.length, by rw [returnArcInstance_m]; omega⟩ = (g.value : ℝ) := by
    unfold liftFlowToReturnArc
    simp only [lt_irrefl, ↓reduceDIte]
  rw [hret_val]
  by_cases hxs : xF = sF
  · subst hxs
    have hval : (g.value : ℝ) = (∑ w, (g xF w : ℝ)) - (∑ u, (g u xF : ℝ)) := by
      unfold Network.Flow.value Network.Flow.netOut; dsimp only [network]; push_cast; rfl
    have hb : (arc t s K (-1)).b xF.1 = -1 := by
      simp only [Edge.b, arc, hs, hst, ↓reduceIte, zero_sub]
    rw [hb]
    linarith
  · by_cases hxt : xF = tF
    · subst hxt
      have hsink := flow_netOut_sink_eq_neg_value hstF g
      have hts : t ≠ s := hst.symm
      have hb : (arc t s K (-1)).b xF.1 = 1 := by
        simp only [Edge.b, arc, ht, hts, ↓reduceIte, sub_zero]
      rw [hb]
      linarith
    · have hxs' : xF.1 ≠ s := fun h => hxs (Fin.ext (h.trans hs.symm))
      have hxt' : xF.1 ≠ t := fun h => hxt (Fin.ext (h.trans ht.symm))
      have hb : (arc t s K (-1)).b xF.1 = 0 := by
        simp only [Edge.b, arc, hxt', hxs', ↓reduceIte, sub_self]
      have hc : (∑ u, (g u xF : ℝ)) = (∑ w, (g xF w : ℝ)) := by
        exact_mod_cast g.conserve xF hxs hxt
      rw [hb]
      linarith

private theorem liftFlow_isFeasible {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hst : s ≠ t)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    (g : (network (matrixOfArcs N arcs) sF tF).Flow)
    (hg_nonneg : 0 ≤ g.value) (hg_le : g.value ≤ K) :
    (returnArcInstance N arcs s t K).IsFeasible
      (liftFlowToReturnArc (K := K) (s := s) (t := t) g) := by
  refine ⟨liftFlow_routes harcs hst hs ht g, fun j => ?_⟩
  have hm := returnArcInstance_m N arcs s t K
  by_cases hj : j.1 < arcs.length
  · have hj_eq : j = fwdArcIdx N arcs s t K ⟨j.1, hj⟩ := Fin.ext rfl
    rw [hj_eq, fwdArcIdx, returnArcInstance_edge_fwd]
    unfold liftFlowToReturnArc
    simp only [hj, ↓reduceDIte, arc, Int.cast_zero, Int.cast_natCast]
    split_ifs with hC hu hw
    · exact ⟨le_refl 0, Nat.cast_nonneg _⟩
    · have hCpos : (0 : ℝ) < (entry (matrixOfArcs N arcs) arcs[j.1].1 arcs[j.1].2.1 : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
      have hcap : (g ⟨arcs[j.1].1, hu⟩ ⟨arcs[j.1].2.1, hw⟩ : ℝ) ≤
          (entry (matrixOfArcs N arcs) arcs[j.1].1 arcs[j.1].2.1 : ℝ) := by
        exact_mod_cast g.le_cap ⟨arcs[j.1].1, hu⟩ ⟨arcs[j.1].2.1, hw⟩
      refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCpos.le, ?_⟩
      rw [div_le_iff₀ hCpos, mul_comm (arcs[j.1].2.2 : ℝ)]
      exact mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _)
    · exact ⟨le_refl 0, Nat.cast_nonneg _⟩
    · exact ⟨le_refl 0, Nat.cast_nonneg _⟩
  · have hj_eq : j = returnArcIdx N arcs s t K :=
      Fin.ext (by dsimp only [returnArcIdx]; omega)
    rw [hj_eq, returnArcIdx, returnArcInstance_edge_ret]
    unfold liftFlowToReturnArc
    simp only [lt_irrefl, ↓reduceDIte, arc, Int.cast_zero, Int.cast_natCast]
    exact ⟨by exact_mod_cast hg_nonneg, by exact_mod_cast hg_le⟩

/-- If every `s`–`t` flow on `matrixOfArcs N arcs` has value in `[0, K]`, then any integral
minimum-cost flow of `returnArcInstance N arcs s t K` aggregates to a maximum `s`–`t` flow. -/
theorem returnArcAggFlow_isMaxFlow {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hst : s ≠ t)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    (hbound : ∀ g : (network (matrixOfArcs N arcs) sF tF).Flow, 0 ≤ g.value ∧ g.value ≤ K)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsMinCostFlow (fun j => (f j : ℝ))) :
    (returnArcAggFlow harcs hs ht hf.left).IsMaxFlow := by
  intro g
  obtain ⟨hg_nn, hg_le⟩ := hbound g
  have hfeas := liftFlow_isFeasible harcs hst hs ht g hg_nn hg_le
  have hcost := hf.right _ hfeas
  rw [returnArcInstance_cost, returnArcInstance_cost] at hcost
  have hret_g : liftFlowToReturnArc (K := K) (s := s) (t := t) g (returnArcIdx N arcs s t K) =
      (g.value : ℝ) := by
    unfold liftFlowToReturnArc returnArcIdx
    simp only [lt_irrefl, ↓reduceDIte]
  rw [hret_g] at hcost
  rw [returnArcAggFlow_value harcs hst hs ht hf.left]
  have hle : (g.value : ℝ) ≤ (f (returnArcIdx N arcs s t K) : ℝ) := by linarith
  exact_mod_cast hle

private theorem returnArc_zip_mem {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (f : Fin (returnArcInstance N arcs s t K).m → ℤ) (ef : Edge × ℤ) :
    ef ∈ (returnArcInstance N arcs s t K).edges.dropLast.zip
        ((List.finRange (returnArcInstance N arcs s t K).m).map f) ↔
      ∃ j : Fin arcs.length,
        ef = (arc arcs[j.1].1 arcs[j.1].2.1 arcs[j.1].2.2 0, f (fwdArcIdx N arcs s t K j)) := by
  have hdrop : (returnArcInstance N arcs s t K).edges.dropLast =
      arcs.map (fun a => arc a.1 a.2.1 a.2.2 0) := by
    simp only [returnArcInstance, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
  rw [hdrop, List.mem_iff_getElem]
  have hziplen : ((arcs.map fun a => arc a.1 a.2.1 a.2.2 0).zip
      ((List.finRange (returnArcInstance N arcs s t K).m).map f)).length = arcs.length := by
    rw [List.length_zip, List.length_map, List.length_map, List.length_finRange,
      returnArcInstance_m]
    omega
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < arcs.length := Nat.lt_of_lt_of_eq hi hziplen
    refine ⟨⟨i, hi'⟩, ?_⟩
    simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, fwdArcIdx, Fin.cast_mk]
  · rintro ⟨j, rfl⟩
    refine ⟨j.1, hziplen.symm ▸ j.2, ?_⟩
    simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, fwdArcIdx, Fin.cast_mk]

private theorem returnArcAggFlow_resCap_eq {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ)))
    (u w : Fin (matrixOfArcs N arcs).length) :
    (returnArcAggFlow harcs hs ht hf).resCap u w =
      (∑ j : Fin arcs.length,
        if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then
          arcs[j.1].2.2 - (f (fwdArcIdx N arcs s t K j)).toNat
        else 0) +
      (∑ j : Fin arcs.length,
        if arcs[j.1].1 = w.1 ∧ arcs[j.1].2.1 = u.1 then
          (f (fwdArcIdx N arcs s t K j)).toNat
        else 0) := by
  have hlen : (matrixOfArcs N arcs).length = N := length_matrixOfArcs N arcs
  have hbounds := returnArcInstance_flow_bounds hf
  unfold Network.Flow.resCap
  dsimp only [network, returnArcAggFlow, returnArcAggFun]
  rw [entry_matrixOfArcs arcs (Nat.lt_of_lt_of_eq u.2 hlen) (Nat.lt_of_lt_of_eq w.2 hlen),
    sum_map_eq_sum_fin]
  congr 1
  have hadd : (∑ j : Fin arcs.length,
        if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then
          arcs[j.1].2.2 - (f (fwdArcIdx N arcs s t K j)).toNat else 0) +
      (∑ j : Fin arcs.length,
        if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then
          (f (fwdArcIdx N arcs s t K j)).toNat else 0) =
      ∑ j : Fin arcs.length,
        if arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 then arcs[j.1].2.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have := hbounds.fwd_nonneg j; have := hbounds.fwd_le_cap j; omega
    · rfl
  omega

/-- Single-step residual reachability on the non-return arcs of `returnArcInstance` coincides with
positive residual capacity of the aggregated flow. -/
theorem hasResidualArc_iff_resCap_pos {N : ℕ} {arcs : List (ℕ × ℕ × ℕ)} {s t K : ℕ}
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N)
    {sF tF : Fin (matrixOfArcs N arcs).length} (hs : sF.1 = s) (ht : tF.1 = t)
    {f : Fin (returnArcInstance N arcs s t K).m → ℤ}
    (hf : (returnArcInstance N arcs s t K).IsFeasible (fun j => (f j : ℝ)))
    (u w : Fin (matrixOfArcs N arcs).length) :
    HasResidualArc (returnArcInstance N arcs s t K).edges.dropLast
      ((List.finRange (returnArcInstance N arcs s t K).m).map f) u.1 w.1 ↔
      0 < (returnArcAggFlow harcs hs ht hf).resCap u w := by
  have hbounds := returnArcInstance_flow_bounds hf
  rw [returnArcAggFlow_resCap_eq harcs hs ht hf u w, Nat.add_pos_iff_pos_or_pos,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  unfold HasResidualArc
  constructor
  · rintro ⟨ef, hef, hst⟩
    obtain ⟨j, rfl⟩ := (returnArc_zip_mem f ef).mp hef
    have hb1 := hbounds.fwd_nonneg j
    have hb2 := hbounds.fwd_le_cap j
    rcases hst with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hpos⟩
    · simp only [arc] at h1 h2 hlt
      exact Or.inl ⟨j, Finset.mem_univ j, by rw [ite_eq_left ⟨h1, h2⟩]; omega⟩
    · simp only [arc] at h1 h2 hpos
      exact Or.inr ⟨j, Finset.mem_univ j, by rw [ite_eq_left ⟨h2, h1⟩]; omega⟩
  · rintro (⟨j, _, hpos⟩ | ⟨j, _, hpos⟩)
    · have hpair : arcs[j.1].1 = u.1 ∧ arcs[j.1].2.1 = w.1 := by
        by_contra h; rw [ite_eq_right h] at hpos; exact Nat.lt_irrefl 0 hpos
      rw [ite_eq_left hpair] at hpos
      have hb1 := hbounds.fwd_nonneg j
      have hb2 := hbounds.fwd_le_cap j
      refine ⟨_, (returnArc_zip_mem f _).mpr ⟨j, rfl⟩, Or.inl ⟨hpair.left, hpair.right, ?_⟩⟩
      simp only [arc]; omega
    · have hpair : arcs[j.1].1 = w.1 ∧ arcs[j.1].2.1 = u.1 := by
        by_contra h; rw [ite_eq_right h] at hpos; exact Nat.lt_irrefl 0 hpos
      rw [ite_eq_left hpair] at hpos
      have hb1 := hbounds.fwd_nonneg j
      have hb2 := hbounds.fwd_le_cap j
      refine ⟨_, (returnArc_zip_mem f _).mpr ⟨j, rfl⟩, Or.inr ⟨hpair.right, hpair.left, ?_⟩⟩
      omega

end ReturnArcBridge

section AnswerDecoding

/-- Decode `count` integers encoded by `MinCostFlow.encodeInt k` from a word list `ws`. -/
@[expose] def decodeInts (k : ℕ) : ℕ → List ℕ → Option (List ℤ)
  | 0, [] => some []
  | 0, _ :: _ => none
  | count + 1, sign :: len :: rest =>
    if len ≤ rest.length then
      let mag : ℕ := Nat.ofDigits (2 ^ k) (rest.take len)
      let z : ℤ := if sign = 0 then (mag : ℤ) else -(mag : ℤ)
      (decodeInts k count (rest.drop len)).map (z :: ·)
    else none
  | _ + 1, _ => none

/-- Decode a flow-program answer `out` for instance `I`: returns `none` when `out = [0]` (or is
malformed) and `some vals` of length `I.m` when `out` encodes an integral flow in base
`2 ^ I.limbWidth`. -/
@[expose] def decodeFlowAnswer (I : MinCostFlow.Instance) (out : List ℕ) : Option (List ℤ) :=
  match out with
  | 1 :: rest => decodeInts I.limbWidth I.m rest
  | _ => none

private theorem decodeInts_flatMap (k : ℕ) (zs : List ℤ) :
    decodeInts k zs.length (zs.flatMap (encodeInt k)) = some zs := by
  induction zs with
  | nil => rfl
  | cons z rest ih =>
    simp only [List.length_cons, List.flatMap_cons, encodeInt, List.cons_append]
    unfold decodeInts
    have hle : (Nat.digits (2 ^ k) z.natAbs).length ≤
        (Nat.digits (2 ^ k) z.natAbs ++ rest.flatMap (encodeInt k)).length := by
      rw [List.length_append]; omega
    rw [ite_eq_left hle, List.take_left, List.drop_left]
    dsimp only
    rw [ih, Option.map_some, Nat.ofDigits_digits (2 ^ k) z.natAbs]
    congr 1
    have hz : (if (if z < 0 then 1 else 0) = 0 then (z.natAbs : ℤ) else -(z.natAbs : ℤ)) = z := by
      by_cases hneg : z < 0
      · simp only [hneg, ↓reduceIte, one_ne_zero]
        omega
      · simp only [hneg, ↓reduceIte]
        omega
    rw [hz]

/-- Decoding a feasible-flow answer recovers the encoded flow list `((List.finRange I.m).map f)`. -/
theorem decodeFlowAnswer_encoded (I : MinCostFlow.Instance) (f : Fin I.m → ℤ) :
    decodeFlowAnswer I
        (1 :: (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (f j)) =
      some ((List.finRange I.m).map f) := by
  unfold decodeFlowAnswer
  have hlen : ((List.finRange I.m).map f).length = I.m := by
    rw [List.length_map, List.length_finRange]
  have hflat : ((List.finRange I.m).map f).flatMap (encodeInt I.limbWidth) =
      (List.finRange I.m).flatMap fun j => encodeInt I.limbWidth (f j) := by
    rw [List.flatMap_map]
  rw [← hflat]
  simpa only [hlen] using decodeInts_flatMap I.limbWidth ((List.finRange I.m).map f)

/-- Decoding `[0]` returns `none`. -/
theorem decodeFlowAnswer_zero (I : MinCostFlow.Instance) : decodeFlowAnswer I [0] = none := rfl

/-- Infeasible-answer outcome of decoding a correct flow answer `out` for instance `I`. -/
structure DecodedInfeasible (I : MinCostFlow.Instance) (out : List ℕ) : Prop where
  /-- Decoding the answer returns `none`. -/
  decoded_eq_none : decodeFlowAnswer I out = none
  /-- The encoded output is the infeasibility marker `[0]`. -/
  out_eq_zero : out = [0]
  /-- No feasible real flow exists for `I`. -/
  infeasible : ∀ f, ¬ I.IsFeasible f

/-- Optimal-flow outcome of decoding a correct flow answer `out` for instance `I` with integral
witness `f`. -/
structure DecodedOptimal (I : MinCostFlow.Instance) (out : List ℕ) (f : Fin I.m → ℤ) : Prop where
  /-- `f` is a minimum-cost flow of `I`. -/
  isMinCost : I.IsMinCostFlow (fun j => (f j : ℝ))
  /-- Decoding `out` recovers the list of values of `f`. -/
  decoded_eq_some : decodeFlowAnswer I out = some ((List.finRange I.m).map f)

/-- Characterization of `decodeFlowAnswer I out` whenever `I.IsCorrectAnswer out`. -/
theorem decodeFlowAnswer_of_isCorrectAnswer {I : MinCostFlow.Instance} {out : List ℕ}
    (hout : I.IsCorrectAnswer out) :
    DecodedInfeasible I out ∨ ∃ f : Fin I.m → ℤ, DecodedOptimal I out f := by
  rcases hout with ⟨rfl, hno⟩ | ⟨f, hmin, rfl⟩
  · exact Or.inl ⟨rfl, rfl, hno⟩
  · exact Or.inr ⟨f, ⟨hmin, decodeFlowAnswer_encoded I f⟩⟩

end AnswerDecoding

end Papers.arxiv_2608_30945.RAM

end
