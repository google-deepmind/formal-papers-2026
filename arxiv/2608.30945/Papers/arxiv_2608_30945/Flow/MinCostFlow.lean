/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Flow.MinCostPhase
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Int
import Papers.arxiv_2608_30945.Flow.Augment
import Papers.arxiv_2608_30945.Flow.EdmondsKarp

/-!
# Correctness of the primal-dual minimum-cost flow algorithm

This file proves the correctness of `MaxFlow.minCostFlowResidual` from
`Papers.arxiv_2608_30945.Algorithm.MinCostFlow`, completing the primal-dual analysis
([AhujaMagnantiOrlin1993], Section 9.8).

Instantiating `MaxFlow.phase_correct` with `exists_isMaxFlow_maxFlowResidual`,
each call to `costPhase` preserves the minimum-cost residual invariant and either disconnects `t`
from `s` or raises the shortest `s`–`t` residual path cost by at least `1`. Starting from the zero
flow (where all residual arcs have nonnegative cost), after `k` phases any remaining `s`–`t`
residual path has cost at least `k`. Since every simple residual path has at most `N - 1` arcs of
cost at most `C`, after `N * (C + 1) + 1` phases no `s`–`t` residual path remains, so the
resulting minimum-cost flow is also a maximum flow.

## Main definitions

* `MaxFlow.IsMinCostMaxFlowRes`: bundled certificate that `res` is the residual matrix of a
  minimum-cost flow `f` whose underlying `s`–`t` flow is a maximum flow.

## Main results

* `MaxFlow.costPhase_correct`: `costPhase` satisfies `PhaseResult`.
* `MaxFlow.length_minCostFlowResidual`, `MaxFlow.isSquare_minCostFlowResidual`: shape preservation.
* `MaxFlow.exists_isMinCost_minCostFlowResidual`: `minCostFlowResidual cap cost s t C` is the
  residual matrix of a minimum-cost maximum flow.

## References

* [AhujaMagnantiOrlin1993] R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory,
  Algorithms, and Applications*, Prentice Hall, 1993.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

/-- Bundled optimality and residual-matrix certificate for a minimum-cost maximum flow `f` of
value `val`. -/
structure IsMinCostMaxFlowRes (cap cost res : List (List ℕ)) (s t : Fin cap.length)
    (val : ℤ) (f : (costNetwork cap cost s t val).Flow) : Prop where
  /-- `f` minimizes total cost among all flows of value `val`. -/
  isMinCost : f.IsMinCost
  /-- Viewing `f` as an `s`–`t` flow on `network cap s t`, it is a maximum flow. -/
  isMaxFlow : f.toNetworkFlow.IsMaxFlow
  /-- `res` is the residual capacity matrix of `f`. -/
  residual_eq : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u

/-- When `s ≠ t`, the underlying `s`–`t` flow has value `val`. -/
theorem IsMinCostMaxFlowRes.value_eq {cap cost res : List (List ℕ)} {s t : Fin cap.length}
    {val : ℤ} {f : (costNetwork cap cost s t val).Flow}
    (_ : IsMinCostMaxFlowRes cap cost res s t val f) (hst : s ≠ t) :
    f.toNetworkFlow.value = val := by
  have h := CostNetwork.Flow.value_toNetworkFlow (N := network cap s t)
    (cost := fun u w => (entry cost u w : ℤ)) f
  simp only [network, hst, ↓reduceIte] at h
  exact h

/-- When `s ≠ t`, `val` equals the value of every maximum flow on `network cap s t`. -/
theorem IsMinCostMaxFlowRes.eq_maxFlow_value {cap cost res : List (List ℕ)} {s t : Fin cap.length}
    {val : ℤ} {f : (costNetwork cap cost s t val).Flow}
    (hf : IsMinCostMaxFlowRes cap cost res s t val f) (hst : s ≠ t)
    (g : (network cap s t).Flow) (hg : g.IsMaxFlow) : val = g.value := by
  have h1 : f.toNetworkFlow.value ≤ g.value := hg f.toNetworkFlow
  have h2 : g.value ≤ f.toNetworkFlow.value := hf.isMaxFlow g
  have hval := hf.value_eq hst
  omega

/-- `costPhase` satisfies the primal-dual phase invariant `PhaseResult`. -/
theorem costPhase_correct {cap cost res : List (List ℕ)} {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hst : s ≠ t)
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow) (hf_min : f.IsMinCost)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u) :
    PhaseResult cap cost res (costPhase cap cost s t res) s t := by
  set A := admissible cap cost res (distances cap cost res s)
  have hA_len : A.length = cap.length := (length_admissible cap cost res _).trans hres_len
  have hA_sq : IsSquare A := isSquare_admissible hres_sq _
  have hst' : s.cast hA_len.symm ≠ t.cast hA_len.symm := fun h =>
    hst (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
  obtain ⟨g, hg_max, hg_res⟩ := exists_isMaxFlow_maxFlowResidual hA_sq hst'
  exact phase_correct hno hst hres_len hres_sq f hf_min hres
    (length_maxFlowResidual A s t) (isSquare_maxFlowResidual hA_sq s t) g hg_max hg_res

/-! ### Bounds on shortest-path distances and loop invariant -/

private theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℤ) (B : ℤ)
    (hB : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ (l.length : ℤ) * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : f a ≤ B := hB a (List.mem_cons_self ..)
    have has := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hmul : ((as.length : ℤ) + 1) * B = (as.length : ℤ) * B + B := by
      rw [add_mul, one_mul]
    omega

private theorem nodup_length_le {N : ℕ} {p : List ℕ}
    (hnd : p.Nodup) (hlt : ∀ x ∈ p, x < N) : p.length ≤ N := by
  have hsub : p.toFinset ⊆ Finset.range N := by
    intro x hx
    rw [Finset.mem_range]
    exact hlt x (List.mem_toFinset.mp hx)
  calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

/-- When arc costs are at most `C`, every shortest residual path has cost at most `(N - 1) * C`. -/
private theorem distances_le_cost_bound {cap cost res : List (List ℕ)} {s t : Fin cap.length}
    {C : ℕ} (hcost : ∀ u w : Fin cap.length, 0 < entry cap u w → entry cost u w ≤ C)
    (hres_len : res.length = cap.length) (hnc : HasNoNegCycle cap cost res)
    {dt : ℤ} (hdt : (distances cap cost res s).getD t none = some dt) :
    dt ≤ ((cap.length - 1 : ℕ) : ℤ) * (C : ℤ) := by
  obtain ⟨p, hp, hpc⟩ := distances_sound cap cost res s t dt hdt
  obtain ⟨p', hp', hnd', hle⟩ := exists_nodup_resWalk_le hnc hp
  have hdt_le : dt ≤ resWalkCost cap cost p' := by
    obtain ⟨d', hd', hle'⟩ := distances_le_resWalkCost hnc hp'
    rw [hdt] at hd'
    cases hd'
    exact hle'
  have hp'_len : p'.length ≤ cap.length :=
    nodup_length_le hnd' (fun x hx => hres_len ▸ hp'.lt_length x hx)
  have harcs_len : (pathArcs p').length ≤ cap.length - 1 := by
    have h := length_pathArcs_add_one hp'.ne_nil
    omega
  have hstep : ∀ e ∈ pathArcs p', resCost cap cost e.1 e.2 ≤ (C : ℤ) := by
    intro e he
    have h1 : e.1 < cap.length := hres_len ▸ hp'.lt_length e.1 (fst_mem_of_mem_pathArcs he)
    have h2 : e.2 < cap.length := hres_len ▸ hp'.lt_length e.2 (snd_mem_of_mem_pathArcs he)
    unfold resCost
    by_cases hcap : 0 < entry cap e.1 e.2
    · simp only [hcap, ↓reduceIte]
      have hleC := hcost ⟨e.1, h1⟩ ⟨e.2, h2⟩ hcap
      exact Int.ofNat_le.mpr hleC
    · simp only [hcap, ↓reduceIte]
      omega
  have hsum := sum_map_le_mul (pathArcs p') (fun e => resCost cap cost e.1 e.2) (C : ℤ) hstep
  have hmul : ((pathArcs p').length : ℤ) * (C : ℤ) ≤ ((cap.length - 1 : ℕ) : ℤ) * (C : ℤ) :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr harcs_len) (Int.natCast_nonneg C)
  unfold resWalkCost at hdt_le
  omega

/-- Loop invariant after `k` primal-dual phases. -/
private structure PhaseInv (cap cost : List (List ℕ)) (s t : Fin cap.length) (k : ℕ)
    (res : List (List ℕ)) : Prop where
  length_eq : res.length = cap.length
  isSquare : IsSquare res
  exists_flow : ∃ (val : ℤ) (f : (costNetwork cap cost s t val).Flow),
    f.IsMinCost ∧
      ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u
  dist_ge : ∀ dt : ℤ, (distances cap cost res s).getD t none = some dt → (k : ℤ) ≤ dt

/-- Initial phase invariant at `k = 0` (`res = cap`, zero flow). -/
private theorem phaseInv_zero {cap cost : List (List ℕ)} {s t : Fin cap.length}
    (hsq : IsSquare cap) (hno : NoAntiparallel cap) :
    PhaseInv cap cost s t 0 cap := by
  let f₀ : (costNetwork cap cost s t 0).Flow :=
    CostNetwork.Flow.zero (costNetwork cap cost s t 0) fun v => by
      simp [costNetwork, CostNetwork.ofNetwork]
  have hres₀ : ∀ u w : Fin cap.length, entry cap u w + f₀ u w = entry cap u w + f₀ w u := by
    intro u w; rfl
  have hmin₀ : f₀.IsMinCost := by
    apply CostNetwork.isMinCost_of_compSlackness (π := fun _ : Fin cap.length => (0 : ℤ))
    rw [compSlackness_iff_res hno f₀ hres₀]
    intro u w hpos
    unfold resCost
    simp only [hpos, ↓reduceIte]
    omega
  refine ⟨rfl, hsq, ⟨0, f₀, hmin₀, hres₀⟩, ?_⟩
  intro dt hdt
  obtain ⟨p, hp, hpc⟩ := distances_sound cap cost cap s t dt hdt
  have hnonneg : ∀ e ∈ pathArcs p, 0 ≤ resCost cap cost e.1 e.2 := by
    intro e he
    have hpos := hp.pos_res e he
    unfold resCost
    simp only [hpos, ↓reduceIte]
    omega
  have hsum : 0 ≤ ((pathArcs p).map fun e => resCost cap cost e.1 e.2).sum :=
    List.sum_nonneg fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hnonneg e he
  unfold resWalkCost at hpc
  omega

/-- Inductive invariant across `k` iterations of `costPhase`. -/
private theorem phaseInv_iterate {cap cost : List (List ℕ)} {s t : Fin cap.length}
    (hsq : IsSquare cap) (hno : NoAntiparallel cap) (hst : s ≠ t) (k : ℕ) :
    PhaseInv cap cost s t k ((costPhase cap cost s t)^[k] cap) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact phaseInv_zero hsq hno
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨val, f, hf_min, hres⟩ := ih.exists_flow
    have hpr := costPhase_correct hno hst ih.length_eq ih.isSquare f hf_min hres
    refine ⟨hpr.length_eq, hpr.isSquare, hpr.exists_flow, ?_⟩
    intro dt' hdt'
    cases hdt : (distances cap cost ((costPhase cap cost s t)^[k] cap) s).getD t none with
    | none =>
      have hnone := hpr.none_preserved hdt
      rw [hnone] at hdt'
      cases hdt'
    | some dt =>
      have hge := ih.dist_ge dt hdt
      rcases hpr.dist_progress dt hdt with hnone | ⟨dt'', hdt'', hinc⟩
      · rw [hnone] at hdt'; cases hdt'
      · rw [hdt'] at hdt''
        cases hdt''
        omega

/-- Convert a `Fin N` augmenting path to a `ℕ` residual walk when `res` is the residual matrix
of `f`. -/
private theorem isResWalk_map_val_of_augmentingPath {cap cost res : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ} (hres_len : res.length = cap.length)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    {p : List (Fin cap.length)} (hp : f.toNetworkFlow.IsAugmentingPath p) :
    IsResWalk res s t (p.map Fin.val) where
  head_eq := by rw [List.head?_map, hp.head?]; rfl
  last_eq := by rw [List.getLast?_map, hp.getLast?]; rfl
  lt_length x hx := by
    rw [List.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    rw [hres_len]
    exact a.isLt
  pos_res e he := by
    have hpair : ∃ a b : Fin cap.length, (a, b) ∈ pathArcs p ∧ e = (a.val, b.val) := by
      clear hp
      induction p with
      | nil => simp at he
      | cons x rest ih =>
        cases rest with
        | nil => simp at he
        | cons y rest' =>
          simp only [List.map_cons, pathArcs_cons_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨x, y, List.mem_cons_self .., rfl⟩
          · obtain ⟨a, b, hab, rfl⟩ := ih he
            exact ⟨a, b, List.mem_cons_of_mem _ hab, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := hpair
    have hpos := hp.pos_resCap hab
    have heq := hres a b
    have hle : f a b ≤ entry cap a b := f.le_cap a b
    dsimp only [Network.Flow.resCap, network, CostNetwork.Flow.toNetworkFlow] at hpos
    dsimp only
    omega

/-! ### Main theorems -/

/-- `minCostFlowResidual` preserves the number of rows of a square capacity matrix without
antiparallel arcs. -/
theorem length_minCostFlowResidual {cap cost : List (List ℕ)} {s t : Fin cap.length} {C : ℕ}
    (hsq : IsSquare cap) (hno : NoAntiparallel cap) (hst : s ≠ t) :
    (minCostFlowResidual cap cost s t C).length = cap.length :=
  (phaseInv_iterate hsq hno hst (cap.length * (C + 1) + 1)).length_eq

/-- `minCostFlowResidual` preserves squareness of a capacity matrix without antiparallel arcs. -/
theorem isSquare_minCostFlowResidual {cap cost : List (List ℕ)} {s t : Fin cap.length} {C : ℕ}
    (hsq : IsSquare cap) (hno : NoAntiparallel cap) (hst : s ≠ t) :
    IsSquare (minCostFlowResidual cap cost s t C) :=
  (phaseInv_iterate hsq hno hst (cap.length * (C + 1) + 1)).isSquare

/-- **Correctness of `minCostFlowResidual`** ([AhujaMagnantiOrlin1993], Section 9.8): for a square
capacity matrix `cap` without antiparallel arcs, distinct `s ≠ t`, and arc costs bounded by `C` on
all positive-capacity arcs, `minCostFlowResidual cap cost s t C` is the residual capacity matrix of
a minimum-cost flow `f` of `costNetwork cap cost s t val` whose value `val` is the maximum flow
value of `network cap s t`. -/
theorem exists_isMinCost_minCostFlowResidual {cap cost : List (List ℕ)} {s t : Fin cap.length}
    {C : ℕ} (hsq : IsSquare cap) (hno : NoAntiparallel cap) (hst : s ≠ t)
    (hcost : ∀ u w : Fin cap.length, 0 < entry cap u w → entry cost u w ≤ C) :
    ∃ (val : ℤ) (f : (costNetwork cap cost s t val).Flow),
      IsMinCostMaxFlowRes cap cost (minCostFlowResidual cap cost s t C) s t val f := by
  have hinv := phaseInv_iterate (cost := cost) hsq hno hst (cap.length * (C + 1) + 1)
  obtain ⟨val, f, hf_min, hres⟩ := hinv.exists_flow
  have hnc := hasNoNegCycle_of_isMinCost hno hinv.length_eq f hf_min hres
  have hnone : (distances cap cost (minCostFlowResidual cap cost s t C) s).getD t none = none := by
    cases hdt : (distances cap cost (minCostFlowResidual cap cost s t C) s).getD t none with
    | none => rfl
    | some dt =>
      have hge := hinv.dist_ge dt hdt
      have hle := distances_le_cost_bound hcost hinv.length_eq hnc hdt
      have hnat : (cap.length - 1) * C < cap.length * (C + 1) + 1 := by
        have h1 : (cap.length - 1) * C ≤ cap.length * C :=
          Nat.mul_le_mul_right C (Nat.sub_le cap.length 1)
        have h2 : cap.length * (C + 1) = cap.length * C + cap.length := Nat.mul_succ ..
        omega
      have hint : ((cap.length - 1 : ℕ) : ℤ) * (C : ℤ) <
          ((cap.length * (C + 1) + 1 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      omega
  have hno_walk : ¬ ∃ p, IsResWalk (minCostFlowResidual cap cost s t C) s t p :=
    (distances_eq_none_iff hnc s t).mp hnone
  have hmax : f.toNetworkFlow.IsMaxFlow := by
    rw [f.toNetworkFlow.isMaxFlow_iff_not_exists_augmentingPath hst]
    rintro ⟨p, hp⟩
    exact hno_walk ⟨p.map Fin.val, isResWalk_map_val_of_augmentingPath hinv.length_eq f hres hp⟩
  exact ⟨val, f, hf_min, hmax, hres⟩

/-- Non-vacuity witness showing all hypotheses of `exists_isMinCost_minCostFlowResidual` hold
simultaneously on a non-degenerate 3-vertex network. -/
example :
    let cap : List (List ℕ) := [[0, 2, 1], [0, 0, 2], [0, 0, 0]]
    let cost : List (List ℕ) := [[0, 1, 3], [0, 0, 1], [0, 0, 0]]
    IsSquare cap ∧ NoAntiparallel cap ∧ (⟨0, by decide⟩ : Fin cap.length) ≠ ⟨2, by decide⟩ ∧
      ∀ u w : Fin cap.length, 0 < entry cap u w → entry cost u w ≤ 3 := by
  dsimp only [IsSquare, NoAntiparallel]
  decide

end Papers.arxiv_2608_30945.MaxFlow

end
