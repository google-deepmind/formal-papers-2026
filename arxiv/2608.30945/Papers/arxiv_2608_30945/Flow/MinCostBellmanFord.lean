/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2608_30945.Algorithm.MinCostFlow
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Correctness of Bellman–Ford for minimum-cost residual networks

This file proves the correctness of `MaxFlow.distances` from
`Papers.arxiv_2608_30945.Algorithm.MinCostFlow`, the in-place Bellman–Ford relaxation over a
residual capacity matrix `res` with residual arc costs `resCost cap cost`.

When the residual network has no negative-cost closed walk (equivalently, no negative-cost simple
cycle), `distances cap cost res s` computes the exact least cost of a residual walk from `s` to
every vertex `v`, returning `none` precisely when `v` is unreachable from `s`.

## Main definitions

* `MaxFlow.IsResWalk`: a directed walk of positive residual capacity in `res`.
* `MaxFlow.resWalkCost`: the total `resCost` along a walk.
* `MaxFlow.HasNoNegCycle`: every closed residual walk has nonnegative cost.
* `MaxFlow.IsSimpleResCycle`: a nonempty closed residual walk whose starting vertices are distinct.

## Main results

* `MaxFlow.hasNoNegCycle_of_no_neg_simple_cycle`: no negative simple cycle implies
  `HasNoNegCycle`.
* `MaxFlow.hasNoNegCycle_of_potential`: a feasible node potential implies `HasNoNegCycle`.
* `MaxFlow.distances_eq_none_iff`, `MaxFlow.distances_eq_some_iff`: `distances` computes the
  exact shortest-path distance from `s`, or `none` when unreachable.
* `MaxFlow.distances_self`, `MaxFlow.distances_triangle`: distance `0` at `s` and the
  shortest-path triangle inequality along every positive-capacity residual arc.

## Relation to `cslib-frontier`

`cslib-frontier` provides an executable cycle-canceling minimum-cost flow solver
(`CostNetwork.cycleCancelInt` in `CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow`). Cycle
canceling is only pseudo-polynomial in the arc capacities, whereas Theorems 3 and 4 allow
exponentially large binary-encoded vertex weights with small arc costs `C ≤ k`. Accordingly,
`Algorithm/MinCostFlow.lean` implements the primal-dual algorithm ([AhujaMagnantiOrlin1993],
Section 9.8) over list matrices so that `PolyTime/MinCostFlow.lean` certifies polynomial time in
`N (C + 1) + 1` phases. This file verifies the list-based Bellman–Ford distance routine used to
construct node potentials; `Flow/MinCostPhase.lean` and `Flow/MinCostFlow.lean` reuse
`cslib-frontier`'s `CostNetwork`, `CostNetwork.CompSlackness`, `isMinCost_of_compSlackness`, and
`isMinCost_iff_exists_compSlackness`.

## References

* [AhujaMagnantiOrlin1993] R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory,
  Algorithms, and Applications*, Prentice Hall, 1993.
* [CLRS2009] T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Residual walks, costs, and negative cycles -/

/-- A directed walk from `u` to `v` in the residual matrix `res`: a vertex list starting at `u`,
ending at `v`, staying in `0, …, res.length - 1`, and using only arcs of positive residual
capacity. -/
structure IsResWalk (res : List (List ℕ)) (u v : ℕ) (p : List ℕ) : Prop where
  /-- The walk starts at `u`. -/
  head_eq : p.head? = some u
  /-- The walk ends at `v`. -/
  last_eq : p.getLast? = some v
  /-- Every vertex on the walk is a valid index `< res.length`. -/
  lt_length : ∀ x ∈ p, x < res.length
  /-- Every consecutive arc of the walk has positive residual capacity. -/
  pos_res : ∀ e ∈ pathArcs p, 0 < entry res e.1 e.2

/-- Total residual cost of a vertex walk `p`. -/
@[expose] def resWalkCost (cap cost : List (List ℕ)) (p : List ℕ) : ℤ :=
  ((pathArcs p).map fun e => resCost cap cost e.1 e.2).sum

/-- Every closed residual walk in `res` has nonnegative cost. -/
@[expose] def HasNoNegCycle (cap cost res : List (List ℕ)) : Prop :=
  ∀ (v : ℕ) (p : List ℕ), IsResWalk res v v p → 0 ≤ resWalkCost cap cost p

/-- A simple directed cycle in the residual network `res` based at `v`: a closed walk of at least
two vertices whose vertices before the final return are distinct. -/
structure IsSimpleResCycle (res : List (List ℕ)) (v : ℕ) (p : List ℕ) : Prop where
  /-- The cycle is a closed residual walk at `v`. -/
  walk : IsResWalk res v v p
  /-- The cycle has at least one arc (at least two vertices). -/
  two_le : 2 ≤ p.length
  /-- All starting vertices along the cycle are distinct. -/
  nodup_dropLast : p.dropLast.Nodup

/-- Every residual walk is nonempty. -/
theorem IsResWalk.ne_nil {res : List (List ℕ)} {u v : ℕ} {p : List ℕ}
    (hp : IsResWalk res u v p) : p ≠ [] := by
  intro h
  have := hp.head_eq
  simp only [h, List.head?_nil, reduceCtorEq] at this

/-- A single vertex `< res.length` forms a trivial residual walk. -/
theorem IsResWalk.singleton {res : List (List ℕ)} {u : ℕ} (hu : u < res.length) :
    IsResWalk res u u [u] where
  head_eq := rfl
  last_eq := rfl
  lt_length x hx := by
    simp only [List.mem_singleton] at hx
    exact hx ▸ hu
  pos_res _ he := by simp only [pathArcs_singleton, List.not_mem_nil] at he

/-- A singleton walk has zero cost. -/
theorem resWalkCost_singleton (cap cost : List (List ℕ)) (u : ℕ) :
    resWalkCost cap cost [u] = 0 := by
  simp only [resWalkCost, pathArcs_singleton, List.map_nil, List.sum_nil]

/-- Appending a positive-capacity residual arc `(v, w)` extends a residual walk to `w`. -/
theorem IsResWalk.snoc {res : List (List ℕ)} {u v w : ℕ} {p : List ℕ}
    (hp : IsResWalk res u v p) (hw : w < res.length) (harc : 0 < entry res v w) :
    IsResWalk res u w (p ++ [w]) where
  head_eq := by
    rw [List.head?_append_of_ne_nil _ hp.ne_nil]
    exact hp.head_eq
  last_eq := List.getLast?_concat
  lt_length x hx := by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hp.lt_length x hx
    · exact hw
  pos_res e he := by
    rw [pathArcs_append_singleton hp.ne_nil hp.last_eq] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hp.pos_res e he
    · exact harc

/-- Appending one vertex adds the last arc's residual cost. -/
theorem resWalkCost_snoc (cap cost : List (List ℕ)) {p : List ℕ} {v w : ℕ}
    (hp : p ≠ []) (hlast : p.getLast? = some v) :
    resWalkCost cap cost (p ++ [w]) = resWalkCost cap cost p + resCost cap cost v w := by
  simp only [resWalkCost, pathArcs_append_singleton hp hlast, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- A residual walk of length at most `1` is the singleton walk `[u]` with `u = v`. -/
theorem IsResWalk.eq_singleton_of_length_le_one {res : List (List ℕ)} {u v : ℕ}
    {p : List ℕ} (hp : IsResWalk res u v p) (hlen : p.length ≤ 1) :
    u = v ∧ p = [u] := by
  match p with
  | [] => exact (hp.ne_nil rfl).elim
  | [a] =>
    have hu : a = u := Option.some.inj hp.head_eq
    have hv : a = v := Option.some.inj hp.last_eq
    exact ⟨hu.symm.trans hv, by rw [hu]⟩
  | _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-- A residual walk of length at least `2` splits into a prefix walk and its final arc. -/
theorem IsResWalk.split_snoc {res : List (List ℕ)} {u w : ℕ} {p : List ℕ}
    (hp : IsResWalk res u w p) (hlen : 2 ≤ p.length) :
    ∃ (q : List ℕ) (v : ℕ),
      p = q ++ [w] ∧ IsResWalk res u v q ∧ 0 < entry res v w ∧ q.length + 1 = p.length := by
  have hp_ne : p ≠ [] := hp.ne_nil
  have hlast : p.getLast hp_ne = w := by
    have h1 := hp.last_eq
    rw [List.getLast?_eq_some_getLast hp_ne] at h1
    exact Option.some.inj h1
  have hsplit : p.dropLast ++ [w] = p := by
    rw [← hlast]
    exact List.dropLast_append_getLast hp_ne
  have hq_ne : p.dropLast ≠ [] := by
    intro h
    rw [h] at hsplit
    have : p.length = 1 := by rw [← hsplit]; rfl
    omega
  refine ⟨p.dropLast, p.dropLast.getLast hq_ne, hsplit.symm, ?_, ?_, ?_⟩
  · refine ⟨?_, List.getLast?_eq_some_getLast hq_ne, ?_, ?_⟩
    · have hh := hp.head_eq
      rw [← hsplit, List.head?_append_of_ne_nil _ hq_ne] at hh
      exact hh
    · intro x hx
      apply hp.lt_length
      rw [← hsplit]
      exact List.mem_append_left _ hx
    · intro e he
      apply hp.pos_res
      rw [← hsplit, pathArcs_append_singleton hq_ne (List.getLast?_eq_some_getLast hq_ne)]
      exact List.mem_append_left _ he
  · have hmem : (p.dropLast.getLast hq_ne, w) ∈ pathArcs (p.dropLast ++ [w]) := by
      rw [pathArcs_append_singleton hq_ne (List.getLast?_eq_some_getLast hq_ne)]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    rw [hsplit] at hmem
    exact hp.pos_res _ hmem
  · simp only [List.length_dropLast]
    omega

/-! ### Cycle peeling and simple walks -/

/-- Consecutive arcs of `a ++ x :: d` split cleanly at `x`. -/
private theorem pathArcs_append_cons {α : Type*} (a : List α) (x : α) (d : List α) :
    pathArcs (a ++ x :: d) = pathArcs (a ++ [x]) ++ pathArcs (x :: d) := by
  induction a with
  | nil => simp
  | cons y rest ih =>
    cases rest with
    | nil => simp
    | cons z rest' =>
      simp only [List.cons_append, pathArcs_cons_cons, List.cons.injEq, true_and]
      exact ih

/-- Splitting a list with a duplicate into `a ++ x :: b ++ x :: c`. -/
private theorem exists_split_of_not_nodup {α : Type*} {l : List α} (h : ¬ l.Nodup) :
    ∃ (a b c : List α) (x : α), l = a ++ x :: b ++ x :: c := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons y ys ih =>
    rw [List.nodup_cons] at h
    by_cases hy : y ∈ ys
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hy
      exact ⟨[], b, c, y, by simp⟩
    · have hys : ¬ ys.Nodup := fun hnd => h ⟨hy, hnd⟩
      obtain ⟨a, b, c, x, rfl⟩ := ih hys
      exact ⟨y :: a, b, c, x, by simp⟩

/-- Shortening `a ++ x :: b ++ x :: c` to `a ++ x :: c` preserves the `IsResWalk` structure. -/
private theorem split_loop_walk_rem {res : List (List ℕ)} {u v x : ℕ} {a b c : List ℕ}
    (hp : IsResWalk res u v (a ++ x :: b ++ x :: c))
    (harcs : pathArcs (a ++ x :: b ++ x :: c) =
      pathArcs (a ++ [x]) ++ pathArcs (x :: b ++ [x]) ++ pathArcs (x :: c)) :
    IsResWalk res u v (a ++ x :: c) := by
  have hp_eq : a ++ x :: b ++ x :: c = a ++ x :: (b ++ x :: c) := by
    simp only [List.append_assoc, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases a with
    | nil => simpa only [List.nil_append, List.cons_append, List.head?_cons] using hp.head_eq
    | cons y a' => simpa only [List.cons_append, List.head?_cons] using hp.head_eq
  · have hlast := hp.last_eq
    rw [hp_eq] at hlast
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x _)] at hlast ⊢
    have hlast2 : (x :: (b ++ x :: c)).getLast? = (x :: c).getLast? := by
      rw [show x :: (b ++ x :: c) = (x :: b) ++ x :: c from rfl]
      exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x c)
    exact hlast2.symm.trans hlast
  · intro y hy
    apply hp.lt_length
    simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
  · intro e he
    apply hp.pos_res
    rw [harcs]; rw [pathArcs_append_cons a x c] at he
    simp only [List.mem_append] at he ⊢; tauto

/-- Removing a loop `x :: b ++ [x]` from `p = a ++ x :: b ++ x :: c` preserves endpoints,
valid vertices, positive residual arcs, and additively splits the walk cost. -/
private theorem split_loop_walk {cap cost res : List (List ℕ)} {u v x : ℕ}
    {a b c : List ℕ} (hp : IsResWalk res u v (a ++ x :: b ++ x :: c)) :
    IsResWalk res u v (a ++ x :: c) ∧
      IsResWalk res x x (x :: b ++ [x]) ∧
      resWalkCost cap cost (a ++ x :: b ++ x :: c) =
        resWalkCost cap cost (a ++ x :: c) + resWalkCost cap cost (x :: b ++ [x]) := by
  have hp_eq : a ++ x :: b ++ x :: c = a ++ x :: (b ++ x :: c) := by
    simp only [List.append_assoc, List.cons_append]
  have harcs :
      pathArcs (a ++ x :: b ++ x :: c) =
        pathArcs (a ++ [x]) ++ pathArcs (x :: b ++ [x]) ++ pathArcs (x :: c) := by
    rw [hp_eq, pathArcs_append_cons a x (b ++ x :: c),
      show x :: (b ++ x :: c) = (x :: b) ++ x :: c from rfl,
      pathArcs_append_cons (x :: b) x c, List.append_assoc]
  have hcyc : IsResWalk res x x (x :: b ++ [x]) := by
    refine ⟨rfl, List.getLast?_concat, ?_, ?_⟩
    · intro y hy
      apply hp.lt_length
      simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto
    · intro e he
      apply hp.pos_res
      rw [harcs]; simp only [List.mem_append]; exact Or.inl (Or.inr he)
  have hcost :
      resWalkCost cap cost (a ++ x :: b ++ x :: c) =
        resWalkCost cap cost (a ++ x :: c) + resWalkCost cap cost (x :: b ++ [x]) := by
    simp only [resWalkCost, harcs, pathArcs_append_cons a x c, List.map_append, List.sum_append]
    omega
  exact ⟨split_loop_walk_rem hp harcs, hcyc, hcost⟩

/-- If every simple residual cycle has nonnegative cost, then every closed residual walk has
nonnegative cost. -/
theorem hasNoNegCycle_of_no_neg_simple_cycle {cap cost res : List (List ℕ)}
    (hsimple : ∀ v p, IsSimpleResCycle res v p → 0 ≤ resWalkCost cap cost p) :
    HasNoNegCycle cap cost res := by
  intro v p hp
  induction hn : p.length using Nat.strong_induction_on generalizing v p with
  | _ n ih =>
    by_cases hlen : p.length ≤ 1
    · obtain ⟨_, rfl⟩ := hp.eq_singleton_of_length_le_one hlen
      rw [resWalkCost_singleton]
    · have h2 : 2 ≤ p.length := by omega
      by_cases hnd : p.dropLast.Nodup
      · exact hsimple v p ⟨hp, h2, hnd⟩
      · obtain ⟨a, b, c, x, hdrop⟩ := exists_split_of_not_nodup hnd
        have hp_ne : p ≠ [] := hp.ne_nil
        have hlast : p.getLast hp_ne = v := by
          have h1 := hp.last_eq
          rw [List.getLast?_eq_some_getLast hp_ne] at h1
          exact Option.some.inj h1
        have hp_eq : p = a ++ x :: b ++ x :: (c ++ [v]) := by
          have h1 := (List.dropLast_append_getLast hp_ne).symm
          rw [hlast, hdrop] at h1
          simpa [List.append_assoc] using h1
        rw [hp_eq] at hp hn ⊢
        obtain ⟨hrem, hcyc, hcost⟩ := split_loop_walk (cap := cap) (cost := cost) hp
        have hlen_rem : (a ++ x :: (c ++ [v])).length < n := by
          rw [← hn]
          simp only [List.length_append, List.length_cons]
          omega
        have hlen_cyc : (x :: b ++ [x]).length < n := by
          rw [← hn]
          simp only [List.length_append, List.length_cons]
          omega
        have h1 := ih _ hlen_rem (v := v) (p := a ++ x :: (c ++ [v])) hrem rfl
        have h2 := ih _ hlen_cyc (v := x) (p := x :: b ++ [x]) hcyc rfl
        omega

/-- A feasible potential `π` bounds the cost of every residual walk from below by `π v - π u`. -/
theorem potential_le_resWalkCost {cap cost res : List (List ℕ)} {π : ℕ → ℤ}
    (hπ : ∀ u w, u < res.length → w < res.length → 0 < entry res u w →
      π w ≤ π u + resCost cap cost u w)
    {u v : ℕ} {p : List ℕ} (hp : IsResWalk res u v p) :
    π v - π u ≤ resWalkCost cap cost p := by
  induction hn : p.length using Nat.strong_induction_on generalizing v p with
  | _ n ih =>
    by_cases hlen : p.length ≤ 1
    · obtain ⟨rfl, rfl⟩ := hp.eq_singleton_of_length_le_one hlen
      rw [resWalkCost_singleton, sub_self]
    · obtain ⟨q, w, rfl, hq, harc, hqlen⟩ := hp.split_snoc (by omega)
      have hsub := ih q.length (by omega) hq rfl
      have hstep := hπ w v (hq.lt_length w (List.mem_of_getLast? hq.last_eq))
        (hp.lt_length v (List.mem_of_getLast? hp.last_eq)) harc
      rw [resWalkCost_snoc cap cost hq.ne_nil hq.last_eq]
      omega

/-- A feasible potential rules out negative-cost closed walks. -/
theorem hasNoNegCycle_of_potential {cap cost res : List (List ℕ)} {π : ℕ → ℤ}
    (hπ : ∀ u w, u < res.length → w < res.length → 0 < entry res u w →
      π w ≤ π u + resCost cap cost u w) :
    HasNoNegCycle cap cost res := by
  intro v p hp
  have h := potential_le_resWalkCost hπ hp
  omega

/-- Under `HasNoNegCycle`, every residual walk from `u` to `v` has a duplicate-free residual
walk from `u` to `v` of no greater cost. -/
theorem exists_nodup_resWalk_le {cap cost res : List (List ℕ)}
    (hnc : HasNoNegCycle cap cost res) {u v : ℕ} {p : List ℕ} (hp : IsResWalk res u v p) :
    ∃ p', IsResWalk res u v p' ∧ p'.Nodup ∧ resWalkCost cap cost p' ≤ resWalkCost cap cost p := by
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hnd : p.Nodup
    · exact ⟨p, hp, hnd, le_rfl⟩
    · obtain ⟨a, b, c, x, rfl⟩ := exists_split_of_not_nodup hnd
      obtain ⟨hrem, hcyc, hcost⟩ := split_loop_walk (cap := cap) (cost := cost) hp
      have hcyc_nonneg : 0 ≤ resWalkCost cap cost (x :: b ++ [x]) := hnc x _ hcyc
      have hlen_rem : (a ++ x :: c).length < n := by
        rw [← hn]
        simp only [List.length_append, List.length_cons]
        omega
      obtain ⟨p', hp', hnd', hle⟩ := ih _ hlen_rem hrem rfl
      exact ⟨p', hp', hnd', by omega⟩

/-- A duplicate-free list of naturals strictly below `N` has length at most `N`. -/
private theorem nodup_length_le_of_lt {N : ℕ} {p : List ℕ}
    (hnd : p.Nodup) (hlt : ∀ x ∈ p, x < N) : p.length ≤ N := by
  have hsub : p.toFinset ⊆ Finset.range N := by
    intro x hx
    rw [Finset.mem_range]
    exact hlt x (List.mem_toFinset.mp hx)
  calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

/-! ### Option-ℤ distance ordering and `List.set`/`getD` helpers -/

/-- Distance ordering on `Option ℤ`, treating `none` as `+∞`. -/
private def leOpt : Option ℤ → Option ℤ → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

private theorem leOpt_refl (x : Option ℤ) : leOpt x x := by
  cases x <;> simp [leOpt]

private theorem leOpt_trans {x y z : Option ℤ} (hxy : leOpt x y) (hyz : leOpt y z) :
    leOpt x z := by
  cases x <;> cases y <;> cases z <;>
    first | exact trivial | exact hxy.elim | exact hyz.elim | exact le_trans hxy hyz

private theorem getD_set_eq {α : Type*} (l : List α) (w : ℕ) (x d : α) (hw : w < l.length) :
    (l.set w x).getD w d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hw]

private theorem getD_set_ne {α : Type*} (l : List α) (w v : ℕ) (x d : α) (hne : w ≠ v) :
    (l.set w x).getD v d = l.getD v d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-! ### Analysis of `relax` and `distances` -/

/-- One inner arc relaxation of `relax`, factored out for modular proofs. -/
private def relaxArc (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    (d : List (Option ℤ)) (w : ℕ) : List (Option ℤ) :=
  if 0 < entry res u w then
    let c := du + resCost cap cost u w
    match d.getD w none with
    | some dw => if c < dw then d.set w (some c) else d
    | none => d.set w (some c)
  else d

/-- One outer vertex relaxation of `relax`. -/
private def relaxFrom (cap cost res : List (List ℕ)) (d : List (Option ℤ)) (u : ℕ) :
    List (Option ℤ) :=
  match d.getD u none with
  | none => d
  | some du => (List.range res.length).foldl (relaxArc cap cost res u du) d

private theorem relax_eq_foldl (cap cost res : List (List ℕ)) (d : List (Option ℤ)) :
    relax cap cost res d = (List.range res.length).foldl (relaxFrom cap cost res) d := rfl

private theorem length_relaxArc (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    (d : List (Option ℤ)) (w : ℕ) :
    (relaxArc cap cost res u du d w).length = d.length := by
  unfold relaxArc
  split_ifs
  · cases h : d.getD w none with
    | none => simp
    | some dw =>
      dsimp only
      split_ifs <;> simp
  · rfl

private theorem length_foldl_relaxArc (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    (l : List ℕ) (d : List (Option ℤ)) :
    (l.foldl (relaxArc cap cost res u du) d).length = d.length := by
  induction l generalizing d with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih, length_relaxArc]

private theorem length_relaxFrom (cap cost res : List (List ℕ)) (d : List (Option ℤ)) (u : ℕ) :
    (relaxFrom cap cost res d u).length = d.length := by
  unfold relaxFrom
  cases d.getD u none with
  | none => rfl
  | some du => exact length_foldl_relaxArc cap cost res u du _ d

/-- `relax` preserves the length of the distance list. -/
theorem length_relax (cap cost res : List (List ℕ)) (d : List (Option ℤ)) :
    (relax cap cost res d).length = d.length := by
  rw [relax_eq_foldl]
  generalize List.range res.length = l
  induction l generalizing d with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons, ih, length_relaxFrom]

private theorem length_iterate_relax (cap cost res : List (List ℕ)) (k : ℕ)
    (d : List (Option ℤ)) :
    ((relax cap cost res)^[k] d).length = d.length := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, length_relax]

/-- `distances cap cost res s` has length `res.length`. -/
theorem length_distances (cap cost res : List (List ℕ)) (s : ℕ) :
    (distances cap cost res s).length = res.length := by
  unfold distances
  rw [length_iterate_relax]
  simp

private theorem relaxArc_le (cap cost res : List (List ℕ)) (u : ℕ) (du : ℤ)
    (d : List (Option ℤ)) (w v : ℕ) :
    leOpt ((relaxArc cap cost res u du d w).getD v none) (d.getD v none) := by
  unfold relaxArc
  split_ifs with hpos
  · cases hw : d.getD w none with
    | none =>
      by_cases heq : w = v
      · subst heq; rw [hw]; trivial
      · rw [getD_set_ne _ _ _ _ _ heq]; exact leOpt_refl _
    | some dw =>
      dsimp only
      split_ifs with hlt
      · by_cases heq : w = v
        · subst heq
          by_cases hlt_len : w < d.length
          · rw [getD_set_eq _ _ _ _ hlt_len, hw]; exact le_of_lt hlt
          · have hnone : d.getD w none = none := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt_len)]
              rfl
            rw [hnone] at hw; cases hw
        · rw [getD_set_ne _ _ _ _ _ heq]; exact leOpt_refl _
      · exact leOpt_refl _
  · exact leOpt_refl _

private theorem foldl_leOpt {step : List (Option ℤ) → ℕ → List (Option ℤ)}
    (hmono : ∀ d a v, leOpt ((step d a).getD v none) (d.getD v none))
    (l : List ℕ) (d : List (Option ℤ)) (v : ℕ) :
    leOpt ((l.foldl step d).getD v none) (d.getD v none) := by
  induction l generalizing d with
  | nil => exact leOpt_refl _
  | cons a as ih =>
    rw [List.foldl_cons]
    exact leOpt_trans (ih (step d a)) (hmono d a v)

private theorem relaxFrom_le (cap cost res : List (List ℕ)) (d : List (Option ℤ)) (u v : ℕ) :
    leOpt ((relaxFrom cap cost res d u).getD v none) (d.getD v none) := by
  unfold relaxFrom
  cases d.getD u none with
  | none => exact leOpt_refl _
  | some du => exact foldl_leOpt (relaxArc_le cap cost res u du) _ d v

private theorem relax_le (cap cost res : List (List ℕ)) (d : List (Option ℤ)) (v : ℕ) :
    leOpt ((relax cap cost res d).getD v none) (d.getD v none) :=
  foldl_leOpt (relaxFrom_le cap cost res) _ d v

private theorem relaxArc_hit (cap cost res : List (List ℕ)) {u w : ℕ} {du : ℤ}
    {d : List (Option ℤ)} (hw : w < d.length) (hpos : 0 < entry res u w) :
    leOpt ((relaxArc cap cost res u du d w).getD w none)
      (some (du + resCost cap cost u w)) := by
  unfold relaxArc
  simp only [hpos, ↓reduceIte]
  cases hdw : d.getD w none with
  | none =>
    dsimp only
    rw [getD_set_eq _ _ _ _ hw]
    exact le_rfl
  | some dw =>
    dsimp only
    split_ifs with hlt
    · rw [getD_set_eq _ _ _ _ hw]
      exact le_rfl
    · rw [hdw]
      exact not_lt.mp hlt

private theorem foldl_relaxArc_hit (cap cost res : List (List ℕ)) {u w : ℕ} {du : ℤ}
    {l : List ℕ} {d : List (Option ℤ)} (hw_mem : w ∈ l) (hw : w < d.length)
    (hpos : 0 < entry res u w) :
    leOpt ((l.foldl (relaxArc cap cost res u du) d).getD w none)
      (some (du + resCost cap cost u w)) := by
  induction l generalizing d with
  | nil => simp at hw_mem
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hw_mem with rfl | hmem
    · exact leOpt_trans (foldl_leOpt (relaxArc_le cap cost res u du) as _ w)
        (relaxArc_hit cap cost res hw hpos)
    · exact ih hmem (by rw [length_relaxArc]; exact hw)

/-- One round of `relax` guarantees `d'[w] ≤ d[u] + resCost(u, w)` on every positive residual
arc `(u, w)`. -/
private theorem relax_triangle_step (cap cost res : List (List ℕ)) {d : List (Option ℤ)}
    (hd : d.length = res.length) {u w : ℕ} (hu : u < res.length) (hw : w < res.length)
    (hpos : 0 < entry res u w) {du : ℤ} (hdu : d.getD u none = some du) :
    leOpt ((relax cap cost res d).getD w none) (some (du + resCost cap cost u w)) := by
  rw [relax_eq_foldl]
  have hu_mem : u ∈ List.range res.length := List.mem_range.mpr hu
  have hgen : ∀ (l : List ℕ) (d' : List (Option ℤ)),
      d'.length = res.length → u ∈ l → leOpt (d'.getD u none) (some du) →
        leOpt ((l.foldl (relaxFrom cap cost res) d').getD w none)
          (some (du + resCost cap cost u w)) := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons a as ih =>
      intro d' hd' hmem hle
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · cases hdu' : d'.getD u none with
        | none => rw [hdu'] at hle; exact hle.elim
        | some du' =>
          rw [hdu'] at hle
          have hstep : leOpt ((relaxFrom cap cost res d' u).getD w none)
              (some (du' + resCost cap cost u w)) := by
            unfold relaxFrom
            rw [hdu']
            exact foldl_relaxArc_hit cap cost res (List.mem_range.mpr hw) (hd' ▸ hw) hpos
          have h1 := foldl_leOpt (relaxFrom_le cap cost res) as (relaxFrom cap cost res d' u) w
          have h2 : leOpt (some (du' + resCost cap cost u w)) (some (du + resCost cap cost u w)) :=
            by dsimp only [leOpt] at hle ⊢; omega
          exact leOpt_trans h1 (leOpt_trans hstep h2)
      · exact ih (relaxFrom cap cost res d' a)
          (by rw [length_relaxFrom, hd']) hmem'
          (leOpt_trans (relaxFrom_le cap cost res d' a u) hle)
  exact hgen (List.range res.length) d hd hu_mem (by rw [hdu]; exact le_rfl)

/-- Every finite distance in `d` is realized by an actual residual walk from `s`. -/
private def SoundDist (cap cost res : List (List ℕ)) (s : ℕ) (d : List (Option ℤ)) : Prop :=
  d.length = res.length ∧
    ∀ v x, d.getD v none = some x → ∃ p, IsResWalk res s v p ∧ resWalkCost cap cost p = x

private theorem soundDist_relaxArc {cap cost res : List (List ℕ)} {s u w : ℕ} {du : ℤ}
    {d : List (Option ℤ)} (hs : SoundDist cap cost res s d)
    (hpu : ∃ p, IsResWalk res s u p ∧ resWalkCost cap cost p = du) (hw : w < res.length) :
    SoundDist cap cost res s (relaxArc cap cost res u du d w) := by
  refine ⟨by rw [length_relaxArc, hs.left], fun v x hv => ?_⟩
  unfold relaxArc at hv
  split_ifs at hv with hpos
  · have hnew : ∃ p, IsResWalk res s w p ∧ resWalkCost cap cost p = du + resCost cap cost u w := by
      obtain ⟨p, hp, hpc⟩ := hpu
      exact ⟨p ++ [w], hp.snoc hw hpos, by rw [resWalkCost_snoc cap cost hp.ne_nil hp.last_eq, hpc]⟩
    cases hdw : d.getD w none with
    | none =>
      rw [hdw] at hv
      by_cases heq : w = v
      · subst heq
        rw [getD_set_eq _ _ _ _ (hs.left ▸ hw)] at hv
        cases hv; exact hnew
      · rw [getD_set_ne _ _ _ _ _ heq] at hv
        exact hs.right v x hv
    | some dw =>
      rw [hdw] at hv
      dsimp only at hv
      split_ifs at hv with hlt
      · by_cases heq : w = v
        · subst heq
          rw [getD_set_eq _ _ _ _ (hs.left ▸ hw)] at hv
          cases hv; exact hnew
        · rw [getD_set_ne _ _ _ _ _ heq] at hv
          exact hs.right v x hv
      · exact hs.right v x hv
  · exact hs.right v x hv

private theorem soundDist_relaxFrom {cap cost res : List (List ℕ)} {s u : ℕ}
    {d : List (Option ℤ)} (hs : SoundDist cap cost res s d) :
    SoundDist cap cost res s (relaxFrom cap cost res d u) := by
  unfold relaxFrom
  cases hdu : d.getD u none with
  | none => exact hs
  | some du =>
    have hpu := hs.right u du hdu
    have hgen : ∀ (l : List ℕ) (d' : List (Option ℤ)),
        (∀ w ∈ l, w < res.length) → SoundDist cap cost res s d' →
          SoundDist cap cost res s (l.foldl (relaxArc cap cost res u du) d') := by
      intro l
      induction l with
      | nil => intro d' _ hd'; exact hd'
      | cons w ws ih =>
        intro d' hl hd'
        rw [List.foldl_cons]
        exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (soundDist_relaxArc hd' hpu (hl w (List.mem_cons_self ..)))
    exact hgen (List.range res.length) d (fun w hw => List.mem_range.mp hw) hs

private theorem soundDist_relax {cap cost res : List (List ℕ)} {s : ℕ}
    {d : List (Option ℤ)} (hs : SoundDist cap cost res s d) :
    SoundDist cap cost res s (relax cap cost res d) := by
  rw [relax_eq_foldl]
  generalize List.range res.length = l
  induction l generalizing d with
  | nil => exact hs
  | cons u us ih =>
    rw [List.foldl_cons]
    exact ih (soundDist_relaxFrom hs)

private def initDist (N s : ℕ) : List (Option ℤ) :=
  (List.range N).map fun v => if v = s then some 0 else none

private theorem initDist_getD (N s v : ℕ) :
    (initDist N s).getD v none = if v < N ∧ v = s then some 0 else none := by
  unfold initDist
  by_cases hv : v < N <;> simp [List.getD_eq_getElem?_getD, hv]

private theorem soundDist_initDist (cap cost res : List (List ℕ)) (s : ℕ) :
    SoundDist cap cost res s (initDist res.length s) := by
  refine ⟨by simp only [initDist, List.length_map, List.length_range], fun v x hv => ?_⟩
  rw [initDist_getD] at hv
  split_ifs at hv with h
  obtain ⟨hv_lt, rfl⟩ := h
  cases hv
  exact ⟨[v], IsResWalk.singleton hv_lt, resWalkCost_singleton cap cost v⟩

/-- Every finite entry of `distances cap cost res s` is the cost of some residual walk from `s`. -/
theorem distances_sound (cap cost res : List (List ℕ)) (s v : ℕ) (x : ℤ)
    (h : (distances cap cost res s).getD v none = some x) :
    ∃ p, IsResWalk res s v p ∧ resWalkCost cap cost p = x := by
  have hiter : ∀ k,
      SoundDist cap cost res s ((relax cap cost res)^[k] (initDist res.length s)) := by
    intro k
    induction k with
    | zero => exact soundDist_initDist cap cost res s
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact soundDist_relax ih
  exact (hiter res.length).2 v x h

/-- After `k` rounds of `relax`, every residual walk from `s` to `v` of at most `k` arcs
(i.e. `p.length ≤ k + 1`) upper-bounds the computed distance at `v`. -/
private theorem iterate_relax_le_walkCost (cap cost res : List (List ℕ)) (s : ℕ) :
    ∀ (k v : ℕ) (p : List ℕ),
      IsResWalk res s v p → p.length ≤ k + 1 →
        leOpt (((relax cap cost res)^[k] (initDist res.length s)).getD v none)
          (some (resWalkCost cap cost p)) := by
  intro k
  induction k with
  | zero =>
    intro v p hp hlen
    obtain ⟨rfl, rfl⟩ := hp.eq_singleton_of_length_le_one hlen
    have hs : s < res.length := hp.lt_length s (List.mem_singleton_self s)
    rw [Function.iterate_zero_apply, initDist_getD]
    simp [hs, resWalkCost_singleton, leOpt]
  | succ k ih =>
    intro v p hp hlen
    rw [Function.iterate_succ_apply']
    by_cases hk : p.length ≤ k + 1
    · exact leOpt_trans (relax_le cap cost res _ v) (ih v p hp hk)
    · obtain ⟨q, u, rfl, hq, harc, hqlen⟩ := hp.split_snoc (by omega)
      have hq_le := ih u q hq (by omega)
      cases hdu : ((relax cap cost res)^[k] (initDist res.length s)).getD u none with
      | none => rw [hdu] at hq_le; exact hq_le.elim
      | some du =>
        rw [hdu] at hq_le
        have hlen_d : ((relax cap cost res)^[k] (initDist res.length s)).length = res.length := by
          rw [length_iterate_relax]; simp only [initDist, List.length_map, List.length_range]
        have hu_lt : u < res.length := hq.lt_length u (List.mem_of_getLast? hq.last_eq)
        have hv_lt : v < res.length := hp.lt_length v (List.mem_of_getLast? hp.last_eq)
        have hstep := relax_triangle_step cap cost res hlen_d hu_lt hv_lt harc hdu
        rw [resWalkCost_snoc cap cost hq.ne_nil hq.last_eq]
        exact leOpt_trans hstep (by dsimp only [leOpt] at hq_le ⊢; omega)

/-- Under `HasNoNegCycle`, `distances cap cost res s` is at most the cost of every residual walk
from `s` to `v`. -/
theorem distances_le_resWalkCost {cap cost res : List (List ℕ)}
    (hnc : HasNoNegCycle cap cost res) {s v : ℕ} {p : List ℕ} (hp : IsResWalk res s v p) :
    ∃ d, (distances cap cost res s).getD v none = some d ∧ d ≤ resWalkCost cap cost p := by
  obtain ⟨p', hp', hnd', hle⟩ := exists_nodup_resWalk_le hnc hp
  have hlen : p'.length ≤ res.length + 1 :=
    le_trans (nodup_length_le_of_lt hnd' hp'.lt_length) (Nat.le_succ _)
  have hopt := iterate_relax_le_walkCost cap cost res s res.length v p' hp' hlen
  unfold distances
  cases hd : ((relax cap cost res)^[res.length] (initDist res.length s)).getD v none with
  | none => rw [hd] at hopt; exact hopt.elim
  | some d =>
    rw [hd] at hopt
    exact ⟨d, hd, le_trans hopt hle⟩

/-- **Bellman–Ford reachability characterization**: when the residual network has no negative
cycles, `distances cap cost res s` is `none` at `v` iff no residual walk from `s` to `v` exists. -/
theorem distances_eq_none_iff {cap cost res : List (List ℕ)}
    (hnc : HasNoNegCycle cap cost res) (s v : ℕ) :
    (distances cap cost res s).getD v none = none ↔ ¬ ∃ p, IsResWalk res s v p := by
  constructor
  · intro hnone ⟨p, hp⟩
    obtain ⟨d, hd, _⟩ := distances_le_resWalkCost hnc hp
    rw [hnone] at hd
    cases hd
  · intro hno
    cases hd : (distances cap cost res s).getD v none with
    | none => rfl
    | some d =>
      obtain ⟨p, hp, _⟩ := distances_sound cap cost res s v d hd
      exact (hno ⟨p, hp⟩).elim

/-- **Bellman–Ford optimality characterization**: when the residual network has no negative
cycles, `(distances cap cost res s).getD v none = some d` iff `d` is the least cost of a residual
walk from `s` to `v`. -/
theorem distances_eq_some_iff {cap cost res : List (List ℕ)}
    (hnc : HasNoNegCycle cap cost res) (s v : ℕ) (d : ℤ) :
    (distances cap cost res s).getD v none = some d ↔
      (∃ p, IsResWalk res s v p ∧ resWalkCost cap cost p = d) ∧
      (∀ p, IsResWalk res s v p → d ≤ resWalkCost cap cost p) := by
  constructor
  · intro hd
    refine ⟨distances_sound cap cost res s v d hd, fun p hp => ?_⟩
    obtain ⟨d', hd', hle⟩ := distances_le_resWalkCost hnc hp
    rw [hd] at hd'
    cases hd'
    exact hle
  · rintro ⟨⟨p₀, hp₀, hcost₀⟩, hmin⟩
    obtain ⟨d', hd', hle⟩ := distances_le_resWalkCost hnc hp₀
    obtain ⟨p₁, hp₁, hcost₁⟩ := distances_sound cap cost res s v d' hd'
    have hge : d ≤ d' := hcost₁ ▸ hmin p₁ hp₁
    have heq : d' = d := le_antisymm (hcost₀ ▸ hle) hge
    rw [hd', heq]

/-- When the residual network has no negative cycles, the distance from `s` to itself is `0`. -/
theorem distances_self {cap cost res : List (List ℕ)} (hnc : HasNoNegCycle cap cost res)
    {s : ℕ} (hs : s < res.length) :
    (distances cap cost res s).getD s none = some 0 := by
  rw [distances_eq_some_iff hnc]
  refine ⟨⟨[s], IsResWalk.singleton hs, resWalkCost_singleton cap cost s⟩, fun p hp => ?_⟩
  exact hnc s p hp

/-- Triangle inequality for `distances`: every residual arc `(u, w)` out of a reached vertex `u`
reaches `w` with `d(w) ≤ d(u) + resCost(u, w)`. -/
theorem distances_triangle {cap cost res : List (List ℕ)} (hnc : HasNoNegCycle cap cost res)
    {s u w : ℕ} {du : ℤ} (hu : (distances cap cost res s).getD u none = some du)
    (hw : w < res.length) (hpos : 0 < entry res u w) :
    ∃ dw, (distances cap cost res s).getD w none = some dw ∧
      dw ≤ du + resCost cap cost u w := by
  obtain ⟨p, hp, hcost⟩ := distances_sound cap cost res s u du hu
  obtain ⟨dw, hdw, hle⟩ := distances_le_resWalkCost hnc (hp.snoc hw hpos)
  rw [resWalkCost_snoc cap cost hp.ne_nil hp.last_eq, hcost] at hle
  exact ⟨dw, hdw, hle⟩

end Papers.arxiv_2608_30945.MaxFlow

end
