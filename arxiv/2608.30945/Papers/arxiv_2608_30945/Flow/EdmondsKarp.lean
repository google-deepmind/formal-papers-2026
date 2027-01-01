/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2608_30945.Basic.Network
import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Papers.arxiv_2608_30945.Flow.Augment
import Papers.arxiv_2608_30945.Flow.Search

/-!
# Correctness of the Edmonds–Karp maximum-flow algorithm

Proves that `maxFlowResidual` of `Papers.arxiv_2608_30945.Algorithm.MaxFlow` computes the residual
capacity matrix of a maximum flow in the cslib-frontier network `network cap s t`
([CLRS2009], Section 26.2; [EdmondsKarp1972], Section 1).

By `Flow.Search`, each round that finds a path augments along a shortest augmenting path of the
current flow, and by `Flow.Augment` the matrix update maintains `entry res u w = f.resCap u w`.
By `Cslib.Algorithms.Lean.MaxFlow.Network.shortestAugmentingSeq_length_le_card_mul_posArcs`, at
most `N * |posArcs| ≤ N ^ 3` shortest augmentations can occur, so within `N ^ 3 + 1` rounds the
search terminates with `none`, certifying optimality by Ford–Fulkerson.

## Main results

* `exists_isMaxFlow_maxFlowResidual`: `maxFlowResidual cap s t` is the residual matrix of a maximum
  flow in `network cap s t`.
* `flowOn_eq_of_residual`: on an arc without an antiparallel capacity, `flowOn` recovers `f u w`.
* `maxFlowValue_eq_value_of_residual`: when no arc enters `s`, `maxFlowValue` equals `f.value`.

## Relation to `cslib-frontier`

`cslib-frontier` provides an executable `edmondsKarp` solver over `Network (Fin n)` with `Vector`
matrices (`CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp`). Here `Algorithm.MaxFlow` uses a
list-of-rows solver with an explicit `N ^ 3 + 1` iteration count so that the polynomial-time
multi-tape Turing-machine proofs (`PolyTime/MaxFlow.lean`) apply `ComputableInPolyTime.iterate`
directly on `encList (encList encNat)`. The correctness proof reuses `cslib-frontier`'s flow
definitions (`Network`, `Network.Flow`, `resCap`, `augmentByBottleneck`), shortest-augmenting-path
theory (`resDist`, `IsShortestAugmentingPath`, `shortestAugmentingSeq_length_le_card_mul_posArcs`),
and Ford–Fulkerson optimality (`isMaxFlow_iff_not_exists_augmentingPath`).

## References

* [CLRS2009] T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009.
* [EdmondsKarp1972] J. Edmonds, R. M. Karp, *Theoretical improvements in algorithmic efficiency
  for network flow problems*, J. ACM 19(2) (1972), 248–264.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

section Trace

/-- Noncomputable flow trace coupled to the iterations `(augmentStep s t)^[k] cap`: at each round
`k`, the matrix holds the exact residual capacities of the flow. -/
private noncomputable def traceFlow {cap : List (List ℕ)} (hsq : IsSquare cap)
    (s t : Fin cap.length) :
    (k : ℕ) →
      { f : (network cap s t).Flow //
        ∀ u w : Fin cap.length,
          entry ((augmentStep s.1 t.1)^[k] cap) u.1 w.1 = f.resCap u w }
  | 0 =>
    ⟨Network.Flow.zero (network cap s t), fun u w => by
      simp only [Function.iterate_zero, id_eq, Network.Flow.resCap, Network.Flow.zero_apply,
        Nat.sub_zero, Nat.add_zero, network]⟩
  | k + 1 =>
    let prev := traceFlow hsq s t k
    let r := (augmentStep s.1 t.1)^[k] cap
    let hr_len : r.length = cap.length := length_iterate_augmentStep s.1 t.1 k cap
    let hr_sq : IsSquare r := isSquare_iterate_augmentStep s.1 t.1 k hsq
    match h : (search r s.1).pathTo r.length s.1 t.1 with
    | none =>
      ⟨prev.1, fun u w => by
        rw [Function.iterate_succ_apply']
        dsimp only [augmentStep]
        rw [h]
        exact prev.2 u w⟩
    | some path =>
      let hex := exists_isShortestAugmentingPath_of_search_pathTo_eq_some hr_len prev.2 h
      let p := Classical.choose hex
      let hp := Classical.choose_spec hex
      ⟨prev.1.augmentByBottleneck p hp.right.isAugmentingPath, fun u w => by
        have haug : augmentStep s.1 t.1 r = augment r (p.map Fin.val) := by
          unfold augmentStep
          rw [h, hp.left]
        rw [Function.iterate_succ_apply', haug]
        exact entry_augment_eq_resCap_augmentByBottleneck hr_sq hr_len prev.1 prev.2
          hp.right.isAugmentingPath u w⟩

/-- The shortest augmenting path chosen at round `k` (or `[]` when BFS finds no path). -/
private noncomputable def tracePath {cap : List (List ℕ)} (hsq : IsSquare cap)
    (s t : Fin cap.length) (k : ℕ) : List (Fin cap.length) :=
  let r := (augmentStep s.1 t.1)^[k] cap
  match h : (search r s.1).pathTo r.length s.1 t.1 with
  | none => []
  | some _ =>
    Classical.choose (exists_isShortestAugmentingPath_of_search_pathTo_eq_some
      (length_iterate_augmentStep s.1 t.1 k cap) (traceFlow hsq s t k).2 h)

/-- When BFS at round `k` returns `some path`, round `k + 1` augments `traceFlow k` along the
shortest augmenting path `tracePath k`. -/
private theorem traceFlow_succ_of_some {cap : List (List ℕ)} (hsq : IsSquare cap)
    {s t : Fin cap.length} {k : ℕ} {path : List ℕ}
    (hsome : (search ((augmentStep s.1 t.1)^[k] cap) s.1).pathTo
      ((augmentStep s.1 t.1)^[k] cap).length s.1 t.1 = some path) :
    ∃ hp : (traceFlow hsq s t k).1.IsShortestAugmentingPath (tracePath hsq s t k),
      (traceFlow hsq s t (k + 1)).1 =
        (traceFlow hsq s t k).1.augmentByBottleneck (tracePath hsq s t k) hp.isAugmentingPath := by
  have hex := exists_isShortestAugmentingPath_of_search_pathTo_eq_some
    (length_iterate_augmentStep s.1 t.1 k cap) (traceFlow hsq s t k).2 hsome
  have hp_spec := Classical.choose_spec hex
  have hpath : tracePath hsq s t k = Classical.choose hex := by
    unfold tracePath
    dsimp only
    split
    · rename_i hnone
      rw [hsome] at hnone
      exact absurd hnone (Option.some_ne_none _)
    · rename_i path' hsome'
      have : path' = path := Option.some.inj (hsome'.symm.trans hsome)
      subst this
      rfl
  have hflow : (traceFlow hsq s t (k + 1)).1 =
      (traceFlow hsq s t k).1.augmentByBottleneck (Classical.choose hex)
        hp_spec.right.isAugmentingPath := by
    conv_lhs => unfold traceFlow
    dsimp only
    split
    · rename_i hnone
      rw [hsome] at hnone
      exact absurd hnone (Option.some_ne_none _)
    · rename_i path' hsome'
      have : path' = path := Option.some.inj (hsome'.symm.trans hsome)
      subst this
      rfl
  refine ⟨hpath.symm ▸ hp_spec.right, ?_⟩
  simpa only [hpath] using hflow

/-- Once BFS returns `none`, `augmentStep` fixes the matrix on all subsequent rounds. -/
private theorem iterate_augmentStep_of_none {s t : ℕ} {r : List (List ℕ)}
    (hnone : (search r s).pathTo r.length s t = none) (m : ℕ) :
    (augmentStep s t)^[m] r = r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold augmentStep
    rw [hnone]

/-- Within `cap.length ^ 3 + 1` rounds, some round must fail to find an augmenting path, by the
Edmonds–Karp augmentation bound. -/
private theorem exists_round_pathTo_eq_none {cap : List (List ℕ)} (hsq : IsSquare cap)
    {s t : Fin cap.length} (hst : s ≠ t) :
    ∃ k < cap.length ^ 3 + 1,
      (search ((augmentStep s.1 t.1)^[k] cap) s.1).pathTo
        ((augmentStep s.1 t.1)^[k] cap).length s.1 t.1 = none := by
  by_contra hno
  push Not at hno
  have hseq : (network cap s t).IsShortestAugmentingSeq (cap.length ^ 3 + 1)
      (fun k => (traceFlow hsq s t k).1) (tracePath hsq s t) := by
    intro k hk
    obtain ⟨path, hsome⟩ := Option.ne_none_iff_exists'.mp (hno k hk)
    exact traceFlow_succ_of_some hsq hsome
  have hbound : cap.length ^ 3 + 1 ≤
      Fintype.card (Fin cap.length) * (network cap s t).posArcs.card :=
    (network cap s t).shortestAugmentingSeq_length_le_card_mul_posArcs hst hseq
  have hpos : (network cap s t).posArcs.card ≤ cap.length * cap.length := by
    calc (network cap s t).posArcs.card
        ≤ Fintype.card (Fin cap.length × Fin cap.length) := Finset.card_le_univ _
      _ = cap.length * cap.length := by rw [Fintype.card_prod, Fintype.card_fin]
  have hcard : Fintype.card (Fin cap.length) = cap.length := Fintype.card_fin cap.length
  have hcube : cap.length * (cap.length * cap.length) = cap.length ^ 3 := by
    rw [pow_succ, pow_two, mul_comm (cap.length * cap.length) cap.length]
  have hle : cap.length ^ 3 + 1 ≤ cap.length ^ 3 := by
    calc cap.length ^ 3 + 1
        ≤ cap.length * (network cap s t).posArcs.card := by rwa [hcard] at hbound
      _ ≤ cap.length * (cap.length * cap.length) := Nat.mul_le_mul_left _ hpos
      _ = cap.length ^ 3 := hcube
  omega

end Trace

section MainTheorems

/-- `maxFlowResidual cap s t` is the residual capacity matrix of a maximum flow in
`network cap s t` ([EdmondsKarp1972], Section 1; [CLRS2009], Theorem 26.8). -/
theorem exists_isMaxFlow_maxFlowResidual {cap : List (List ℕ)} (hsq : IsSquare cap)
    {s t : Fin cap.length} (hst : s ≠ t) :
    ∃ f : (network cap s t).Flow, f.IsMaxFlow ∧
      ∀ u w : Fin cap.length,
        entry (maxFlowResidual cap s t) u w + f u w = entry cap u w + f w u := by
  obtain ⟨k, hk, hnone⟩ := exists_round_pathTo_eq_none hsq hst
  let f := (traceFlow hsq s t k).1
  have hf_res : ∀ u w : Fin cap.length,
      entry ((augmentStep s.1 t.1)^[k] cap) u.1 w.1 = f.resCap u w :=
    (traceFlow hsq s t k).2
  have hno_aug : ¬ ∃ p, f.IsAugmentingPath p :=
    not_exists_augmentingPath_of_search_pathTo_eq_none
      (length_iterate_augmentStep s.1 t.1 k cap) hf_res hnone
  have hmax : f.IsMaxFlow := (f.isMaxFlow_iff_not_exists_augmentingPath hst).mpr hno_aug
  have hfixed : maxFlowResidual cap s.1 t.1 = (augmentStep s.1 t.1)^[k] cap := by
    unfold maxFlowResidual
    have hsplit : cap.length ^ 3 + 1 = (cap.length ^ 3 + 1 - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact iterate_augmentStep_of_none hnone (cap.length ^ 3 + 1 - k)
  refine ⟨f, hmax, fun u w => ?_⟩
  rw [hfixed, hf_res u w]
  have hle : f u w ≤ entry cap u.1 w.1 := f.le_cap u w
  unfold Network.Flow.resCap
  dsimp only [network]
  omega

/-- On an arc `(u, w)` with no antiparallel capacity (`entry cap w u = 0`), `flowOn` recovers the
flow `f u w` from the residual equation. -/
theorem flowOn_eq_of_residual {cap res : List (List ℕ)} {s t : Fin cap.length}
    (f : (network cap s t).Flow) {u w : Fin cap.length}
    (hres : entry res u w + f u w = entry cap u w + f w u) (hcap : entry cap w u = 0) :
    flowOn cap res u w = f u w := by
  have hwu : f w u = 0 := by
    have hle : f w u ≤ entry cap w u := f.le_cap w u
    omega
  unfold flowOn
  omega

/-- Summing a function over `List.range n` equals summing over `Fin n`. -/
private theorem sum_map_range_eq_sum_fin (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.1 := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]
    rfl

/-- When no arc enters the source `s`, `maxFlowValue cap s t` equals the value of any flow `f`
satisfying the residual equation for `maxFlowResidual cap s t`. -/
theorem maxFlowValue_eq_value_of_residual {cap : List (List ℕ)} {s t : Fin cap.length}
    (f : (network cap s t).Flow)
    (hres : ∀ u w : Fin cap.length,
      entry (maxFlowResidual cap s t) u w + f u w = entry cap u w + f w u)
    (hs : ∀ u : Fin cap.length, entry cap u s = 0) :
    (maxFlowValue cap s t : ℤ) = f.value := by
  unfold maxFlowValue Network.Flow.value Network.Flow.netOut
  dsimp only [network]
  have hin : (∑ u : Fin cap.length, (f u s : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hle : f u s ≤ entry cap u s := f.le_cap u s
    have h0 : entry cap u s = 0 := hs u
    have : f u s = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hin, sub_zero, sum_map_range_eq_sum_fin, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [flowOn_eq_of_residual f (hres s w) (hs w)]

end MainTheorems

section NonVacuity

/-- Non-vacuity witness for `exists_isMaxFlow_maxFlowResidual` and
`maxFlowValue_eq_value_of_residual` on a 3-vertex network `0 → 1 → 2` with parallel arc `0 → 2`. -/
example :
    let cap : List (List ℕ) := [[0, 2, 1], [0, 0, 3], [0, 0, 0]]
    IsSquare cap ∧ (⟨0, by decide⟩ : Fin cap.length) ≠ ⟨2, by decide⟩ ∧
      (∀ u : Fin cap.length, entry cap u (⟨0, by decide⟩ : Fin cap.length) = 0) := by
  refine ⟨?_, by decide, by decide⟩
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;> rfl

end NonVacuity

end Papers.arxiv_2608_30945.MaxFlow

end
