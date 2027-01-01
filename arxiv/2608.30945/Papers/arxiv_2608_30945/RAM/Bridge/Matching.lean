/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GLW.Oracles
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Bridge.ReturnArc
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCostCore
public import Papers.arxiv_2608_30945.RAM.Call.Oracle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Flow.Augment

/-!
# Bridging minimum-cost flow answers for matching tests (`matchingFlowInstance`)

Connects `matchingFlowInstance adj ps ts` (the unit-capacity bipartite matching network with return
arc `(n + 1, n)` of capacity `|ts|` and cost `-1`, used in the proof of Proposition 5.9) to
`Algorithm.IsTerminalMatching` (`Flow/Matching.lean`) and `IsMatchingOracle` (`GLW/Oracles.lean`).

## Main definitions

* `matchingOfFlow`: extracts a saturating matching `Option (List (ℕ × ℕ))` from a decoded flow
  vector `vals` on `matchingFlowInstance adj ps ts` (testing whether the return arc carries `|ts|`
  units of flow and pairing each `t ∈ ts` with the first `p ∈ ps` sending positive flow to `t`).
* `flowMatchingOracle`: the `Algorithm.MatchingOracle` obtained by decoding `F.answer` on
  `matchingFlowInstance`.

## Main results

* `matchingFlowInstance_isValid`, `matchingFlowInstance_zero_isFeasible`,
  `matchingFlowInstance_answer_exists_minCostFlow`: well-formedness and feasibility.
* `matchingFlowInstance_m_le`, `matchingFlowInstance_maxCapacity_le`,
  `matchingFlowInstance_maxCost_le`: size, capacity, and cost bounds for running-time analysis.
* `matchingFlow_return_eq_iff`: an integral minimum-cost flow puts `|ts|` units on the return arc
  iff some matching from `ps` to `ts` saturates `ts`.
* `matchingOfFlow_spec`, `matchingOfFlow_isSome`: correctness and completeness of `matchingOfFlow`.
* `flowMatchingOracle_isMatchingOracle`: `flowMatchingOracle F` satisfies `IsMatchingOracle`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow MaxFlow Cslib.Algorithms.Lean.MaxFlow Finset

section PublicDefs

/-- Extract a saturating matching from a decoded flow vector `vals` of
`matchingFlowInstance adj ps ts`: if the return arc (the last arc) carries `ts.length` units of
flow, pair each `t ∈ ts` with the first `p ∈ ps` carrying positive flow on `(p, t)`; otherwise
return `none`. -/
@[expose] def matchingOfFlow (adj : List (List ℕ)) (ps ts : List ℕ) (vals : List ℤ) :
    Option (List (ℕ × ℕ)) :=
  let I := matchingFlowInstance adj ps ts
  if vals.getD (I.m - 1) 0 = (ts.length : ℤ) then
    ts.mapM fun t =>
      (ps.find? fun p => 0 < edgeFlowOn I.edges.dropLast vals p t).map (·, t)
  else none

/-- The matching oracle obtained by decoding `F.answer` on `matchingFlowInstance`. -/
noncomputable def flowMatchingOracle (F : FlowOracle) : Algorithm.MatchingOracle :=
  fun adj ps ts =>
    let I := matchingFlowInstance adj ps ts
    (decodeFlowAnswer I (F.answer I)).bind (matchingOfFlow adj ps ts)

/-- Defining equation for `flowMatchingOracle`. -/
theorem flowMatchingOracle_def (F : FlowOracle) (adj : List (List ℕ)) (ps ts : List ℕ) :
    flowMatchingOracle F adj ps ts =
      let I := matchingFlowInstance adj ps ts
      (decodeFlowAnswer I (F.answer I)).bind (matchingOfFlow adj ps ts) := by
  rfl

end PublicDefs

section NetworkHelpers

/-- Forward arc triples of `matchingFlowInstance adj ps ts`. -/
private def matchingArcTriples (adj : List (List ℕ)) (ps ts : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let n := adj.length
  ps.map (fun p => (n, p, 1)) ++
    ps.flatMap (fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)) ++
    ts.map (fun t => (t, n + 1, 1))

private abbrev matchCap (adj : List (List ℕ)) (ps ts : List ℕ) : List (List ℕ) :=
  matrixOfArcs (adj.length + 2) (matchingArcTriples adj ps ts)

private def matchSrc (adj : List (List ℕ)) (ps ts : List ℕ) :
    Fin (matchCap adj ps ts).length :=
  ⟨adj.length, by rw [matchCap, length_matrixOfArcs]; omega⟩

private def matchSink (adj : List (List ℕ)) (ps ts : List ℕ) :
    Fin (matchCap adj ps ts).length :=
  ⟨adj.length + 1, by rw [matchCap, length_matrixOfArcs]; omega⟩

private theorem matchSrc_val (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchSrc adj ps ts).1 = adj.length := rfl

private theorem matchSink_val (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchSink adj ps ts).1 = adj.length + 1 := rfl

private theorem matchingFlowInstance_eq_returnArc (adj : List (List ℕ)) (ps ts : List ℕ) :
    matchingFlowInstance adj ps ts =
      returnArcInstance (adj.length + 2) (matchingArcTriples adj ps ts)
        adj.length (adj.length + 1) ts.length := by
  unfold matchingFlowInstance returnArcInstance matchingArcTriples
  simp only [List.map_append, List.map_map, List.map_flatMap, Function.comp_def]

private theorem matchingArcTriples_lt {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    ∀ a ∈ matchingArcTriples adj ps ts, a.1 < adj.length + 2 ∧ a.2.1 < adj.length + 2 := by
  intro a ha
  unfold matchingArcTriples at ha
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at ha
  rcases ha with (⟨p, hp, rfl⟩ | ⟨p, hp, t, ⟨_, ht⟩, rfl⟩) | ⟨t, ht, rfl⟩
  · have := hps_lt p hp; dsimp only; omega
  · have := hps_lt p hp; have := hts_lt t ht; dsimp only; omega
  · have := hts_lt t ht; dsimp only; omega

private theorem sum_map_ite_eq_zero {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) (h : ∀ x ∈ l, ¬ P x) :
    (l.map fun x => if P x then f x else 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ite_eq_right (h a List.mem_cons_self), Nat.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem sum_map_ite_one_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (a : α) : (l.map fun x => if x = a then 1 else 0).sum = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
  | cons b rest ih =>
    obtain ⟨hb_not, hrest⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, ih hrest]
    by_cases hba : b = a
    · subst hba; simp only [List.mem_cons, true_or, hb_not, ↓reduceIte, Nat.add_zero]
    · have hab : a ≠ b := Ne.symm hba
      simp only [hba, hab, List.mem_cons, false_or, ↓reduceIte, Nat.zero_add]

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
      refine ⟨fun ⟨x, hx, hPx⟩ => ⟨x, List.mem_cons_of_mem a hx, hPx⟩,
        fun ⟨x, hx, hPx⟩ => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd hPx ha
      · exact ⟨x, hmem, hPx⟩

private theorem sum_map_flatMap_nat {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem pos_entry_matchCap_cases {adj : List (List ℕ)} {ps ts : List ℕ}
    {u w : ℕ} (hu : u < adj.length + 2) (hw : w < adj.length + 2)
    (hpos : 0 < entry (matchCap adj ps ts) u w) :
    (u = adj.length ∧ w ∈ ps) ∨
      (u ∈ ps ∧ w ∈ ts ∧ w ∈ adj.getD u []) ∨
      (u ∈ ts ∧ w = adj.length + 1) := by
  unfold matchCap matchingArcTriples at hpos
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
  · rw [sum_map_flatMap_nat] at h2
    have hex : ∃ p ∈ ps, 0 < ((((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
        fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum := by
      by_contra hno; push Not at hno
      have hz : (ps.map fun p => ((((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
          fun a => if a.1 = u ∧ a.2.1 = w then a.2.2 else 0).sum).sum = 0 :=
        List.sum_eq_zero_iff.mpr fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact Nat.eq_zero_of_le_zero (hno p hp)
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

private theorem entry_matchCap_source {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {w : ℕ} (hw : w < adj.length + 2) :
    entry (matchCap adj ps ts) adj.length w = if w ∈ ps then 1 else 0 := by
  unfold matchCap matchingArcTriples
  rw [entry_matrixOfArcs _ (by omega) hw, List.map_append, List.sum_append, List.map_append,
    List.sum_append]
  have hmid : ((ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
      fun a => if a.1 = adj.length ∧ a.2.1 = w then a.2.2 else 0).sum = 0 :=
    sum_map_ite_eq_zero _ _ _ fun a ha ⟨h1, _⟩ => by
      obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha'
      have := hps_lt p hp; omega
  have hsink : ((ts.map fun t => (t, adj.length + 1, 1)).map
      fun a => if a.1 = adj.length ∧ a.2.1 = w then a.2.2 else 0).sum = 0 :=
    sum_map_ite_eq_zero _ _ _ fun a ha ⟨h1, _⟩ => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have := hts_lt t ht; omega
  rw [hmid, hsink, Nat.add_zero, List.map_map]
  have hsrc : (ps.map ((fun a : ℕ × ℕ × ℕ => if a.1 = adj.length ∧ a.2.1 = w then a.2.2 else 0) ∘
      fun p => (adj.length, p, 1))) = ps.map (fun p => if p = w then 1 else 0) :=
    List.map_congr_left fun _ _ => by simp only [Function.comp_apply, true_and]
  rw [hsrc, sum_map_ite_one_of_nodup hps w]

private theorem entry_matchCap_sink {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {u : ℕ} (hu : u < adj.length + 2) :
    entry (matchCap adj ps ts) u (adj.length + 1) = if u ∈ ts then 1 else 0 := by
  unfold matchCap matchingArcTriples
  rw [entry_matrixOfArcs _ hu (by omega), List.map_append, List.sum_append, List.map_append,
    List.sum_append]
  have hsrc : ((ps.map fun p => (adj.length, p, 1)).map
      fun a => if a.1 = u ∧ a.2.1 = adj.length + 1 then a.2.2 else 0).sum = 0 :=
    sum_map_ite_eq_zero _ _ _ fun a ha ⟨_, h2⟩ => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := hps_lt p hp; dsimp only at h2; omega
  have hmid : ((ps.flatMap fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)).map
      fun a => if a.1 = u ∧ a.2.1 = adj.length + 1 then a.2.2 else 0).sum = 0 :=
    sum_map_ite_eq_zero _ _ _ fun a ha ⟨_, h2⟩ => by
      obtain ⟨_, _, ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha'
      have := hts_lt t (of_decide_eq_true (List.mem_filter.mp ht).right); dsimp only at h2; omega
  rw [hsrc, hmid, Nat.zero_add, List.map_map]
  have hsink : (ts.map ((fun a : ℕ × ℕ × ℕ =>
        if a.1 = u ∧ a.2.1 = adj.length + 1 then a.2.2 else 0) ∘
      fun t => (t, adj.length + 1, 1))) = ts.map (fun t => if t = u then 1 else 0) :=
    List.map_congr_left fun _ _ => by simp only [Function.comp_apply, and_true]
  rw [hsink, sum_map_ite_one_of_nodup hts u]

private theorem one_le_entry_matchCap_mid {adj : List (List ℕ)} {ps ts : List ℕ}
    {p t : ℕ} (hp : p ∈ ps) (ht : t ∈ ts) (hedge : t ∈ adj.getD p [])
    (hp_lt : p < adj.length) (ht_lt : t < adj.length) :
    1 ≤ entry (matchCap adj ps ts) p t := by
  unfold matchCap matchingArcTriples
  rw [entry_matrixOfArcs _ (by omega) (by omega), List.map_append, List.sum_append,
    List.map_append, List.sum_append, sum_map_flatMap_nat]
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

private theorem entry_matchCap_in_ps_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hdisj : List.Disjoint ps ts) (hps_lt : ∀ p ∈ ps, p < adj.length)
    {u p : ℕ} (hu : u < adj.length + 2) (hp : p ∈ ps) (hne : u ≠ adj.length) :
    entry (matchCap adj ps ts) u p = 0 := by
  by_contra hnz
  have hp_lt := hps_lt p hp
  rcases pos_entry_matchCap_cases hu (by omega) (Nat.pos_of_ne_zero hnz) with
    ⟨rfl, _⟩ | ⟨_, hpts, _⟩ | ⟨_, hpeq⟩
  · exact hne rfl
  · exact hdisj hp hpts
  · omega

private theorem entry_matchCap_out_ts_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hdisj : List.Disjoint ps ts) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {t w : ℕ} (hw : w < adj.length + 2) (ht : t ∈ ts) (hne : w ≠ adj.length + 1) :
    entry (matchCap adj ps ts) t w = 0 := by
  by_contra hnz
  have ht_lt := hts_lt t ht
  rcases pos_entry_matchCap_cases (by omega) hw (Nat.pos_of_ne_zero hnz) with
    ⟨hteq, _⟩ | ⟨htps, _, _⟩ | ⟨_, rfl⟩
  · omega
  · exact hdisj htps ht
  · exact hne rfl

private theorem entry_matchCap_out_sink_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {w : ℕ} (hw : w < adj.length + 2) :
    entry (matchCap adj ps ts) (adj.length + 1) w = 0 := by
  by_contra hnz
  rcases pos_entry_matchCap_cases (by omega) hw (Nat.pos_of_ne_zero hnz) with
    ⟨heq, _⟩ | ⟨hmem, _, _⟩ | ⟨hmem, _⟩
  · omega
  · have := hps_lt _ hmem; omega
  · have := hts_lt _ hmem; omega

private theorem entry_matchCap_into_src_eq_zero {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {u : ℕ} (hu : u < adj.length + 2) :
    entry (matchCap adj ps ts) u adj.length = 0 := by
  by_contra hnz
  rcases pos_entry_matchCap_cases hu (by omega) (Nat.pos_of_ne_zero hnz) with
    ⟨_, hmem⟩ | ⟨_, hmem, _⟩ | ⟨_, heq⟩
  · have := hps_lt _ hmem; omega
  · have := hts_lt _ hmem; omega
  · omega

end NetworkHelpers

section FlowAndMatching

private theorem matchCap_flow_value_bounds {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (g : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).Flow) :
    0 ≤ g.value ∧ g.value ≤ ts.length := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hin_src : ∑ u : Fin (matchCap adj ps ts).length, (g u (matchSrc adj ps ts) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have h0 : entry (matchCap adj ps ts) u.1 (matchSrc adj ps ts).1 = 0 :=
      entry_matchCap_into_src_eq_zero hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen)
    have hgu : g u (matchSrc adj ps ts) = 0 := Nat.eq_zero_of_le_zero ((g.le_cap u _).trans_eq h0)
    rw [hgu, Nat.cast_zero]
  have hnn : 0 ≤ g.value := by
    unfold Network.Flow.value Network.Flow.netOut
    dsimp only [network]
    rw [hin_src, sub_zero]
    exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hst : matchSrc adj ps ts ≠ matchSink adj ps ts := fun h => by
    have := congrArg Fin.val h; dsimp only [matchSrc, matchSink] at this; omega
  let S := Finset.univ.erase (matchSink adj ps ts)
  have hcut : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).IsCut S :=
    ⟨Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩, Finset.notMem_erase _ _⟩
  have hle_cap : g.value ≤ ((network (matchCap adj ps ts) (matchSrc adj ps ts)
      (matchSink adj ps ts)).cutCapacity S : ℤ) := g.value_le_cutCapacity hcut
  have hsdiff : Finset.univ \ S = {matchSink adj ps ts} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, not_and,
      not_true_eq_false, imp_false, not_not, Finset.mem_singleton, S]
  have hcap_le : (network (matchCap adj ps ts) (matchSrc adj ps ts)
      (matchSink adj ps ts)).cutCapacity S ≤ ts.length := by
    unfold Network.cutCapacity
    rw [hsdiff]
    dsimp only [network]
    have hsum : (∑ u ∈ S, ∑ v ∈ ({matchSink adj ps ts} : Finset _),
        entry (matchCap adj ps ts) u.1 v.1) ≤
        ∑ u : Fin (matchCap adj ps ts).length, if u.1 ∈ ts then 1 else 0 := by
      have h1 : (∑ u ∈ S, ∑ v ∈ ({matchSink adj ps ts} : Finset _),
          entry (matchCap adj ps ts) u.1 v.1) =
          ∑ u ∈ S, if u.1 ∈ ts then 1 else 0 :=
        Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_singleton]
          exact entry_matchCap_sink hts hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen)
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hcard :
        (∑ u : Fin (matchCap adj ps ts).length, if u.1 ∈ ts then 1 else 0) = ts.length := by
      rw [← Finset.sum_filter]
      have hlt' : ∀ x ∈ ts, x < (matchCap adj ps ts).length := fun x hx => by
        rw [hlen]; have := hts_lt x hx; omega
      rw [sum_filter_fin_eq_list_map hts hlt' (fun _ => 1), List.map_const', List.sum_replicate,
        smul_eq_mul, mul_one]
    exact hsum.trans_eq hcard
  exact ⟨hnn, hle_cap.trans (Int.ofNat_le.mpr hcap_le)⟩

/-- Construct a `matchCap` flow of value `ts.length` from a terminal matching `M`. -/
private def matchFlowFun (n : ℕ) (ts : List ℕ) (M : List (ℕ × ℕ)) (u w : ℕ) : ℕ :=
  if u = n ∧ w ∈ M.map Prod.fst then 1
  else if (u, w) ∈ M then 1
  else if u ∈ ts ∧ w = n + 1 then 1
  else 0

/-- Flow conservation of `matchFlowFun` at a matched pre-terminal `v ∈ M.map Prod.fst`. -/
private theorem matchFlowFun_conserve_of_mem_fst {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching adj ps ts M)
    (hdisj : List.Disjoint ps ts) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {v : Fin (matchCap adj ps ts).length} (hv_lt : v.1 < adj.length)
    (hv_fst : v.1 ∈ M.map Prod.fst) :
    ∑ u : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M u.1 v.1 =
      ∑ w : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M v.1 w.1 := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hsnd_ts : ∀ pt ∈ M, pt.2 ∈ ts := fun pt hpt =>
    hM.map_snd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩
  obtain ⟨⟨p0, t0⟩, hmem, hp0⟩ := List.mem_map.mp hv_fst
  dsimp only at hp0
  have hv_nots : v.1 ∉ ts := hdisj (hp0 ▸ hM.fst_mem (p0, t0) hmem)
  have ht0_ts : t0 ∈ ts := hsnd_ts (p0, t0) hmem
  have hin : ∑ u : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M u.1 v.1 = 1 := by
    rw [Finset.sum_eq_single (matchSrc adj ps ts)]
    · unfold matchFlowFun; exact ite_eq_left ⟨rfl, hv_fst⟩
    · intro u _ hus
      unfold matchFlowFun
      rw [ite_eq_right (fun h => hus (Fin.ext h.left)),
        ite_eq_right (fun h => hv_nots (hsnd_ts _ h)),
        ite_eq_right (fun h => by omega)]
    · intro h; exact absurd (Finset.mem_univ _) h
  let tF : Fin (matchCap adj ps ts).length := ⟨t0, by have := hts_lt t0 ht0_ts; omega⟩
  have hout :
      ∑ w : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M v.1 w.1 = 1 := by
    rw [Finset.sum_eq_single tF]
    · unfold matchFlowFun
      rw [ite_eq_right (fun h => by omega), ite_eq_left (by dsimp only [tF]; rwa [← hp0])]
    · intro w _ hwt
      unfold matchFlowFun
      have h2 : (v.1, w.1) ∉ M := fun hmem' => by
        have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hM.nodup_fst)).mp
          hM.nodup_fst
        have hpw : (p0, w.1) ∈ M := hp0 ▸ hmem'
        have heq := hinj _ hpw _ hmem rfl
        exact hwt (Fin.ext (Prod.mk.inj heq).right)
      rw [ite_eq_right (fun h => by omega), ite_eq_right h2, ite_eq_right (fun h => hv_nots h.left)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hin, hout]

/-- Flow conservation of `matchFlowFun` at a terminal `v ∈ ts` (not in `M.map Prod.fst`). -/
private theorem matchFlowFun_conserve_of_mem_ts {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching adj ps ts M) (hts : ts.Nodup)
    (hps_lt : ∀ p ∈ ps, p < adj.length) {v : Fin (matchCap adj ps ts).length}
    (hv_lt : v.1 < adj.length) (hv_fst : v.1 ∉ M.map Prod.fst) (hv_ts : v.1 ∈ ts) :
    ∑ u : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M u.1 v.1 =
      ∑ w : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M v.1 w.1 := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hmem_snd : v.1 ∈ M.map Prod.snd := by rw [hM.map_snd]; exact hv_ts
  obtain ⟨⟨p0, t0⟩, hmem, ht0⟩ := List.mem_map.mp hmem_snd
  dsimp only at ht0
  let pF : Fin (matchCap adj ps ts).length :=
    ⟨p0, by have := hps_lt p0 (hM.fst_mem _ hmem); omega⟩
  have hin :
      ∑ u : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M u.1 v.1 = 1 := by
    rw [Finset.sum_eq_single pF]
    · unfold matchFlowFun
      rw [ite_eq_right (fun h => hv_fst h.right), ite_eq_left (by dsimp only [pF]; rwa [← ht0])]
    · intro u _ hup
      unfold matchFlowFun
      have h2 : (u.1, v.1) ∉ M := fun hmem' => by
        have hnod_snd : (M.map Prod.snd).Nodup := hM.map_snd.symm ▸ hts
        have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd hnod_snd)).mp
          hnod_snd
        have hmem'' : (u.1, t0) ∈ M := ht0.symm ▸ hmem'
        have heq := hinj _ hmem'' _ hmem rfl
        exact hup (Fin.ext (Prod.mk.inj heq).left)
      rw [ite_eq_right (fun h => hv_fst h.right), ite_eq_right h2, ite_eq_right (fun h => by omega)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hout :
      ∑ w : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M v.1 w.1 = 1 := by
    rw [Finset.sum_eq_single (matchSink adj ps ts)]
    · unfold matchFlowFun
      rw [ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => hv_fst (List.mem_map.mpr ⟨_, h, rfl⟩)),
        ite_eq_left ⟨hv_ts, rfl⟩]
    · intro w _ hwt'
      unfold matchFlowFun
      rw [ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => hv_fst (List.mem_map.mpr ⟨_, h, rfl⟩)),
        ite_eq_right (fun h => hwt' (Fin.ext h.right))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hin, hout]

private theorem matchFlowFun_conserve {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching adj ps ts M) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {v : Fin (matchCap adj ps ts).length}
    (hvs : v ≠ matchSrc adj ps ts) (hvt : v ≠ matchSink adj ps ts) :
    ∑ u : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M u.1 v.1 =
      ∑ w : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M v.1 w.1 := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hv_lt : v.1 < adj.length := by
    have h1 : v.1 ≠ adj.length := fun h => hvs (Fin.ext h)
    have h2 : v.1 ≠ adj.length + 1 := fun h => hvt (Fin.ext h)
    omega
  have hsnd_ts : ∀ pt ∈ M, pt.2 ∈ ts := fun pt hpt =>
    hM.map_snd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩
  by_cases hv_fst : v.1 ∈ M.map Prod.fst
  · exact matchFlowFun_conserve_of_mem_fst hM hdisj hts_lt hv_lt hv_fst
  · by_cases hv_ts : v.1 ∈ ts
    · exact matchFlowFun_conserve_of_mem_ts hM hts hps_lt hv_lt hv_fst hv_ts
    · have hin : ∑ u : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M u.1 v.1 = 0 :=
        Finset.sum_eq_zero fun u _ => by
          unfold matchFlowFun
          rw [ite_eq_right (fun h => hv_fst h.right), ite_eq_right (fun h => hv_ts (hsnd_ts _ h)),
            ite_eq_right (fun h => by omega)]
      have hout : ∑ w : Fin (matchCap adj ps ts).length, matchFlowFun adj.length ts M v.1 w.1 = 0 :=
        Finset.sum_eq_zero fun w _ => by
          unfold matchFlowFun
          rw [ite_eq_right (fun h => by omega),
            ite_eq_right (fun h => hv_fst (List.mem_map.mpr ⟨_, h, rfl⟩)),
            ite_eq_right (fun h => hv_ts h.left)]
      rw [hin, hout]

private def flowOfMatching {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching adj ps ts M) (hps : ps.Nodup) (hts : ts.Nodup)
    (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).Flow where
  toFun u w := matchFlowFun adj.length ts M u.1 w.1
  le_cap u w := by
    have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
    dsimp only [network]
    unfold matchFlowFun
    split_ifs with h1 h2 h3
    · obtain ⟨hu_eq, hw⟩ := h1
      obtain ⟨pt, hpt, hpt1⟩ := List.mem_map.mp hw
      have hp := hM.fst_mem pt hpt
      rw [hu_eq, entry_matchCap_source hps hps_lt hts_lt (Nat.lt_of_lt_of_eq w.2 hlen),
        ite_eq_left (hpt1 ▸ hp)]
    · have hp := hM.fst_mem (u.1, w.1) h2
      have hwt : w.1 ∈ ts :=
        hM.map_snd ▸ (List.mem_map.mpr ⟨(u.1, w.1), h2, rfl⟩ : w.1 ∈ M.map Prod.snd)
      exact one_le_entry_matchCap_mid hp hwt (hM.is_edge (u.1, w.1) h2) (hps_lt _ hp) (hts_lt _ hwt)
    · rw [h3.right, entry_matchCap_sink hts hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen),
        ite_eq_left h3.left]
    · exact Nat.zero_le _
  conserve _ hvs hvt := matchFlowFun_conserve hM hts hdisj hps_lt hts_lt hvs hvt

private theorem value_flowOfMatching {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching adj ps ts M) (hps : ps.Nodup) (hts : ts.Nodup)
    (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (flowOfMatching hM hps hts hdisj hps_lt hts_lt).value = (ts.length : ℤ) := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hin : ∑ u : Fin (matchCap adj ps ts).length,
      (flowOfMatching hM hps hts hdisj hps_lt hts_lt u (matchSrc adj ps ts) : ℤ) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have h0 : entry (matchCap adj ps ts) u.1 (matchSrc adj ps ts).1 = 0 :=
        entry_matchCap_into_src_eq_zero hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen)
      have hgu : flowOfMatching hM hps hts hdisj hps_lt hts_lt u (matchSrc adj ps ts) = 0 :=
        Nat.eq_zero_of_le_zero
          (((flowOfMatching hM hps hts hdisj hps_lt hts_lt).le_cap u _).trans_eq h0)
      rw [hgu, Nat.cast_zero]
  have hout : (∑ w : Fin (matchCap adj ps ts).length,
      flowOfMatching hM hps hts hdisj hps_lt hts_lt (matchSrc adj ps ts) w) = ts.length := by
    have hpt : ∀ w : Fin (matchCap adj ps ts).length,
        flowOfMatching hM hps hts hdisj hps_lt hts_lt (matchSrc adj ps ts) w =
          if w.1 ∈ M.map Prod.fst then 1 else 0 := fun w => by
      dsimp only [flowOfMatching, matchFlowFun, matchSrc]
      by_cases hw : w.1 ∈ M.map Prod.fst
      · rw [ite_eq_left ⟨rfl, hw⟩, ite_eq_left hw]
      · have h2 : (adj.length, w.1) ∉ M := fun h =>
          absurd (hps_lt _ (hM.fst_mem _ h)) (Nat.lt_irrefl _)
        have h3 : ¬ (adj.length ∈ ts ∧ w.1 = adj.length + 1) := fun h =>
          absurd (hts_lt _ h.left) (Nat.lt_irrefl _)
        rw [ite_eq_right (fun h => hw h.right), ite_eq_right h2, ite_eq_right h3, ite_eq_right hw]
    simp_rw [hpt]
    rw [← Finset.sum_filter]
    have hlt' : ∀ x ∈ M.map Prod.fst, x < (matchCap adj ps ts).length := fun x hx => by
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hx
      have := hps_lt _ (hM.fst_mem pt hpt); omega
    rw [sum_filter_fin_eq_list_map hM.nodup_fst hlt' (fun _ => 1), List.map_const',
      List.sum_replicate, smul_eq_mul, mul_one, List.length_map]
    have := congrArg List.length hM.map_snd
    simpa only [List.length_map] using this
  unfold Network.Flow.value Network.Flow.netOut
  dsimp only [network]
  rw [hin, sub_zero, ← Nat.cast_sum, hout]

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

private theorem mapM_option_isSome {α β : Type*} (l : List α) (g : α → Option β)
    (h : ∀ x ∈ l, (g x).isSome) : (l.mapM g).isSome := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.mapM_cons, hb, hbs, bind, Option.bind_some, pure, Option.isSome_some]

/-- The value of a `matchCap` flow equals the sum of flow entering the sink from `ts`. -/
private theorem value_eq_sum_into_sink {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (g : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).Flow) :
    g.value = ((∑ u ∈ Finset.univ.filter (fun u : Fin (matchCap adj ps ts).length => u.1 ∈ ts),
        g u (matchSink adj ps ts) : ℕ) : ℤ) := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hst : matchSrc adj ps ts ≠ matchSink adj ps ts := fun h => by
    have := congrArg Fin.val h; dsimp only [matchSrc, matchSink] at this; omega
  let S := Finset.univ.erase (matchSink adj ps ts)
  have hcut : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).IsCut S :=
    ⟨Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩, Finset.notMem_erase _ _⟩
  have hval_sink : g.value =
      ∑ u : Fin (matchCap adj ps ts).length, (g u (matchSink adj ps ts) : ℤ) := by
    rw [g.value_eq_netFlow_across_cut hcut]
    have hsdiff : Finset.univ \ S = {matchSink adj ps ts} := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, not_and,
        not_true_eq_false, imp_false, not_not, Finset.mem_singleton, S]
    rw [hsdiff]
    have hout0 : (∑ u ∈ S, ∑ v ∈ ({matchSink adj ps ts} : Finset _), (g v u : ℤ)) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rw [Finset.sum_singleton]
        have h0 : entry (matchCap adj ps ts) (matchSink adj ps ts).1 u.1 = 0 :=
          entry_matchCap_out_sink_eq_zero hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen)
        have hgu : g (matchSink adj ps ts) u = 0 :=
          Nat.eq_zero_of_le_zero ((g.le_cap _ u).trans_eq h0)
        rw [hgu, Nat.cast_zero]
    have htt0 : g (matchSink adj ps ts) (matchSink adj ps ts) = 0 := by
      have h0 : entry (matchCap adj ps ts) (matchSink adj ps ts).1 (matchSink adj ps ts).1 = 0 :=
        entry_matchCap_out_sink_eq_zero hps_lt hts_lt (by dsimp only [matchSink]; omega)
      exact Nat.eq_zero_of_le_zero ((g.le_cap _ _).trans_eq h0)
    rw [hout0, sub_zero,
      Finset.sum_congr rfl (fun _ _ => Finset.sum_singleton _ _),
      ← Finset.add_sum_erase Finset.univ (fun u => (g u (matchSink adj ps ts) : ℤ))
        (Finset.mem_univ _), htt0, Nat.cast_zero, zero_add]
  rw [hval_sink, Nat.cast_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  have hunot : u.1 ∉ ts := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
  have h0 : entry (matchCap adj ps ts) u.1 (matchSink adj ps ts).1 = 0 := by
    dsimp only [matchSink]
    rw [entry_matchCap_sink hts hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen), ite_eq_right hunot]
  have hgu : g u (matchSink adj ps ts) = 0 := Nat.eq_zero_of_le_zero ((g.le_cap u _).trans_eq h0)
  rw [hgu, Nat.cast_zero]

/-- If a flow in the matching network has value at least `ts.length`, every terminal sends
exactly `1` unit to the sink. -/
private theorem flow_to_sink_eq_one_of_val_ge {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (g : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).Flow)
    (hval : (ts.length : ℤ) ≤ g.value) {x : ℕ} (hx : x ∈ ts) :
    g ⟨x, by rw [matchCap, length_matrixOfArcs]; have := hts_lt x hx; omega⟩
      (matchSink adj ps ts) = 1 := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  let S_ts := Finset.univ.filter fun u : Fin (matchCap adj ps ts).length => u.1 ∈ ts
  have hts_lt' : ∀ y ∈ ts, y < (matchCap adj ps ts).length := fun y hy => by
    rw [hlen]; have := hts_lt y hy; omega
  have hcard : S_ts.card = ts.length := by
    have := sum_filter_fin_eq_list_map hts hts_lt' (fun _ => 1)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const',
      List.sum_replicate] using this
  have hval_S : g.value = ((∑ u ∈ S_ts, g u (matchSink adj ps ts) : ℕ) : ℤ) :=
    value_eq_sum_into_sink hts hps_lt hts_lt g
  have hsum_ge : S_ts.card ≤ ∑ u ∈ S_ts, g u (matchSink adj ps ts) := by
    rw [hcard]; exact Int.ofNat_le.mp (hval_S ▸ hval)
  have hle_one : ∀ u ∈ S_ts, g u (matchSink adj ps ts) ≤ 1 := fun u hu => by
    have huts : u.1 ∈ ts := (Finset.mem_filter.mp hu).right
    have hcap : entry (matchCap adj ps ts) u.1 (matchSink adj ps ts).1 = 1 := by
      dsimp only [matchSink]
      rw [entry_matchCap_sink hts hps_lt hts_lt (Nat.lt_of_lt_of_eq u.2 hlen), ite_eq_left huts]
    exact (g.le_cap u _).trans_eq hcap
  let xF : Fin (matchCap adj ps ts).length := ⟨x, hts_lt' x hx⟩
  suffices h : g xF (matchSink adj ps ts) = 1 from h
  have hx_mem : xF ∈ S_ts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hle := hle_one xF hx_mem
  by_contra hne
  have h0 : g xF (matchSink adj ps ts) = 0 := by omega
  have h1 : ∑ u ∈ S_ts, g u (matchSink adj ps ts) =
      ∑ u ∈ S_ts.erase xF, g u (matchSink adj ps ts) := by
    rw [← Finset.add_sum_erase _ _ hx_mem, h0, zero_add]
  have h2 : ∑ u ∈ S_ts.erase xF, g u (matchSink adj ps ts) ≤ (S_ts.erase xF).card :=
    (Finset.sum_le_sum fun u hu => hle_one u (Finset.mem_of_mem_erase hu)).trans_eq (by
      simp only [Finset.sum_const, smul_eq_mul, mul_one])
  have h3 : (S_ts.erase xF).card + 1 = S_ts.card := Finset.card_erase_add_one hx_mem
  omega

private theorem exists_pos_flow_to_terminal {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (g : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).Flow)
    (hval : (ts.length : ℤ) ≤ g.value) {x : ℕ} (hx : x ∈ ts) :
    ∃ p : Fin (matchCap adj ps ts).length, p.1 ∈ ps ∧
      0 < g p ⟨x, by rw [matchCap, length_matrixOfArcs]; have := hts_lt x hx; omega⟩ := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  let xF : Fin (matchCap adj ps ts).length := ⟨x, by rw [hlen]; have := hts_lt x hx; omega⟩
  have hgx1 : g xF (matchSink adj ps ts) = 1 :=
    flow_to_sink_eq_one_of_val_ge hts hps_lt hts_lt g hval hx
  have hxs : xF ≠ matchSrc adj ps ts := fun h => by
    have := congrArg Fin.val h; dsimp only [xF, matchSrc] at this; have := hts_lt x hx; omega
  have hxt : xF ≠ matchSink adj ps ts := fun h => by
    have := congrArg Fin.val h; dsimp only [xF, matchSink] at this; have := hts_lt x hx; omega
  have hin1 : ∑ u : Fin (matchCap adj ps ts).length, g u xF = 1 := by
    rw [g.conserve xF hxs hxt, Finset.sum_eq_single (matchSink adj ps ts)]
    · exact hgx1
    · intro w _ hwt
      have hwne : w.1 ≠ adj.length + 1 := fun h => hwt (Fin.ext h)
      have h0 : entry (matchCap adj ps ts) xF.1 w.1 = 0 :=
        entry_matchCap_out_ts_eq_zero hdisj hts_lt (Nat.lt_of_lt_of_eq w.2 hlen) hx hwne
      exact Nat.eq_zero_of_le_zero ((g.le_cap xF w).trans_eq h0)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hex : ∃ u : Fin (matchCap adj ps ts).length, 0 < g u xF := by
    by_contra hno; push Not at hno
    have : ∑ u : Fin (matchCap adj ps ts).length, g u xF = 0 :=
      Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hno u)
    omega
  obtain ⟨u, hpos⟩ := hex
  have hcap_pos : 0 < entry (matchCap adj ps ts) u.1 x :=
    lt_of_lt_of_le hpos (g.le_cap u xF)
  have hu_ps : u.1 ∈ ps := by
    rcases pos_entry_matchCap_cases (Nat.lt_of_lt_of_eq u.2 hlen) (by have := hts_lt x hx; omega)
        hcap_pos with ⟨_, hxp⟩ | ⟨hups, _, _⟩ | ⟨_, hxeq⟩
    · exact absurd hx (hdisj hxp)
    · exact hups
    · have := hts_lt x hx; omega
  exact ⟨u, hu_ps, hpos⟩

private theorem sum_out_le_one_of_mem_ps {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (g : (network (matchCap adj ps ts) (matchSrc adj ps ts) (matchSink adj ps ts)).Flow)
    {p : Fin (matchCap adj ps ts).length} (hp : p.1 ∈ ps) :
    ∑ w : Fin (matchCap adj ps ts).length, g p w ≤ 1 := by
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  have hp_lt := hps_lt p.1 hp
  have hps_ne : p ≠ matchSrc adj ps ts := fun h => by
    have := congrArg Fin.val h; dsimp only [matchSrc] at this; omega
  have hpt_ne : p ≠ matchSink adj ps ts := fun h => by
    have := congrArg Fin.val h; dsimp only [matchSink] at this; omega
  rw [← g.conserve p hps_ne hpt_ne, Finset.sum_eq_single (matchSrc adj ps ts)]
  · have hle := g.le_cap (matchSrc adj ps ts) p
    dsimp only [network, matchSrc] at hle
    rw [entry_matchCap_source hps hps_lt hts_lt (Nat.lt_of_lt_of_eq p.2 hlen),
      ite_eq_left hp] at hle
    exact hle
  · intro u _ hus
    have hune : u.1 ≠ adj.length := fun h => hus (Fin.ext h)
    have hle := g.le_cap u p
    dsimp only [network] at hle
    rw [entry_matchCap_in_ps_eq_zero hdisj hps_lt (Nat.lt_of_lt_of_eq u.2 hlen) hp hune] at hle
    exact Nat.eq_zero_of_le_zero hle
  · intro h; exact absurd (Finset.mem_univ _) h

end FlowAndMatching

section MainTheorems

/-- `matchingFlowInstance adj ps ts` is a valid minimum-cost flow instance. -/
theorem matchingFlowInstance_isValid {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    (matchingFlowInstance adj ps ts).IsValid := by
  rw [matchingFlowInstance_eq_returnArc]
  exact returnArcInstance_isValid (matchingArcTriples_lt hps_lt hts_lt) (by omega) (by omega)

/-- The zero flow is feasible for `matchingFlowInstance adj ps ts`. -/
theorem matchingFlowInstance_zero_isFeasible (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).IsFeasible (fun _ => 0) := by
  rw [matchingFlowInstance_eq_returnArc]
  exact returnArcInstance_zero_isFeasible _ _ _ _ _

/-- Any correct answer for `matchingFlowInstance adj ps ts` encodes an integral minimum-cost flow.
-/
theorem matchingFlowInstance_answer_exists_minCostFlow {adj : List (List ℕ)} {ps ts : List ℕ}
    {out : List ℕ} (hout : (matchingFlowInstance adj ps ts).IsCorrectAnswer out) :
    ∃ f : Fin (matchingFlowInstance adj ps ts).m → ℤ,
      (matchingFlowInstance adj ps ts).IsMinCostFlow (fun j => (f j : ℝ)) ∧
        out = 1 :: (List.finRange (matchingFlowInstance adj ps ts).m).flatMap
          fun j => encodeInt (matchingFlowInstance adj ps ts).limbWidth (f j) := by
  rcases hout with ⟨_, hno⟩ | hsome
  · exact absurd (matchingFlowInstance_zero_isFeasible adj ps ts) (hno _)
  · exact hsome

/-- Upper bound on the number of edges in `matchingFlowInstance adj ps ts`. -/
theorem matchingFlowInstance_m_le {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) :
    (matchingFlowInstance adj ps ts).m ≤
      ps.length + (adj.map List.length).sum + ts.length + 1 := by
  have hmid : (ps.flatMap fun p =>
      ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).length ≤
      (adj.map List.length).sum := by
    rw [List.length_flatMap]
    have hle1 : (ps.map fun p =>
        (((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0).length).sum ≤
        (ps.map fun p => (adj.getD p []).length).sum := by
      clear hps hps_lt
      induction ps with
      | nil => exact le_rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.length_map]
        exact Nat.add_le_add (List.length_filter_le _ _) ih
    have hle2 : (ps.map fun p => (adj.getD p []).length).sum ≤ (adj.map List.length).sum := by
      rw [← sum_filter_fin_eq_list_map hps hps_lt]
      have hadj_sum : (adj.map List.length).sum =
          ∑ i : Fin adj.length, (adj.getD i.1 []).length := by
        have hget : ∀ i : Fin adj.length, (adj.getD i.1 []).length = adj[i.1].length := fun i => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
        simp_rw [hget]
        clear hps hps_lt hle1 hget
        induction adj with
        | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Finset.univ_eq_empty,
            Finset.sum_empty]
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
      rw [hadj_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hle1.trans hle2
  simp only [MinCostFlow.Instance.m, matchingFlowInstance, List.length_append, List.length_map,
    List.length_singleton]
  omega

/-- Every capacity and demand in `matchingFlowInstance adj ps ts` is at most `max 1 ts.length`. -/
theorem matchingFlowInstance_maxCapacity_le (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).maxCapacity ≤ max 1 ts.length := by
  unfold MinCostFlow.Instance.maxCapacity
  refine foldr_max_le_of_forall fun x hx => ?_
  simp only [matchingFlowInstance, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_singleton, List.mem_replicate] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨d, ⟨_, rfl⟩, rfl⟩
  · rcases he with ((⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl <;>
      simp only [arc] <;> omega
  · simp only [Int.natAbs_zero]; omega

/-- Every cost in `matchingFlowInstance adj ps ts` has absolute value at most `1`. -/
theorem matchingFlowInstance_maxCost_le (adj : List (List ℕ)) (ps ts : List ℕ) :
    (matchingFlowInstance adj ps ts).maxCost ≤ 1 := by
  unfold MinCostFlow.Instance.maxCost
  refine foldr_max_le_of_forall fun x hx => ?_
  simp only [matchingFlowInstance, List.mem_map, List.mem_append, List.mem_flatMap,
    List.mem_singleton] at hx
  obtain ⟨e, he, rfl⟩ := hx
  rcases he with ((⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl <;>
    simp only [arc] <;> decide

/-- For `p, t < adj.length`, `edgeFlowOn` on `matchingFlowInstance.edges.dropLast` agrees with
`edgeFlowOn` on `matchingFlowInstance.edges` (the return arc is `(n + 1, n)`). -/
theorem matching_edgeFlowOn_dropLast_eq {adj : List (List ℕ)} {ps ts : List ℕ}
    (vals : List ℤ) (hvals : vals.length = (matchingFlowInstance adj ps ts).m)
    {p t : ℕ} (hp : p < adj.length) :
    edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast vals p t =
      edgeFlowOn (matchingFlowInstance adj ps ts).edges vals p t := by
  let I := matchingFlowInstance adj ps ts
  have hsplit : I.edges = I.edges.dropLast ++ [arc (adj.length + 1) adj.length ts.length (-1)] := by
    simp only [I, matchingFlowInstance,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.append_nil]
  have hlen_d : I.edges.dropLast.length + 1 = vals.length := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at h1
    rw [hvals]; exact h1.symm
  have hvals_split : vals = vals.take I.edges.dropLast.length ++
      [vals[I.edges.dropLast.length]'(by omega)] := by
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_take, List.length_singleton]; omega)
      fun i hi _ => ?_
    by_cases hlt : i < I.edges.dropLast.length
    · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
    · have hi_eq : i = I.edges.dropLast.length := by omega
      subst hi_eq
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      have hlen_take : (vals.take I.edges.dropLast.length).length = I.edges.dropLast.length := by
        rw [List.length_take]; omega
      simp only [hlen_take, Nat.sub_self, List.getElem_singleton]
  have hzip_drop : I.edges.dropLast.zip vals =
      I.edges.dropLast.zip (vals.take I.edges.dropLast.length) := by
    refine List.ext_getElem (by simp only [List.length_zip, List.length_take]; omega)
      fun i hi _ => ?_
    simp only [List.getElem_zip, List.getElem_take]
  unfold edgeFlowOn
  conv_rhs => rw [hsplit, hvals_split]
  rw [List.zip_append (by rw [List.length_take]; omega), List.map_append, List.sum_append,
    ← hzip_drop]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, arc, show adj.length + 1 ≠ p by omega, false_and, ↓reduceIte, add_zero]
  rfl

private theorem edgeFlowOn_dropLast_eq_aggFun {adj : List (List ℕ)} {ps ts : List ℕ}
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ) (u w : ℕ) :
    let heq := matchingFlowInstance_eq_returnArc adj ps ts
    edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
      ((List.finRange (matchingFlowInstance adj ps ts).m).map f) u w =
      returnArcAggFun (N := adj.length + 2) (arcs := matchingArcTriples adj ps ts)
        (s := adj.length) (t := adj.length + 1) (K := ts.length)
        (fun j => f (j.cast (congrArg MinCostFlow.Instance.m heq).symm)) u w := by
  intro heq
  let f' : Fin (returnArcInstance (adj.length + 2) (matchingArcTriples adj ps ts)
      adj.length (adj.length + 1) ts.length).m → ℤ :=
    fun j => f (j.cast (congrArg MinCostFlow.Instance.m heq).symm)
  have hzip := zip_dropLast_of_eq heq f
  unfold edgeFlowOn returnArcAggFun
  rw [hzip]
  have hdrop : (returnArcInstance (adj.length + 2) (matchingArcTriples adj ps ts)
      adj.length (adj.length + 1) ts.length).edges.dropLast =
      (matchingArcTriples adj ps ts).map (fun a => arc a.1 a.2.1 a.2.2 0) := by
    simp only [returnArcInstance, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
  rw [hdrop]
  have hziplen : (((matchingArcTriples adj ps ts).map fun a => arc a.1 a.2.1 a.2.2 0).zip
      ((List.finRange _).map f')).length = (matchingArcTriples adj ps ts).length := by
    rw [List.length_zip, List.length_map, List.length_map, List.length_finRange,
      returnArcInstance_m]
    omega
  have hsum : ∀ (l : List (Edge × ℤ)) (g : Edge × ℤ → ℕ),
      (l.map g).sum = ∑ j : Fin l.length, g l[j.1] := fun l g => by
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Finset.univ_eq_empty,
        Finset.sum_empty]
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
  rw [hsum, ← Fin.sum_congr' (fun j : Fin (matchingArcTriples adj ps ts).length =>
      if (matchingArcTriples adj ps ts)[j.1].1 = u ∧ (matchingArcTriples adj ps ts)[j.1].2.1 = w
      then (f' (fwdArcIdx (adj.length + 2) (matchingArcTriples adj ps ts) adj.length
        (adj.length + 1) ts.length j)).toNat
      else 0) hziplen]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, arc, fwdArcIdx]
  congr 2

private theorem matchingFlow_retVal_eq {adj : List (List ℕ)} {ps ts : List ℕ}
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ) :
    let heq := matchingFlowInstance_eq_returnArc adj ps ts
    ((List.finRange (matchingFlowInstance adj ps ts).m).map f).getD
      ((matchingFlowInstance adj ps ts).m - 1) 0 =
      f ((returnArcIdx (adj.length + 2) (matchingArcTriples adj ps ts)
        adj.length (adj.length + 1) ts.length).cast
          (congrArg MinCostFlow.Instance.m heq).symm) := by
  intro heq
  have hm : (matchingFlowInstance adj ps ts).m = (matchingArcTriples adj ps ts).length + 1 := by
    rw [heq, returnArcInstance_m]
  have hlt : (matchingFlowInstance adj ps ts).m - 1 <
      ((List.finRange (matchingFlowInstance adj ps ts).m).map f).length := by
    rw [List.length_map, List.length_finRange]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  exact congrArg f (Fin.ext (by dsimp only [returnArcIdx, Fin.val_cast]; omega))

/-- Distinct matched pairs in `M` (carrying positive flow into `ts`) have distinct first
coordinates. -/
private theorem matchingOfFlow_nodup_fst {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ)
    (hf : (matchingFlowInstance adj ps ts).IsFeasible (fun j => (f j : ℝ)))
    (hsnd : M.map Prod.snd = ts)
    (hpos_mem : ∀ pt ∈ M, pt.1 ∈ ps ∧ 0 < edgeFlowOn
      (matchingFlowInstance adj ps ts).edges.dropLast ((List.finRange _).map f) pt.1 pt.2) :
    (M.map Prod.fst).Nodup := by
  have heq := matchingFlowInstance_eq_returnArc adj ps ts
  let g := returnArcAggFlow (s := adj.length) (t := adj.length + 1) (K := ts.length)
    (matchingArcTriples_lt hps_lt hts_lt) (sF := matchSrc adj ps ts) (tF := matchSink adj ps ts)
    (matchSrc_val adj ps ts) (matchSink_val adj ps ts) (isFeasible_of_eq heq hf)
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd (hsnd.symm ▸ hts))]
  intro a ha b hb hab
  by_contra hne
  have ht_ne : a.2 ≠ b.2 := fun h => hne (Prod.ext hab h)
  obtain ⟨ha_ps, ha_pos⟩ := hpos_mem a ha
  obtain ⟨_, hb_pos⟩ := hpos_mem b hb
  have ha_ts : a.2 ∈ ts := hsnd ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
  have hb_ts : b.2 ∈ ts := hsnd ▸ List.mem_map.mpr ⟨b, hb, rfl⟩
  let pF : Fin (matchCap adj ps ts).length := ⟨a.1, by have := hps_lt a.1 ha_ps; omega⟩
  let taF : Fin (matchCap adj ps ts).length := ⟨a.2, by have := hts_lt a.2 ha_ts; omega⟩
  let tbF : Fin (matchCap adj ps ts).length := ⟨b.2, by have := hts_lt b.2 hb_ts; omega⟩
  have hta_pos : 0 < g pF taF := by
    dsimp only [g]; rw [returnArcAggFlow_apply, ← edgeFlowOn_dropLast_eq_aggFun f]; exact ha_pos
  have htb_pos : 0 < g pF tbF := by
    dsimp only [g]; rw [returnArcAggFlow_apply, ← edgeFlowOn_dropLast_eq_aggFun f]
    dsimp only [pF, tbF]; exact hab ▸ hb_pos
  have hpair_le : g pF taF + g pF tbF ≤ ∑ w : Fin (matchCap adj ps ts).length, g pF w := by
    have hsum_pair : ∑ w ∈ ({taF, tbF} : Finset _), g pF w = g pF taF + g pF tbF :=
      Finset.sum_pair (fun h => ht_ne (congrArg Fin.val h))
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hle1 := sum_out_le_one_of_mem_ps hps hdisj hps_lt hts_lt g (p := pF) ha_ps
  omega

/-- Any `some M` returned by `matchingOfFlow` on an integral feasible flow of
`matchingFlowInstance adj ps ts` is a valid terminal matching from `ps` to `ts` in `adj`. -/
theorem matchingOfFlow_spec {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ)
    (hf : (matchingFlowInstance adj ps ts).IsFeasible (fun j => (f j : ℝ)))
    (hM : matchingOfFlow adj ps ts ((List.finRange _).map f) = some M) :
    Algorithm.IsTerminalMatching adj ps ts M := by
  unfold matchingOfFlow at hM
  dsimp only at hM
  split_ifs at hM with hret
  obtain ⟨hsnd, hall⟩ := mapM_pair_spec ts _ hM
  have heq := matchingFlowInstance_eq_returnArc adj ps ts
  let g := returnArcAggFlow (s := adj.length) (t := adj.length + 1) (K := ts.length)
    (matchingArcTriples_lt hps_lt hts_lt) (sF := matchSrc adj ps ts) (tF := matchSink adj ps ts)
    (matchSrc_val adj ps ts) (matchSink_val adj ps ts) (isFeasible_of_eq heq hf)
  have hpos_mem : ∀ pt ∈ M, pt.1 ∈ ps ∧ 0 < edgeFlowOn
      (matchingFlowInstance adj ps ts).edges.dropLast ((List.finRange _).map f) pt.1 pt.2 :=
    fun pt hpt =>
      ⟨List.mem_of_find?_eq_some (hall pt hpt),
        of_decide_eq_true (List.find?_some (p := fun p => decide (0 < edgeFlowOn
          (matchingFlowInstance adj ps ts).edges.dropLast ((List.finRange _).map f) p pt.2))
          (hall pt hpt))⟩
  have hlen : (matchCap adj ps ts).length = adj.length + 2 := length_matrixOfArcs _ _
  refine ⟨hsnd, matchingOfFlow_nodup_fst hps hts hdisj hps_lt hts_lt f hf hsnd hpos_mem,
    fun pt hpt => (hpos_mem pt hpt).left, fun pt hpt => ?_⟩
  obtain ⟨hp_ps, hpos⟩ := hpos_mem pt hpt
  have ht_ts : pt.2 ∈ ts := hsnd ▸ List.mem_map.mpr ⟨pt, hpt, rfl⟩
  let pF : Fin (matchCap adj ps ts).length := ⟨pt.1, by have := hps_lt pt.1 hp_ps; omega⟩
  let tF : Fin (matchCap adj ps ts).length := ⟨pt.2, by have := hts_lt pt.2 ht_ts; omega⟩
  have hgp : 0 < g pF tF := by
    dsimp only [g]
    rw [returnArcAggFlow_apply, ← edgeFlowOn_dropLast_eq_aggFun f]; exact hpos
  have hcap : 0 < entry (matchCap adj ps ts) pt.1 pt.2 :=
    lt_of_lt_of_le hgp (g.le_cap pF tF)
  rcases pos_entry_matchCap_cases (by have := hps_lt _ hp_ps; omega)
      (by have := hts_lt _ ht_ts; omega) hcap with
    ⟨_, _⟩ | ⟨_, _, hedge⟩ | ⟨_, _⟩
  · have := hps_lt _ hp_ps; omega
  · exact hedge
  · have := hts_lt _ ht_ts; omega

/-- If an integral feasible flow of `matchingFlowInstance adj ps ts` puts `|ts|` units on the return
arc, then `matchingOfFlow` returns `some _`. -/
private theorem matchingOfFlow_isSome_of_ret_eq {adj : List (List ℕ)} {ps ts : List ℕ}
    (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ)
    (hf : (matchingFlowInstance adj ps ts).IsFeasible (fun j => (f j : ℝ)))
    (hret : ((List.finRange (matchingFlowInstance adj ps ts).m).map f).getD
        ((matchingFlowInstance adj ps ts).m - 1) 0 = (ts.length : ℤ)) :
    (matchingOfFlow adj ps ts ((List.finRange _).map f)).isSome := by
  have heq := matchingFlowInstance_eq_returnArc adj ps ts
  let g := returnArcAggFlow (s := adj.length) (t := adj.length + 1) (K := ts.length)
    (matchingArcTriples_lt hps_lt hts_lt) (sF := matchSrc adj ps ts) (tF := matchSink adj ps ts)
    (matchSrc_val adj ps ts) (matchSink_val adj ps ts) (isFeasible_of_eq heq hf)
  have hg_val : g.value = (ts.length : ℤ) := by
    rw [← hret, matchingFlow_retVal_eq f]
    exact returnArcAggFlow_value (s := adj.length) (t := adj.length + 1) (K := ts.length)
      (matchingArcTriples_lt hps_lt hts_lt) (by omega)
      (matchSrc_val adj ps ts) (matchSink_val adj ps ts) (isFeasible_of_eq heq hf)
  unfold matchingOfFlow
  dsimp only
  rw [ite_eq_left hret]
  refine mapM_option_isSome ts _ fun t ht => ?_
  obtain ⟨p, hp, hpos⟩ := exists_pos_flow_to_terminal hts hdisj hps_lt hts_lt g
    (le_of_eq hg_val.symm) ht
  have hpos' : 0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
      ((List.finRange _).map f) p.1 t := by
    rw [edgeFlowOn_dropLast_eq_aggFun f p.1 t]
    dsimp only [g] at hpos
    rwa [returnArcAggFlow_apply] at hpos
  cases hfind : ps.find? fun q =>
      0 < edgeFlowOn (matchingFlowInstance adj ps ts).edges.dropLast
        ((List.finRange _).map f) q t with
  | some _ => rfl
  | none => exact absurd (decide_eq_true hpos') (List.find?_eq_none.mp hfind p.1 hp)

/-- **Matching characterization**: an integral minimum-cost flow of `matchingFlowInstance adj ps ts`
puts `|ts|` units on the return arc if and only if some matching from `ps` to `ts` saturates `ts`.
-/
theorem matchingFlow_return_eq_iff {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ)
    (hmin : (matchingFlowInstance adj ps ts).IsMinCostFlow (fun j => (f j : ℝ))) :
    ((List.finRange (matchingFlowInstance adj ps ts).m).map f).getD
        ((matchingFlowInstance adj ps ts).m - 1) 0 = (ts.length : ℤ) ↔
      ∃ M, Algorithm.IsTerminalMatching adj ps ts M := by
  constructor
  · intro hret
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp
      (matchingOfFlow_isSome_of_ret_eq hts hdisj hps_lt hts_lt f hmin.left hret)
    exact ⟨M, matchingOfFlow_spec hps hts hdisj hps_lt hts_lt f hmin.left hM⟩
  · rintro ⟨M, hM⟩
    have heq := matchingFlowInstance_eq_returnArc adj ps ts
    have hmin' := isMinCostFlow_of_eq heq hmin
    let g := returnArcAggFlow (s := adj.length) (t := adj.length + 1) (K := ts.length)
      (matchingArcTriples_lt hps_lt hts_lt) (sF := matchSrc adj ps ts) (tF := matchSink adj ps ts)
      (matchSrc_val adj ps ts) (matchSink_val adj ps ts) hmin'.left
    have hg_max : g.IsMaxFlow :=
      returnArcAggFlow_isMaxFlow (s := adj.length) (t := adj.length + 1) (K := ts.length)
        (matchingArcTriples_lt hps_lt hts_lt) (by omega)
        (matchSrc_val adj ps ts) (matchSink_val adj ps ts)
        (matchCap_flow_value_bounds hts hps_lt hts_lt) hmin'
    have hg_val : g.value = ((List.finRange (matchingFlowInstance adj ps ts).m).map f).getD
        ((matchingFlowInstance adj ps ts).m - 1) 0 := by
      rw [matchingFlow_retVal_eq f]
      exact returnArcAggFlow_value (s := adj.length) (t := adj.length + 1) (K := ts.length)
        (matchingArcTriples_lt hps_lt hts_lt) (by omega)
        (matchSrc_val adj ps ts) (matchSink_val adj ps ts) hmin'.left
    have hge : (ts.length : ℤ) ≤ g.value := by
      rw [← value_flowOfMatching hM hps hts hdisj hps_lt hts_lt]
      exact hg_max _
    have hle := (matchCap_flow_value_bounds hts hps_lt hts_lt g).right
    omega

/-- Whenever a saturating terminal matching exists, `matchingOfFlow` on an integral minimum-cost
flow of `matchingFlowInstance adj ps ts` returns `some _`. -/
theorem matchingOfFlow_isSome {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps : ps.Nodup) (hts : ts.Nodup) (hdisj : List.Disjoint ps ts)
    (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (f : Fin (matchingFlowInstance adj ps ts).m → ℤ)
    (hmin : (matchingFlowInstance adj ps ts).IsMinCostFlow (fun j => (f j : ℝ)))
    (hex : ∃ M, Algorithm.IsTerminalMatching adj ps ts M) :
    (matchingOfFlow adj ps ts ((List.finRange _).map f)).isSome :=
  matchingOfFlow_isSome_of_ret_eq hts hdisj hps_lt hts_lt f hmin.left
    ((matchingFlow_return_eq_iff hps hts hdisj hps_lt hts_lt f hmin).mpr hex)

/-- The decoded matching oracle `flowMatchingOracle F` satisfies `IsMatchingOracle`. -/
theorem flowMatchingOracle_isMatchingOracle (F : FlowOracle) :
    IsMatchingOracle (flowMatchingOracle F) where
  some_spec _ hps hts hdisj hps_lt hts_lt hM := by
    have hval := matchingFlowInstance_isValid (adj := _) hps_lt hts_lt
    obtain ⟨f, hmin, hout⟩ :=
      matchingFlowInstance_answer_exists_minCostFlow (F.answer_isCorrect hval)
    unfold flowMatchingOracle at hM
    dsimp only at hM
    rw [hout, decodeFlowAnswer_encoded, Option.bind_some] at hM
    exact matchingOfFlow_spec hps hts hdisj hps_lt hts_lt f hmin.left hM
  isSome_of_exists _ hps hts hdisj hps_lt hts_lt hex := by
    have hval := matchingFlowInstance_isValid (adj := _) hps_lt hts_lt
    obtain ⟨f, hmin, hout⟩ :=
      matchingFlowInstance_answer_exists_minCostFlow (F.answer_isCorrect hval)
    unfold flowMatchingOracle
    dsimp only
    rw [hout, decodeFlowAnswer_encoded, Option.bind_some]
    exact matchingOfFlow_isSome hps hts hdisj hps_lt hts_lt f hmin hex

end MainTheorems

end Papers.arxiv_2608_30945.RAM

end
