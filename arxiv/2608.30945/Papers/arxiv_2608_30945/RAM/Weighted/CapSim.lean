/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.Matching
public import Papers.arxiv_2608_30945.RAM.Weighted.CapSimDefs

import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Capacity-lowering simulation for `GLWeightedPartition` (Algorithm 4)

Proves, in pure Lean without word-RAM machinery, that running Algorithm 4
(`Algorithm.glWeightedSolveWith M A`) on `lowerCapacities I` (where every terminal capacity `c_t`
is replaced by `min c_t (W + 1)`) returns the exact same output list as running it on `I`, for
every matching oracle `M` and every capacity-insensitive split-assignment oracle `A` (in
particular, `RAM.flowSplitAssignmentOracle F ess`).

## Main results

* `stepWith_capRel`: one step of `Algorithm.GLWState.stepWith M A` preserves `OptCapRel`.
* `stepWith_preserves_nodup_len`: every succeeding step preserves `alive.Nodup` and
  `capacities.length = terminals.length`.
* `iterate_stepWith_capRel`: arbitrary iterations of `stepWith M A` preserve `OptCapRel`.
* `glWeightedPartitionWith_lowerCaps` and `glWeightedSolveWith_lowerCaps`: `lowerCapacities I`
  yields the exact same output of Algorithm 4 as `I`.
* `isAlgorithm4Output_of_lowerCaps`: the flow-oracle output on `lowerCapacities I` satisfies
  `IsAlgorithm4Output I`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Step-by-step simulation of `Algorithm.GLWState.stepWith` -/

/-- Auxiliary induction for `findIdx?_zero_eq`. -/
private theorem findIdx?_go_zero_eq {W : ℕ} :
    ∀ (l l' : List ℕ) (k : ℕ),
      l.length = l'.length →
      (∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length),
        l[i] = l'[i] ∨ (W < l[i] ∧ W < l'[i])) →
      List.findIdx?.go (fun c => decide (c = 0)) l k =
        List.findIdx?.go (fun c => decide (c = 0)) l' k
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hlen, _ => by
    simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one] at hlen
  | _ :: _, [], _, hlen, _ => by
    simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hlen
  | a :: xs, b :: ys, k, hlen, hcap => by
    have h0 : decide (a = 0) = decide (b = 0) := by
      rcases hcap 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) with heq | ⟨ha, hb⟩
      · simp only [List.getElem_cons_zero] at heq; rw [heq]
      · simp only [List.getElem_cons_zero] at ha hb
        have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        simp only [ha0, hb0, decide_false]
    dsimp only [List.findIdx?.go]
    by_cases hb : b = 0
    · have ha : decide (a = 0) = true := h0.trans (decide_eq_true hb)
      simp only [ha, hb, decide_true, ↓reduceIte]
    · have ha : decide (a = 0) = false := h0.trans (decide_eq_false hb)
      simp only [ha, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine findIdx?_go_zero_eq (W := W) xs ys (k + 1) (Nat.succ.inj hlen) fun i hi hi' => ?_
      simpa only [List.getElem_cons_succ] using
        hcap (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')

/-- Two capacity lists whose entries agree or both exceed `W` have the same first zero index. -/
private theorem findIdx?_zero_eq {l l' : List ℕ} {W : ℕ}
    (hlen : l.length = l'.length)
    (hcap : ∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length),
      l[i] = l'[i] ∨ (W < l[i] ∧ W < l'[i])) :
    l.findIdx? (· = 0) = l'.findIdx? (· = 0) :=
  findIdx?_go_zero_eq l l' 0 hlen hcap

/-- Erasing an element rejected by `P` does not change `filter P`. -/
private theorem filter_erase_of_neg {l : List ℕ} {P : ℕ → Bool} {t : ℕ} (hP : P t = false) :
    (l.erase t).filter P = l.filter P := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    by_cases hat : a = t
    · subst hat
      simp only [List.erase_cons_head, List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.erase_cons, beq_iff_eq, hat, ↓reduceIte, List.filter_cons, ih]

/-- Erasing an element accepted by `P` commutes with `filter P`. -/
private theorem filter_erase_of_pos {l : List ℕ} {P : ℕ → Bool} {p : ℕ} (hP : P p = true) :
    (l.erase p).filter P = (l.filter P).erase p := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    by_cases hap : a = p
    · subst hap
      simp only [List.erase_cons_head, List.filter_cons, hP, ↓reduceIte]
    · simp only [List.erase_cons, beq_iff_eq, hap, ↓reduceIte, List.filter_cons]
      cases hPa : P a
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.erase_cons, beq_iff_eq, hap, ih]

/-- Removing one occurrence of `p ∈ l` reduces `(l.map f).sum` by `f p`. -/
private theorem sum_map_erase_add {l : List ℕ} {f : ℕ → ℕ} {p : ℕ} (hp : p ∈ l) :
    ((l.erase p).map f).sum + f p = (l.map f).sum := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons a xs ih =>
    by_cases hap : a = p
    · subst hap
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
      omega
    · have hpxs : p ∈ xs := (List.mem_cons.mp hp).resolve_left (Ne.symm hap)
      simp only [List.erase_cons, beq_iff_eq, hap, ↓reduceIte, List.map_cons, List.sum_cons]
      have hrec := ih hpxs
      omega

/-- Any element distinct from `l[i]` belongs to `l.eraseIdx i` iff it belongs to `l`. -/
private theorem mem_eraseIdx_iff_of_ne {l : List ℕ} {i : ℕ} (hi : i < l.length) {v : ℕ}
    (hne : v ≠ l[i]) :
    v ∈ l.eraseIdx i ↔ v ∈ l := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rw [List.getElem_eraseIdx]
    split_ifs <;> exact List.getElem_mem _
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hji : j ≠ i := fun h => hne (by subst h; rfl)
    by_cases hlt : j < i
    · have hj' : j < (l.eraseIdx i).length := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      have heq : (l.eraseIdx i)[j]'hj' = l[j] := by
        rw [List.getElem_eraseIdx]; simp only [hlt, ↓reduceDIte]
      rw [← heq]
      exact List.getElem_mem hj'
    · have hj' : j - 1 < (l.eraseIdx i).length := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      have hnotlt : ¬ j - 1 < i := by omega
      have hsucc : j - 1 + 1 = j := by omega
      have heq : (l.eraseIdx i)[j - 1]'hj' = l[j] := by
        rw [List.getElem_eraseIdx]; simp only [hnotlt, ↓reduceDIte, hsucc]
      rw [← heq]
      exact List.getElem_mem hj'

/-- Removing a terminal preserves the list of live non-terminals when `S.alive` is duplicate-free
and `i < S.terminals.length`. -/
private theorem nonterminals_removeTerminal {S : Algorithm.GLWState} {i : ℕ}
    (hnd : S.alive.Nodup) (hi : i < S.terminals.length) :
    (S.removeTerminal i).nonterminals = S.nonterminals := by
  have ht : S.terminals.getD i 0 = S.terminals[i] := List.getD_eq_getElem _ _ hi
  unfold Algorithm.GLWState.nonterminals Algorithm.GLWState.removeTerminal
  dsimp only
  rw [ht]
  have hcong :
      (S.alive.erase S.terminals[i]).filter (fun v => decide (v ∉ S.terminals.eraseIdx i)) =
        (S.alive.erase S.terminals[i]).filter (fun v => decide (v ∉ S.terminals)) := by
    refine List.filter_congr fun v hv => ?_
    have hne : v ≠ S.terminals[i] := (hnd.mem_erase_iff.mp hv).left
    simp only [mem_eraseIdx_iff_of_ne hi hne]
  rw [hcong]
  exact filter_erase_of_neg (by
    simp only [List.getElem_mem hi, not_true_eq_false, decide_false])

/-- `removeTerminal i` preserves `CapRel` when `S.alive` is duplicate-free and
`i < S.capacities.length = S.terminals.length`. -/
private theorem removeTerminal_capRel {S S' : Algorithm.GLWState} {i : ℕ}
    (hnd : S.alive.Nodup) (hlen : S.capacities.length = S.terminals.length)
    (hi : i < S.capacities.length) (hrel : CapRel S S') :
    CapRel (S.removeTerminal i) (S'.removeTerminal i) where
  adj_eq := by simp only [Algorithm.GLWState.removeTerminal, hrel.adj_eq, hrel.terminals_eq]
  alive_eq := by simp only [Algorithm.GLWState.removeTerminal, hrel.alive_eq, hrel.terminals_eq]
  terminals_eq := by simp only [Algorithm.GLWState.removeTerminal, hrel.terminals_eq]
  weights_eq := hrel.weights_eq
  part_eq := by simp only [Algorithm.GLWState.removeTerminal, hrel.part_eq, hrel.terminals_eq]
  capacities_length := by
    simp only [Algorithm.GLWState.removeTerminal, List.length_eraseIdx, hrel.capacities_length]
  cap_eq_or_gt j hj hj' := by
    have hW : liveWeight (S.removeTerminal i) = liveWeight S := by
      unfold liveWeight
      rw [nonterminals_removeTerminal hnd (hlen ▸ hi)]
      rfl
    rw [hW]
    have hj0 : j < (S.capacities.eraseIdx i).length := hj
    have hj0' : j < (S'.capacities.eraseIdx i).length := hj'
    have hl : (S.removeTerminal i).capacities[j]'hj = (S.capacities.eraseIdx i)[j]'hj0 := rfl
    have hr : (S'.removeTerminal i).capacities[j]'hj' = (S'.capacities.eraseIdx i)[j]'hj0' := rfl
    rw [hl, hr, List.getElem_eraseIdx, List.getElem_eraseIdx]
    split_ifs with hlt
    · exact hrel.cap_eq_or_gt j _ _
    · exact hrel.cap_eq_or_gt (j + 1) _ _

/-- Contracting a live non-terminal `p` into `t` drops `liveWeight` by `S.weights.getD p 0`. -/
private theorem liveWeight_contract_add {S : Algorithm.GLWState} {p t : ℕ}
    (hp : p ∈ S.nonterminals) :
    liveWeight (S.contract p t) + S.weights.getD p 0 = liveWeight S := by
  have hP : decide (p ∉ S.terminals) = true := (List.mem_filter.mp hp).right
  have hnt : (S.contract p t).nonterminals = S.nonterminals.erase p := by
    unfold Algorithm.GLWState.nonterminals Algorithm.GLWState.contract
    dsimp only
    exact filter_erase_of_pos hP
  unfold liveWeight
  rw [hnt]
  exact sum_map_erase_add hp

/-- `contract p t` preserves `CapRel` whenever `p ∈ S.nonterminals`. -/
private theorem contract_capRel {S S' : Algorithm.GLWState} {p t : ℕ}
    (hp : p ∈ S.nonterminals) (hrel : CapRel S S') :
    CapRel (S.contract p t) (S'.contract p t) where
  adj_eq := by simp only [Algorithm.GLWState.contract, hrel.adj_eq]
  alive_eq := by simp only [Algorithm.GLWState.contract, hrel.alive_eq]
  terminals_eq := hrel.terminals_eq
  weights_eq := hrel.weights_eq
  part_eq := by simp only [Algorithm.GLWState.contract, hrel.part_eq]
  capacities_length := by
    simp only [Algorithm.GLWState.contract, List.length_modify, hrel.capacities_length]
  cap_eq_or_gt i hi hi' := by
    have hW := liveWeight_contract_add (t := t) hp
    have hidx : S.terminals.idxOf t = S'.terminals.idxOf t :=
      congrArg (fun ts => ts.idxOf t) hrel.terminals_eq
    have hwp : S.weights.getD p 0 = S'.weights.getD p 0 :=
      congrArg (fun ws => ws.getD p 0) hrel.weights_eq
    have hi0 : i < S.capacities.length := by
      simpa only [Algorithm.GLWState.contract, List.length_modify] using hi
    have hi0' : i < S'.capacities.length := by
      simpa only [Algorithm.GLWState.contract, List.length_modify] using hi'
    have hl : (S.contract p t).capacities[i]'hi =
        if S.terminals.idxOf t = i then S.capacities[i]'hi0 - S.weights.getD p 0
        else S.capacities[i]'hi0 :=
      List.getElem_modify _ _ _ _ hi
    have hr : (S'.contract p t).capacities[i]'hi' =
        if S.terminals.idxOf t = i then S'.capacities[i]'hi0' - S.weights.getD p 0
        else S'.capacities[i]'hi0' := by
      rw [hidx, hwp]
      exact List.getElem_modify _ _ _ _ hi'
    rw [hl, hr]
    rcases hrel.cap_eq_or_gt i hi0 hi0' with heq | ⟨h1, h2⟩
    · split_ifs
      · exact Or.inl (congrArg (· - S.weights.getD p 0) heq)
      · exact Or.inl heq
    · split_ifs
      · right; omega
      · right; omega

/-- `removeSafeEdgeWith A M` preserves `OptCapRel` for any capacity-insensitive oracle `A`. -/
private theorem removeSafeEdgeWith_capRel {S S' : Algorithm.GLWState}
    {A : Algorithm.SplitAssignmentOracle} (hA : IsCapInsensitive A)
    (M : List (ℕ × ℕ)) (hrel : CapRel S S') :
    OptCapRel (S.removeSafeEdgeWith A M) (S'.removeSafeEdgeWith A M) := by
  unfold Algorithm.GLWState.removeSafeEdgeWith
  rw [← hrel.adj_eq]
  cases hsec : Algorithm.secondaryEdges S.adj M with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]; trivial
  | some E =>
    have hcrt : S.criticalityCost E = S'.criticalityCost E := by
      funext v t
      simp only [Algorithm.GLWState.criticalityCost, hrel.adj_eq, hrel.terminals_eq]
    have hAeq : A S (S.criticalityCost E) = A S' (S'.criticalityCost E) := by
      rw [← hcrt]; exact hA hrel (S.criticalityCost E)
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [← hAeq]
    cases hres : A S (S.criticalityCost E) with
    | none => simp only [Option.bind_none]; trivial
    | some α =>
      simp only [Option.bind_some]
      rw [← hrel.nonterminals_eq, ← hrel.terminals_eq]
      cases he : E.find? (fun e => S.nonterminals.all fun v => S.terminals.all fun t =>
          !(0 < MaxFlow.entry α v t && Algorithm.isCritical S.adj S.terminals e v t)) with
      | none => simp only [Option.bind_none]; trivial
      | some e =>
        simp only [Option.bind_some, OptCapRel]
        exact
          { adj_eq := rfl
            alive_eq := hrel.alive_eq
            terminals_eq := rfl
            weights_eq := hrel.weights_eq
            part_eq := hrel.part_eq
            capacities_length := hrel.capacities_length
            cap_eq_or_gt := hrel.cap_eq_or_gt }

/-- Filtering a zipped list by a predicate on the first component and projecting back gives the
filtered first list when the two lists have the same length. -/
private theorem zip_filter_map_fst :
    ∀ (ts caps : List ℕ) (P : ℕ → Bool),
      caps.length = ts.length →
      ((ts.zip caps).filter fun tc => P tc.1).map (·.1) = ts.filter P
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by
    simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hlen
  | _ :: _, [], _, hlen => by
    simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one] at hlen
  | t :: ts, c :: cs, P, hlen => by
    simp only [List.zip_cons_cons, List.filter_cons]
    cases P t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact zip_filter_map_fst ts cs P (Nat.succ.inj hlen)
    · simp only [↓reduceIte, List.map_cons, zip_filter_map_fst ts cs P (Nat.succ.inj hlen)]

/-- Filtering zipped terminal/capacity lists preserves length equality and pointwise `CapRel`
bounds on the retained capacities. -/
private theorem zip_filter_capRel {P : ℕ → Bool} {W : ℕ} :
    ∀ (ts caps caps' : List ℕ),
      caps.length = caps'.length →
      (∀ (i : ℕ) (hi : i < caps.length) (hi' : i < caps'.length),
        caps[i] = caps'[i] ∨ (W < caps[i] ∧ W < caps'[i])) →
      (((ts.zip caps).filter fun tc => P tc.1).map (·.2)).length =
          (((ts.zip caps').filter fun tc => P tc.1).map (·.2)).length ∧
        ∀ (j : ℕ) (hj : j < (((ts.zip caps).filter fun tc => P tc.1).map (·.2)).length)
          (hj' : j < (((ts.zip caps').filter fun tc => P tc.1).map (·.2)).length),
          (((ts.zip caps).filter fun tc => P tc.1).map (·.2))[j]'hj =
              (((ts.zip caps').filter fun tc => P tc.1).map (·.2))[j]'hj' ∨
            (W < (((ts.zip caps).filter fun tc => P tc.1).map (·.2))[j]'hj ∧
              W < (((ts.zip caps').filter fun tc => P tc.1).map (·.2))[j]'hj')
  | [], _, _, _, _ => ⟨rfl, fun _ hj _ => by simp only [List.zip_nil_left, List.filter_nil,
      List.map_nil, List.length_nil, Nat.not_lt_zero] at hj⟩
  | _ :: _, [], [], _, _ => ⟨rfl, fun _ hj _ => by simp only [List.zip_nil_right, List.filter_nil,
      List.map_nil, List.length_nil, Nat.not_lt_zero] at hj⟩
  | _ :: _, [], _ :: _, hlen, _ => by
    simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one] at hlen
  | _ :: _, _ :: _, [], hlen, _ => by
    simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hlen
  | t :: ts, c :: cs, c' :: cs', hlen, hcap => by
    have htail := zip_filter_capRel (P := P) (W := W) ts cs cs' (Nat.succ.inj hlen) fun i hi hi' =>
      by simpa only [List.getElem_cons_succ] using
        hcap (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
    by_cases hPt : P t = true
    · simp only [List.zip_cons_cons, List.filter_cons, hPt, ↓reduceIte, List.map_cons,
        List.length_cons]
      refine ⟨congrArg Nat.succ htail.left, fun j hj hj' => ?_⟩
      cases j with
      | zero =>
        simpa only [List.getElem_cons_zero] using
          hcap 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      | succ j =>
        exact htail.right j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')
    · have hPf : P t = false := Bool.eq_false_iff.mpr hPt
      simpa only [List.zip_cons_cons, List.filter_cons, hPf, Bool.false_eq_true, ↓reduceIte] using
        htail

/-- Filtering a list can only decrease the sum of a natural-valued function over its elements. -/
private theorem sum_map_filter_le {l : List ℕ} (P : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter P).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases P a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

/-- Live non-terminals after `roundAndRemoveWith` form a filtered sublist of `S.nonterminals`. -/
private theorem liveWeight_roundAndRemove_le {S : Algorithm.GLWState}
    (hlen : S.capacities.length = S.terminals.length) (D pts : List ℕ) (part' : List ℕ) :
    let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
    let R : Algorithm.GLWState :=
      { S with
        adj := Algorithm.deleteVertices S.adj (D ++ pts)
        alive := S.alive.filter (· ∉ D ++ pts)
        terminals := kept.map (·.1)
        capacities := kept.map (·.2)
        part := part' }
    liveWeight R ≤ liveWeight S := by
  intro kept R
  have hterm : kept.map (·.1) = S.terminals.filter (· ∉ D) :=
    zip_filter_map_fst S.terminals S.capacities (fun t => decide (t ∉ D)) hlen
  have hnt : R.nonterminals = S.nonterminals.filter (· ∉ D ++ pts) := by
    unfold Algorithm.GLWState.nonterminals
    dsimp only [R]
    simp only [hterm, List.filter_filter]
    refine List.filter_congr fun v _ => ?_
    by_cases hvD : v ∈ D
    · simp only [List.mem_append, hvD, true_or, not_true_eq_false, decide_false, Bool.false_and,
        Bool.and_false]
    · by_cases hvP : v ∈ pts
      · simp only [List.mem_append, hvP, or_true, not_true_eq_false, decide_false, Bool.false_and,
          Bool.and_false]
      · simp only [List.mem_append, hvD, hvP, or_self, not_false_eq_true, decide_true,
          Bool.true_and, Bool.and_true, List.mem_filter, and_true]
  unfold liveWeight
  rw [hnt]
  exact sum_map_filter_le (fun v => decide (v ∉ D ++ pts)) (fun v => S.weights.getD v 0)

/-- `hallDeficientSetWith M` depends only on `adj`, `alive`, and `terminals`. -/
private theorem hallDeficientSetWith_eq_of_capRel {S S' : Algorithm.GLWState}
    (M : Algorithm.MatchingOracle) (hrel : CapRel S S') :
    S.hallDeficientSetWith M = S'.hallDeficientSetWith M := by
  unfold Algorithm.GLWState.hallDeficientSetWith
  rw [hrel.adj_eq, hrel.nonterminals_eq, hrel.terminals_eq]

/-- `roundAndRemoveWith M` preserves `OptCapRel` when `S.capacities.length = S.terminals.length`.
-/
private theorem roundAndRemoveWith_capRel {S S' : Algorithm.GLWState}
    (M : Algorithm.MatchingOracle) (hlen : S.capacities.length = S.terminals.length)
    (hrel : CapRel S S') :
    OptCapRel (S.roundAndRemoveWith M) (S'.roundAndRemoveWith M) := by
  unfold Algorithm.GLWState.roundAndRemoveWith
  have hD := hallDeficientSetWith_eq_of_capRel M hrel
  have hnt := hrel.nonterminals_eq
  dsimp only
  rw [← hD, ← hnt, ← hrel.adj_eq]
  cases hM : M S.adj (S.nonterminals.filter fun p =>
      (S.adj.getD p []).any (· ∈ S.hallDeficientSetWith M))
      ((S.hallDeficientSetWith M).erase ((S.hallDeficientSetWith M).headD 0)) with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]; trivial
  | some matching =>
    simp only [Option.bind_eq_bind, Option.bind_some, OptCapRel]
    set D := S.hallDeficientSetWith M
    set pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
    set part' := matching.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2)
      (S.part.set (D.headD 0) (D.headD 0))
    have hWle := liveWeight_roundAndRemove_le hlen D pts part'
    have hzip := zip_filter_capRel (P := fun t => decide (t ∉ D)) (W := liveWeight S)
      S.terminals S.capacities S'.capacities hrel.capacities_length hrel.cap_eq_or_gt
    have hlen' : S'.capacities.length = S'.terminals.length := by
      rw [← hrel.capacities_length, ← hrel.terminals_eq]; exact hlen
    refine
      { adj_eq := rfl
        alive_eq := by rw [hrel.alive_eq]
        terminals_eq := by
          dsimp only
          rw [zip_filter_map_fst S.terminals S.capacities (fun t => decide (t ∉ D)) hlen,
            zip_filter_map_fst S'.terminals S'.capacities (fun t => decide (t ∉ D)) hlen',
            hrel.terminals_eq]
        weights_eq := hrel.weights_eq
        part_eq := by dsimp only [part']; rw [hrel.part_eq]
        capacities_length := by dsimp only; rw [← hrel.terminals_eq]; exact hzip.left
        cap_eq_or_gt := fun j hj hj' => ?_ }
    have hcap := hzip.right j hj (by rw [hrel.terminals_eq]; exact hj')
    rcases hcap with heq | ⟨h1, h2⟩
    · left
      simpa only [hrel.terminals_eq] using heq
    · right
      refine ⟨lt_of_le_of_lt hWle h1, ?_⟩
      simpa only [hrel.terminals_eq] using lt_of_le_of_lt hWle h2

/-- One step of `Algorithm.GLWState.stepWith M A` preserves `OptCapRel` for any matching oracle
`M` and any capacity-insensitive split-assignment oracle `A`. -/
theorem stepWith_capRel {S S' : Algorithm.GLWState}
    {M : Algorithm.MatchingOracle} {A : Algorithm.SplitAssignmentOracle}
    (hnd : S.alive.Nodup) (hlen : S.capacities.length = S.terminals.length)
    (hrel : CapRel S S') (hA : IsCapInsensitive A) :
    OptCapRel (S.stepWith M A) (S'.stepWith M A) := by
  unfold Algorithm.GLWState.stepWith
  rw [← hrel.alive_eq]
  split_ifs with hempty
  · exact hrel
  · have hzero := findIdx?_zero_eq hrel.capacities_length hrel.cap_eq_or_gt
    rw [← hzero]
    cases hidx : S.capacities.findIdx? (· = 0) with
    | some i =>
      have hi : i < S.capacities.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hidx).left
      exact removeTerminal_capRel hnd hlen hi hrel
    | none =>
      rw [← hrel.adj_eq, ← hrel.terminals_eq, ← hrel.nonterminals_eq]
      cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | some p =>
        have hp : p ∈ S.nonterminals := List.mem_of_find?_eq_some hleaf
        exact contract_capRel hp hrel
      | none =>
        cases hM : M S.adj S.nonterminals S.terminals with
        | some matching => exact removeSafeEdgeWith_capRel hA matching hrel
        | none => exact roundAndRemoveWith_capRel M hlen hrel

/-- Helper: `removeSafeEdgeWith` preserves `alive.Nodup` and `capacities.length = terminals.length`.
-/
private theorem removeSafeEdgeWith_preserves {S S₁ : Algorithm.GLWState}
    {A : Algorithm.SplitAssignmentOracle} {M : List (ℕ × ℕ)}
    (hnd : S.alive.Nodup) (hlen : S.capacities.length = S.terminals.length)
    (hstep : S.removeSafeEdgeWith A M = some S₁) :
    S₁.alive.Nodup ∧ S₁.capacities.length = S₁.terminals.length := by
  unfold Algorithm.GLWState.removeSafeEdgeWith at hstep
  cases hsec : Algorithm.secondaryEdges S.adj M with
  | none => simp only [hsec, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at hstep
  | some E =>
    simp only [hsec, Option.bind_eq_bind, Option.bind_some] at hstep
    cases hres : A S (S.criticalityCost E) with
    | none => simp only [hres, Option.bind_none, reduceCtorEq] at hstep
    | some α =>
      simp only [hres, Option.bind_some] at hstep
      cases he : E.find? (fun e => S.nonterminals.all fun v => S.terminals.all fun t =>
          !(0 < MaxFlow.entry α v t && Algorithm.isCritical S.adj S.terminals e v t)) with
      | none => simp only [he, Option.bind_none, reduceCtorEq] at hstep
      | some e =>
        simp only [he, Option.bind_some, Option.some.injEq] at hstep
        subst hstep
        exact ⟨hnd, hlen⟩

/-- Helper: `roundAndRemoveWith` preserves `alive.Nodup` and
`capacities.length = terminals.length`. -/
private theorem roundAndRemoveWith_preserves {S S₁ : Algorithm.GLWState}
    {M : Algorithm.MatchingOracle} (hnd : S.alive.Nodup)
    (hstep : S.roundAndRemoveWith M = some S₁) :
    S₁.alive.Nodup ∧ S₁.capacities.length = S₁.terminals.length := by
  unfold Algorithm.GLWState.roundAndRemoveWith at hstep
  dsimp only at hstep
  cases hM : M S.adj (S.nonterminals.filter fun p =>
      (S.adj.getD p []).any (· ∈ S.hallDeficientSetWith M))
      ((S.hallDeficientSetWith M).erase ((S.hallDeficientSetWith M).headD 0)) with
  | none => simp only [hM, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at hstep
  | some matching =>
    simp only [hM, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hstep
    subst hstep
    exact ⟨hnd.filter _, by simp only [List.length_map]⟩

/-- Every succeeding step of `Algorithm.GLWState.stepWith M A` preserves `S.alive.Nodup` and
`S.capacities.length = S.terminals.length`. -/
theorem stepWith_preserves_nodup_len {S S₁ : Algorithm.GLWState}
    {M : Algorithm.MatchingOracle} {A : Algorithm.SplitAssignmentOracle}
    (hnd : S.alive.Nodup) (hlen : S.capacities.length = S.terminals.length)
    (hstep : S.stepWith M A = some S₁) :
    S₁.alive.Nodup ∧ S₁.capacities.length = S₁.terminals.length := by
  unfold Algorithm.GLWState.stepWith at hstep
  split_ifs at hstep with hempty
  · cases hstep; exact ⟨hnd, hlen⟩
  · cases hidx : S.capacities.findIdx? (· = 0) with
    | some i =>
      rw [hidx] at hstep; cases hstep
      exact ⟨hnd.erase _, by simp only [Algorithm.GLWState.removeTerminal, List.length_eraseIdx,
        hlen]⟩
    | none =>
      rw [hidx] at hstep
      cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | some p =>
        rw [hleaf] at hstep; cases hstep
        exact ⟨hnd.erase _, by simp only [Algorithm.GLWState.contract, List.length_modify, hlen]⟩
      | none =>
        rw [hleaf] at hstep
        cases hM : M S.adj S.nonterminals S.terminals with
        | some matching =>
          rw [hM] at hstep
          exact removeSafeEdgeWith_preserves hnd hlen hstep
        | none =>
          rw [hM] at hstep
          exact roundAndRemoveWith_preserves hnd hstep

/-- Iterating `Option.bind · f` on `none` stays `none`. -/
private theorem iterate_bind_none {α : Type*} (f : α → Option α) :
    ∀ k : ℕ, (fun s : Option α => s.bind f)^[k] none = none
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, Option.bind_none]
    exact iterate_bind_none f k

/-- Iterating `Algorithm.GLWState.stepWith M A` preserves `OptCapRel` for every step count `k`. -/
theorem iterate_stepWith_capRel (M : Algorithm.MatchingOracle)
    {A : Algorithm.SplitAssignmentOracle} (hA : IsCapInsensitive A) :
    ∀ (k : ℕ) {S S' : Algorithm.GLWState},
      S.alive.Nodup → S.capacities.length = S.terminals.length → CapRel S S' →
      OptCapRel
        ((fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[k] (some S))
        ((fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[k] (some S'))
  | 0, _, _, _, _, hrel => hrel
  | k + 1, S, S', hnd, hlen, hrel => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Option.bind_some, Option.bind_some]
    have hstep := stepWith_capRel (M := M) hnd hlen hrel hA
    cases h1 : S.stepWith M A with
    | none =>
      rw [h1] at hstep
      cases h2 : S'.stepWith M A with
      | none =>
        rw [iterate_bind_none]
        trivial
      | some S₁' => rw [h2] at hstep; cases hstep
    | some S₁ =>
      rw [h1] at hstep
      cases h2 : S'.stepWith M A with
      | none => rw [h2] at hstep; cases hstep
      | some S₁' =>
        rw [h2] at hstep
        obtain ⟨hnd₁, hlen₁⟩ := stepWith_preserves_nodup_len hnd hlen h1
        exact iterate_stepWith_capRel M hA k hnd₁ hlen₁ hstep

/-! ## Equality of `Algorithm.glWeightedSolveWith` on `lowerCapacities I` and `I` -/

/-- Running `Algorithm.glWeightedPartitionWith M A` on `lowerCapacities I` returns the same
result as running it on `I`, for every valid instance `I`, every matching oracle `M`, and every
capacity-insensitive split-assignment oracle `A`. -/
theorem glWeightedPartitionWith_lowerCaps {I : WeightedInstance} (hval : I.IsValid)
    {M : Algorithm.MatchingOracle} {A : Algorithm.SplitAssignmentOracle}
    (hA : IsCapInsensitive A) :
    Algorithm.glWeightedPartitionWith M A (lowerCapacities I) =
      Algorithm.glWeightedPartitionWith M A I := by
  unfold Algorithm.glWeightedPartitionWith
  have hbud : Algorithm.glWeightedBudget (lowerCapacities I) = Algorithm.glWeightedBudget I := rfl
  rw [hbud]
  have hnd : (Algorithm.initialWState (lowerCapacities I)).alive.Nodup := List.nodup_range
  have hlen : (Algorithm.initialWState (lowerCapacities I)).capacities.length =
      (Algorithm.initialWState (lowerCapacities I)).terminals.length :=
    (lowerCapacities_isValid hval).data.capacities_length
  have hiter := iterate_stepWith_capRel M hA (Algorithm.glWeightedBudget I) hnd hlen
    (initialWState_capRel_lowerCapacities I)
  cases h1 : (fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[
      Algorithm.glWeightedBudget I] (some (Algorithm.initialWState (lowerCapacities I))) with
  | none =>
    rw [h1] at hiter
    cases h2 : (fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[
        Algorithm.glWeightedBudget I] (some (Algorithm.initialWState I)) with
    | none => rfl
    | some _ => rw [h2] at hiter; cases hiter
  | some S₁ =>
    rw [h1] at hiter
    cases h2 : (fun s : Option Algorithm.GLWState => s.bind fun st => st.stepWith M A)^[
        Algorithm.glWeightedBudget I] (some (Algorithm.initialWState I)) with
    | none => rw [h2] at hiter; cases hiter
    | some S₂ =>
      rw [h2] at hiter
      dsimp only [OptCapRel] at hiter
      dsimp only
      rw [hiter.alive_eq, hiter.part_eq]

/-- Running `Algorithm.glWeightedSolveWith M A` on `lowerCapacities I` returns the same output
list as running it on `I`, for every valid instance `I`, every matching oracle `M`, and every
capacity-insensitive split-assignment oracle `A`. -/
theorem glWeightedSolveWith_lowerCaps {I : WeightedInstance} (hval : I.IsValid)
    {M : Algorithm.MatchingOracle} {A : Algorithm.SplitAssignmentOracle}
    (hA : IsCapInsensitive A) :
    Algorithm.glWeightedSolveWith M A (lowerCapacities I) =
      Algorithm.glWeightedSolveWith M A I := by
  unfold Algorithm.glWeightedSolveWith
  rw [glWeightedPartitionWith_lowerCaps hval hA]

/-- Specialization of `glWeightedSolveWith_lowerCaps` to the word-RAM flow oracles
`flowMatchingOracle F` and `flowSplitAssignmentOracle F ess`. -/
theorem glWeightedSolveWith_flowOracles_lowerCaps (F : FlowOracle)
    (ess : List (List ℕ) → List ℕ → ℕ → List ℕ)
    {I : WeightedInstance} (hval : I.IsValid) :
    Algorithm.glWeightedSolveWith (flowMatchingOracle F) (flowSplitAssignmentOracle F ess)
        (lowerCapacities I) =
      Algorithm.glWeightedSolveWith (flowMatchingOracle F) (flowSplitAssignmentOracle F ess) I :=
  glWeightedSolveWith_lowerCaps hval (flowSplitAssignmentOracle_isCapInsensitive F ess)

/-- The output of `Algorithm.glWeightedSolveWith` with the word-RAM flow oracles on
`lowerCapacities I` satisfies `IsAlgorithm4Output I`. -/
theorem isAlgorithm4Output_of_lowerCaps (F : FlowOracle)
    {ess : List (List ℕ) → List ℕ → ℕ → List ℕ} (hess : IsEssentialListOracle ess)
    {I : WeightedInstance} (hval : I.IsValid) :
    IsAlgorithm4Output I
      (Algorithm.glWeightedSolveWith (flowMatchingOracle F) (flowSplitAssignmentOracle F ess)
        (lowerCapacities I)) :=
  ⟨flowMatchingOracle F, flowSplitAssignmentOracle F ess,
    flowMatchingOracle_isMatchingOracle F,
    flowSplitAssignmentOracle_isSplitAssignmentOracle F hess,
    glWeightedSolveWith_flowOracles_lowerCaps F ess hval⟩

/-- Non-vacuity witness showing `lowerCapacities` strictly lowers an oversized capacity (`100` to
`6 = W + 1`) on a valid positive-weight instance while preserving `CapRel` and validity. -/
private abbrev capSimWitness : WeightedInstance where
  adj := [[2, 3], [2, 3], [], []]
  terminals := [2, 3]
  capacities := [100, 3]
  weights := [2, 3, 0, 0]

example :
    capSimWitness.IsValid ∧ HasPositiveWeights capSimWitness ∧
      (lowerCapacities capSimWitness).capacities = [6, 3] ∧
      CapRel (Algorithm.initialWState (lowerCapacities capSimWitness))
        (Algorithm.initialWState capSimWitness) := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩, ?_, by decide,
    initialWState_capRel_lowerCapacities capSimWitness⟩
  intro v hv
  fin_cases v
  · decide
  · decide
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

end Papers.arxiv_2608_30945.RAM.Weighted

end
