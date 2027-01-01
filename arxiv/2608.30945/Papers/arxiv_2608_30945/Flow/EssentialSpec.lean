/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.Essential
public import Papers.arxiv_2608_30945.Basic.Graph
public import Papers.arxiv_2608_30945.Statement.Instance
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Flow.Augment
import Papers.arxiv_2608_30945.Flow.EdmondsKarp
import Papers.arxiv_2608_30945.Flow.EssentialCut
import Papers.arxiv_2608_30945.Flow.EssentialFlow
import Papers.arxiv_2608_30945.Flow.EssentialNetwork
import Papers.arxiv_2608_30945.Flow.EssentialSearch

/-!
# Correctness of `essentialTerminals`, `isEssential`, and `isCritical` (Proposition 3.2)

Combines the flow-network characterization (`Flow.EssentialCut`), reverse residual reachability
(`Flow.EssentialSearch`), Edmonds–Karp correctness (`Flow.EdmondsKarp`), and Lemma 3.1
(`Cuts.Essential`) to prove that `essentialTerminals`, `isEssential`, and `isCritical` of
`Algorithm/Essential.lean` decide essentiality and edge criticality faithfully.

## Main results

* `essentialTerminals_spec`: `t ∈ essentialTerminals adj ts v ↔ IsEssential G T t v` for every
  non-terminal `v` (Proposition 3.2).
* `isEssential_iff`: `isEssential adj ts t v = true ↔ IsEssential G T t v`.
* `length_deleteArc`, `graphOf_deleteArc`: `deleteArc` corresponds to `deleteEdge`.
* `isCritical_iff`: `isCritical adj ts (a, b) v t = true ↔ IsCritical G T a b v t`.

## References

* [EdmondsKarp1972] J. Edmonds, R. M. Karp, *Theoretical improvements in algorithmic efficiency
  for network flow problems*, J. ACM 19(2) (1972), 248–264.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open Cslib.Algorithms.Lean.MaxFlow MaxFlow

section EssentialTests

private theorem mem_terminalSetOf_iff_spec {n : ℕ} {ts : List ℕ} {x : Fin n} :
    x ∈ terminalSetOf n ts ↔ (x : ℕ) ∈ ts := by
  simp only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Proposition 3.2** (correctness of `essentialTerminals`): for a graph with valid vertex
indices and no outgoing edges from terminals, and a non-terminal `v`, `essentialTerminals adj ts v`
contains precisely the terminals essential for `v`. -/
theorem essentialTerminals_spec
    {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = [])
    (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : (v : ℕ) ∉ ts) :
    (t : ℕ) ∈ essentialTerminals adj ts v ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t v := by
  obtain ⟨f, hf, hres⟩ := MaxFlow.exists_isMaxFlow_maxFlowResidual
    (isSquare_essentialNetwork adj ts v)
    (essSrcNode_ne_essSinkNode (adj := adj) (ts := ts) (v := v))
  have hlen : (maxFlowResidual (essentialNetwork adj ts v) (2 * adj.length)
      (2 * adj.length + 1)).length = (essentialNetwork adj ts v).length :=
    MaxFlow.length_maxFlowResidual _ _ _
  have hreach : ∀ z : Fin (essentialNetwork adj ts v).length,
      (reachesSink adj ts v).getD z false = true ↔ z ∈ residualReachSet f := fun z => by
    unfold reachesSink
    rw [search_transpose_residual_iff (s := essSrcNode adj ts v) (t := essSinkNode adj ts v)
      rfl hlen hres z, mem_residualReachSet]
  have hcut := proposition_3_2_cut_eq_tightestMinCut hadj hterm hts_lt hv rfl rfl hf
  have hv_nt : v ∉ terminalSetOf adj.length ts := fun h => hv (mem_terminalSetOf_iff_spec.mp h)
  unfold essentialTerminals
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  have hout : (reachesSink adj ts v).getD (2 * (t : ℕ) + 1) false = true ↔
      essOutNode adj ts v t ∈ residualReachSet f := hreach (essOutNode adj ts v t)
  have hin : (reachesSink adj ts v).getD (2 * (t : ℕ)) false = true ↔
      essInNode adj ts v t ∈ residualReachSet f := hreach (essInNode adj ts v t)
  rw [hout, hin]
  constructor
  · rintro ⟨ht_mem, hout_r, hin_nr⟩
    have htT : t ∈ terminalSetOf adj.length ts := mem_terminalSetOf_iff_spec.mpr ht_mem
    have htS : t ∈ (tightestMinCut (graphOf adj) (terminalSetOf adj.length ts) v).S := by
      rw [← hcut, mem_prop32Cut_S]
      exact ⟨hin_nr, hout_r⟩
    exact (lemma_3_1 (graphOf adj) (terminalSetOf adj.length ts) hv_nt htT).mpr htS
  · intro hess
    have htS : t ∈ (tightestMinCut (graphOf adj) (terminalSetOf adj.length ts) v).S :=
      (lemma_3_1 (graphOf adj) (terminalSetOf adj.length ts) hv_nt hess.mem).mp hess
    rw [← hcut, mem_prop32Cut_S] at htS
    exact ⟨mem_terminalSetOf_iff_spec.mp hess.mem, htS.right, htS.left⟩

/-- Correctness of `isEssential` (Proposition 3.2): `isEssential adj ts t v = true` if and only if
`t` is essential for `v` in `graphOf adj`. -/
theorem isEssential_iff
    {adj : List (List ℕ)} {ts : List ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = [])
    (hts_lt : ∀ u ∈ ts, u < adj.length)
    (t v : Fin adj.length) :
    isEssential adj ts t v = true ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t v := by
  unfold isEssential
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  by_cases hv : (v : ℕ) ∈ ts
  · have hvT : v ∈ terminalSetOf adj.length ts := mem_terminalSetOf_iff_spec.mpr hv
    constructor
    · rintro ⟨h, _⟩
      exact absurd hv h
    · intro hess
      exact absurd hvT hess.not_mem
  · simp only [hv, not_false_eq_true, true_and]
    exact essentialTerminals_spec hadj hterm hts_lt hv

end EssentialTests

section DeleteArcAndCritical

private theorem getD_eq_getElem_spec {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `deleteArc` preserves the number of vertices. -/
theorem length_deleteArc (adj : List (List ℕ)) (a b : ℕ) :
    (deleteArc adj a b).length = adj.length :=
  List.length_modify _ _ _

/-- `deleteArc` preserves the bound that all out-neighbours are `< adj.length`. -/
theorem deleteArc_lt {adj : List (List ℕ)}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length) (a b : ℕ) :
    ∀ row ∈ deleteArc adj a b, ∀ u ∈ row, u < (deleteArc adj a b).length := by
  rw [length_deleteArc]
  intro row hrow u hu
  rw [deleteArc, List.mem_iff_getElem] at hrow
  obtain ⟨k, hk, rfl⟩ := hrow
  have hk' : k < adj.length := List.length_modify _ adj a ▸ hk
  rw [List.getElem_modify] at hu
  split_ifs at hu
  · exact hadj adj[k] (List.getElem_mem hk') u (List.mem_filter.mp hu).left
  · exact hadj adj[k] (List.getElem_mem hk') u hu

/-- `deleteArc` preserves the property that terminals have no outgoing edges. -/
theorem deleteArc_term_no_out {adj : List (List ℕ)} {ts : List ℕ}
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (a b : ℕ) :
    ∀ u ∈ ts, (deleteArc adj a b).getD u [] = [] := by
  intro u hu
  have h0 : adj.getD u [] = [] := hterm u hu
  by_cases hult : u < adj.length
  · have hult' : u < (adj.modify a fun row => row.filter (· ≠ b)).length := by
      rw [List.length_modify]; exact hult
    dsimp only [deleteArc]
    rw [getD_eq_getElem_spec _ _ _ hult', List.getElem_modify]
    rw [getD_eq_getElem_spec _ _ _ hult] at h0
    split_ifs
    · rw [h0]; rfl
    · exact h0
  · have hge : (deleteArc adj a b).length ≤ u := by
      rw [length_deleteArc]; exact Nat.le_of_not_lt hult
    simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]

/-- Deleting arc `(a, b)` from `adj` gives `deleteEdge (graphOf adj) a b` (up to `Fin.cast`). -/
theorem graphOf_deleteArc (adj : List (List ℕ)) (a b : Fin adj.length)
    (u w : Fin (deleteArc adj a b).length) :
    (graphOf (deleteArc adj a b)).Adj u w ↔
      (deleteEdge (graphOf adj) a b).Adj (u.cast (length_deleteArc adj a b))
        (w.cast (length_deleteArc adj a b)) := by
  have hu_lt : (u : ℕ) < adj.length := Nat.lt_of_lt_of_eq u.isLt (length_deleteArc adj a b)
  have hget : (deleteArc adj a b).getD u [] =
      if (u : ℕ) = (a : ℕ) then (adj.getD u []).filter (· ≠ (b : ℕ)) else adj.getD u [] := by
    have hu_mod : (u : ℕ) < (adj.modify a fun row => row.filter (· ≠ (b : ℕ))).length := by
      rw [List.length_modify]; exact hu_lt
    dsimp only [deleteArc]
    rw [getD_eq_getElem_spec _ _ _ hu_mod, List.getElem_modify, getD_eq_getElem_spec _ _ _ hu_lt]
    by_cases hua : (u : ℕ) = (a : ℕ)
    · simp only [hua, ↓reduceIte]
    · have hau : (a : ℕ) ≠ (u : ℕ) := fun h => hua h.symm
      simp only [hua, hau, ↓reduceIte]
  dsimp only [graphOf, deleteEdge]
  rw [hget]
  by_cases hua : (u : ℕ) = (a : ℕ)
  · have hcast : u.cast (length_deleteArc adj a b) = a := Fin.ext hua
    simp only [hua, ↓reduceIte, List.mem_filter, decide_eq_true_eq, Fin.val_cast, hcast, true_and]
    constructor
    · rintro ⟨hw, hwb⟩
      exact ⟨hw, fun h => hwb (congrArg Fin.val h)⟩
    · rintro ⟨hw, hwb⟩
      exact ⟨hw, fun h => hwb (Fin.ext h)⟩
  · have hcast : u.cast (length_deleteArc adj a b) ≠ a := fun h => hua (congrArg Fin.val h)
    simp only [hua, ↓reduceIte, Fin.val_cast, hcast, false_and, not_false_eq_true, and_true]

private theorem isChain_map_equiv {V W : Type*} {G : Digraph V} {H : Digraph W} (e : V ≃ W)
    (hAdj : ∀ u w, G.Adj u w ↔ H.Adj (e u) (e w)) :
    ∀ {p : List V}, p.IsChain G.Adj → (p.map e).IsChain H.Adj
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | x :: y :: rest, hc => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    exact List.isChain_cons_cons.mpr ⟨(hAdj x y).mp hxy, isChain_map_equiv e hAdj hc'⟩

private theorem isTerminalPath_map_equiv {V W : Type*} {G : Digraph V} {H : Digraph W} (e : V ≃ W)
    (hAdj : ∀ u w, G.Adj u w ↔ H.Adj (e u) (e w)) {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) :
    IsTerminalPath H (T.map e.toEmbedding) (e v) (e t) (p.map e) := by
  obtain ⟨ht, ⟨hnd, hhead, hlast, hchain⟩, hdrop⟩ := hp
  refine ⟨Finset.mem_map_of_mem _ ht,
    ⟨hnd.map e.injective, ?_, ?_, isChain_map_equiv e hAdj hchain⟩, ?_⟩
  · rw [List.head?_map, hhead]; rfl
  · rw [List.getLast?_map, hlast]; rfl
  · intro y hy
    rw [← List.map_dropLast, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    exact hdrop x hx (e.injective hze ▸ hz)

private theorem isDisjointTerminalPaths_map_equiv {V W : Type*} {G : Digraph V} {H : Digraph W}
    (e : V ≃ W) (hAdj : ∀ u w, G.Adj u w ↔ H.Adj (e u) (e w)) {T : Finset V} {v : V} {r : ℕ}
    {P : Fin r → List V} (hP : IsDisjointTerminalPaths G T v P) :
    IsDisjointTerminalPaths H (T.map e.toEmbedding) (e v) (fun i => (P i).map e) where
  isTerminalPath i := by
    obtain ⟨t, ht⟩ := hP.isTerminalPath i
    exact ⟨e t, isTerminalPath_map_equiv e hAdj ht⟩
  ends_ne i j hij hlast := by
    rw [List.getLast?_map, List.getLast?_map] at hlast
    exact hP.ends_ne hij (Option.map_injective e.injective hlast)
  eq_of_mem i j hij y hyi hyj := by
    rw [List.mem_map] at hyi hyj
    obtain ⟨xi, hxi, rfl⟩ := hyi
    obtain ⟨xj, hxj, hxy⟩ := hyj
    exact congrArg e (hP.eq_of_mem hij xi hxi (e.injective hxy.symm ▸ hxj))

private theorem terminalConnectivity_congr {V W : Type*} {G : Digraph V} {H : Digraph W}
    (e : V ≃ W) (hAdj : ∀ u w, G.Adj u w ↔ H.Adj (e u) (e w)) (T : Finset V) (v : V) :
    terminalConnectivity G T v = terminalConnectivity H (T.map e.toEmbedding) (e v) := by
  have hset :
      {r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P} =
      {r | ∃ Q : Fin r → List W, IsDisjointTerminalPaths H (T.map e.toEmbedding) (e v) Q} := by
    ext r
    constructor
    · rintro ⟨P, hP⟩
      exact ⟨fun i => (P i).map e, isDisjointTerminalPaths_map_equiv e hAdj hP⟩
    · rintro ⟨Q, hQ⟩
      have hAdj' : ∀ u w, H.Adj u w ↔ G.Adj (e.symm u) (e.symm w) := fun u w => by
        rw [hAdj (e.symm u) (e.symm w), e.apply_symm_apply, e.apply_symm_apply]
      have hT : (T.map e.toEmbedding).map e.symm.toEmbedding = T := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
          rw [e.symm_apply_apply] at hzx
          exact hzx ▸ hz
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      have hQ' := isDisjointTerminalPaths_map_equiv e.symm hAdj' hQ
      rw [hT, e.symm_apply_apply] at hQ'
      exact ⟨fun i => (Q i).map e.symm, hQ'⟩
  unfold terminalConnectivity
  rw [hset]

private theorem isEssential_congr {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : Digraph V} {H : Digraph W} (e : V ≃ W)
    (hAdj : ∀ u w, G.Adj u w ↔ H.Adj (e u) (e w)) (T : Finset V) (t v : V) :
    IsEssential G T t v ↔ IsEssential H (T.map e.toEmbedding) (e t) (e v) := by
  have hAdj_rem : ∀ u w, (removeVertex G t).Adj u w ↔ (removeVertex H (e t)).Adj (e u) (e w) :=
    fun u w => by
      dsimp only [removeVertex]
      rw [hAdj u w, e.injective.ne_iff, e.injective.ne_iff]
  have herase : (T.erase t).map e.toEmbedding = (T.map e.toEmbedding).erase (e t) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hxt, hxT⟩, rfl⟩
      exact ⟨e.injective.ne hxt, x, hxT, rfl⟩
    · rintro ⟨hyt, x, hxT, rfl⟩
      exact ⟨x, ⟨fun h => hyt (congrArg e h), hxT⟩, rfl⟩
  have hc1 := terminalConnectivity_congr e hAdj T v
  have hc2 := terminalConnectivity_congr e hAdj_rem (T.erase t) v
  rw [herase] at hc2
  have hmem_v : v ∈ T ↔ e v ∈ T.map e.toEmbedding := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right]
  have hmem_t : t ∈ T ↔ e t ∈ T.map e.toEmbedding := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right]
  constructor
  · intro h
    refine ⟨fun hm => h.not_mem (hmem_v.mpr hm), hmem_t.mp h.mem, ?_⟩
    rw [← hc1, ← hc2]
    exact h.connectivity_eq
  · intro h
    refine ⟨fun hm => h.not_mem (hmem_v.mp hm), hmem_t.mpr h.mem, ?_⟩
    rw [hc1, hc2]
    exact h.connectivity_eq

private theorem terminalSetOf_map_finCongr {m n : ℕ} (h : m = n) (ts : List ℕ) :
    (terminalSetOf m ts).map (finCongr h).toEmbedding = terminalSetOf n ts := by
  ext x
  simp only [Finset.mem_map, terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x.cast h.symm, hx, Fin.ext rfl⟩

/-- Essentiality in `deleteArc adj a b` is equivalent to essentiality in
`deleteEdge (graphOf adj) a b`. -/
theorem isEssential_deleteArc_iff (adj : List (List ℕ)) (ts : List ℕ)
    (a b t v : Fin adj.length) :
    IsEssential (graphOf (deleteArc adj a b))
        (terminalSetOf (deleteArc adj a b).length ts)
        (t.cast (length_deleteArc adj a b).symm)
        (v.cast (length_deleteArc adj a b).symm) ↔
      IsEssential (deleteEdge (graphOf adj) a b) (terminalSetOf adj.length ts) t v := by
  have hlen := length_deleteArc adj a b
  have h := isEssential_congr (finCongr hlen)
    (fun u w => graphOf_deleteArc adj a b u w)
    (terminalSetOf (deleteArc adj a b).length ts)
    (t.cast hlen.symm) (v.cast hlen.symm)
  rw [terminalSetOf_map_finCongr hlen ts] at h
  have ht_cast : finCongr hlen (t.cast hlen.symm) = t := Fin.ext rfl
  have hv_cast : finCongr hlen (v.cast hlen.symm) = v := Fin.ext rfl
  rw [ht_cast, hv_cast] at h
  exact h

/-- Correctness of `isCritical` (Section 4.1, Proposition 3.2): `isCritical adj ts (a, b) v t`
returns `true` if and only if `(a, b)` is critical for assigning `v` to `t` in `graphOf adj`. -/
theorem isCritical_iff
    {adj : List (List ℕ)} {ts : List ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = [])
    (hts_lt : ∀ u ∈ ts, u < adj.length)
    (a b v t : Fin adj.length) :
    isCritical adj ts (a, b) v t = true ↔
      IsCritical (graphOf adj) (terminalSetOf adj.length ts) a b v t := by
  unfold isCritical IsCritical
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  have h1 := isEssential_iff hadj hterm hts_lt t v
  have hts_lt' : ∀ u ∈ ts, u < (deleteArc adj a b).length := by
    rw [length_deleteArc]; exact hts_lt
  have h2 := isEssential_iff (deleteArc_lt hadj a b) (deleteArc_term_no_out hterm a b) hts_lt'
    (t.cast (length_deleteArc adj a b).symm) (v.cast (length_deleteArc adj a b).symm)
  dsimp only [Fin.val_cast] at h2
  rw [h1, h2, isEssential_deleteArc_iff adj ts a b t v]

end DeleteArcAndCritical

section NonVacuity

/-- Non-vacuity witness for `essentialTerminals_spec`, `isEssential_iff`, and `isCritical_iff` on
a 3-vertex graph `0 → 1`, `0 → 2` with terminals `[1, 2]`: all hypotheses hold simultaneously. -/
example :
    let adj : List (List ℕ) := [[1, 2], [], []]
    let ts : List ℕ := [1, 2]
    (∀ row ∈ adj, ∀ u ∈ row, u < adj.length) ∧
      (∀ u ∈ ts, adj.getD u [] = []) ∧
      (∀ u ∈ ts, u < adj.length) ∧
      ts.Nodup ∧
      (0 ∉ ts) := by
  decide

end NonVacuity

end Papers.arxiv_2608_30945.Algorithm

end
