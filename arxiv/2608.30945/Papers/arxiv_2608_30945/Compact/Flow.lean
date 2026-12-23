/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.Compact
public import Papers.arxiv_2608_30945.Bridge.Normalize
public import Papers.arxiv_2608_30945.Statement.Instance
public import Papers.arxiv_2608_30945.Statement.Relaxed
import CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Papers.arxiv_2608_30945.Bridge.Output
import Papers.arxiv_2608_30945.Compact.Network
import Papers.arxiv_2608_30945.Flow.EdmondsKarp

/-!
# Correctness of `isCompactConnected` (first half of Lemma A.12)

Proves the first half of the proof of Lemma A.12 (Appendix A): for a normalized
graph `adj`, a duplicate-free terminal list `ts` of length `k`, a non-terminal `v`, and a terminal
`t`, `Algorithm.isCompactConnected adj ts v t = true` if and only if
`IsCompactConnected (graphOf adj) (terminalSetOf adj.length ts) t v`.

* Compact paths to flow: a compact-connection family of `k` internally vertex-disjoint terminal
  paths (including the convention that a pre-terminal of `t` uses `k` copies of `[v, t]`) lifts to
  an integral `s_in`–`s_out` flow of value `k` in `H_{v,t}` (`compactNetwork adj ts v t`).
* Flow to compact paths: any integral flow of value `k` in `H_{v,t}` decomposes via
  `Network.Flow.exists_flowPaths` (discarding cycles) into `k` simple `s_in`–`s_out` paths whose
  projections to `G` are internally vertex-disjoint terminal paths with at most one ending at each
  terminal `t' ≠ t`.

## Main results

* `isCompactConnected_iff`: correctness of `Algorithm.isCompactConnected` on normalized graphs.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Cslib.Algorithms.Lean.MaxFlow MaxFlow Algorithm Compact

section Capacities

variable {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length}

private theorem entry_src_in_v :
    entry (compactNetwork adj ts v t) (cmpSrcNode adj ts v t) (cmpInNode adj ts v t v) =
      ts.length := by
  dsimp only [cmpSrcNode, cmpInNode]
  rw [entry_compactNetwork_src adj ts v t (by omega)]
  simp only [↓reduceIte]

private theorem entry_in_out_self (x : Fin adj.length) :
    entry (compactNetwork adj ts v t) (cmpInNode adj ts v t x) (cmpOutNode adj ts v t x) =
      if x = v ∨ x = t then ts.length else 1 := by
  dsimp only [cmpInNode, cmpOutNode]
  rw [entry_compactNetwork_in adj ts v t x.isLt (by omega)]
  simp only [↓reduceIte]
  by_cases h : x = v ∨ x = t
  · have hval : (x : ℕ) = (v : ℕ) ∨ (x : ℕ) = (t : ℕ) := by
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    simp only [h, hval, ↓reduceIte]
  · have hval : ¬((x : ℕ) = (v : ℕ) ∨ (x : ℕ) = (t : ℕ)) := by
      intro hvt
      rcases hvt with hv | ht
      · exact h (.inl (Fin.ext hv))
      · exact h (.inr (Fin.ext ht))
    simp only [h, hval, ↓reduceIte]

private theorem k_le_entry_out_in {x y : Fin adj.length} (hxy : (graphOf adj).Adj x y) :
    ts.length ≤
      entry (compactNetwork adj ts v t) (cmpOutNode adj ts v t x) (cmpInNode adj ts v t y) := by
  dsimp only [cmpOutNode, cmpInNode]
  rw [entry_compactNetwork_out_in adj ts v t x.isLt y.isLt]
  have hpos : 1 ≤ (adj.getD x []).count (y : ℕ) := List.count_pos_iff.mpr hxy
  exact Nat.le_mul_of_pos_left _ hpos

private theorem k_le_entry_out_sink {u : Fin adj.length} (hu : u ∈ terminalSetOf adj.length ts) :
    ts.length ≤
      entry (compactNetwork adj ts v t) (cmpOutNode adj ts v t u) (cmpSinkNode adj ts v t) := by
  dsimp only [cmpOutNode, cmpSinkNode]
  rw [entry_compactNetwork_out_sink adj ts v t u.isLt]
  have hpos : 1 ≤ ts.count (u : ℕ) := List.count_pos_iff.mpr (mem_terminalSetOf.mp hu)
  exact Nat.le_mul_of_pos_left _ hpos

private theorem pos_entry_from_src {w : Fin (compactNetwork adj ts v t).length}
    (h : 0 < entry (compactNetwork adj ts v t) (cmpSrcNode adj ts v t) w) :
    w = cmpInNode adj ts v t v := by
  have hw : w.val < 2 * adj.length + 2 := length_compactNetwork adj ts v t ▸ w.isLt
  dsimp only [cmpSrcNode] at h
  rw [entry_compactNetwork_src adj ts v t hw] at h
  by_cases heq : w.val = 2 * v.val
  · exact Fin.ext heq
  · simp only [heq, ↓reduceIte] at h
    exact absurd h (Nat.lt_irrefl 0)

private theorem pos_entry_from_in {x : Fin adj.length}
    {w : Fin (compactNetwork adj ts v t).length}
    (h : 0 < entry (compactNetwork adj ts v t) (cmpInNode adj ts v t x) w) :
    w = cmpOutNode adj ts v t x := by
  have hw : w.val < 2 * adj.length + 2 := length_compactNetwork adj ts v t ▸ w.isLt
  dsimp only [cmpInNode] at h
  rw [entry_compactNetwork_in adj ts v t x.isLt hw] at h
  by_cases heq : w.val = 2 * x.val + 1
  · exact Fin.ext heq
  · simp only [heq, ↓reduceIte] at h
    exact absurd h (Nat.lt_irrefl 0)

private theorem not_pos_entry_from_sink (hts : ∀ u ∈ ts, u < adj.length)
    (w : Fin (compactNetwork adj ts v t).length) :
    ¬(0 < entry (compactNetwork adj ts v t) (cmpSinkNode adj ts v t) w) := by
  dsimp only [cmpSinkNode]
  rw [entry_compactNetwork_from_sink adj hts]
  exact Nat.lt_irrefl 0

private theorem pos_entry_from_out (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) {x : Fin adj.length}
    {w : Fin (compactNetwork adj ts v t).length}
    (h : 0 < entry (compactNetwork adj ts v t) (cmpOutNode adj ts v t x) w) :
    (x ∈ terminalSetOf adj.length ts ∧ w = cmpSinkNode adj ts v t) ∨
      (x ∉ terminalSetOf adj.length ts ∧
        ∃ y : Fin adj.length, w = cmpInNode adj ts v t y ∧ (graphOf adj).Adj x y) := by
  rcases cmpNode_cases w with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · dsimp only [cmpOutNode, cmpSrcNode] at h
    rw [entry_compactNetwork_into_src hadj ts v.isLt] at h
    exact absurd h (Nat.lt_irrefl 0)
  · dsimp only [cmpOutNode, cmpSinkNode] at h
    rw [entry_compactNetwork_out_sink adj ts v t x.isLt] at h
    have hcnt : 0 < ts.count (x : ℕ) := Nat.pos_of_mul_pos_right h
    exact .inl ⟨mem_terminalSetOf.mpr (List.count_pos_iff.mp hcnt), rfl⟩
  · dsimp only [cmpOutNode, cmpInNode] at h
    rw [entry_compactNetwork_out_in adj ts v t x.isLt y.isLt] at h
    have hcnt : 0 < (adj.getD x []).count (y : ℕ) := Nat.pos_of_mul_pos_right h
    have hmem : (y : ℕ) ∈ adj.getD x [] := List.count_pos_iff.mp hcnt
    have hx_nt : x ∉ terminalSetOf adj.length ts := by
      intro hxT
      rw [hterm x (mem_terminalSetOf.mp hxT)] at hmem
      simp only [List.not_mem_nil] at hmem
    exact .inr ⟨hx_nt, y, rfl, hmem⟩
  · dsimp only [cmpOutNode] at h
    rw [entry_compactNetwork_out_out adj ts v t x.isLt y.isLt] at h
    exact absurd h (Nat.lt_irrefl 0)

/-- Any feasible flow in `compactNetwork adj ts v t` has value at most `ts.length`, bounded by the
capacity of the sole source arc `(s_in, v_in)`. -/
private theorem flow_value_le_k (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (f : (MaxFlow.network (compactNetwork adj ts v t)
      (cmpSrcNode adj ts v t) (cmpSinkNode adj ts v t)).Flow) :
    f.value ≤ (ts.length : ℤ) := by
  unfold Network.Flow.value Network.Flow.netOut
  dsimp only [MaxFlow.network]
  have hin : (∑ u : Fin (compactNetwork adj ts v t).length,
      (f u (cmpSrcNode adj ts v t) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hle : f u (cmpSrcNode adj ts v t) ≤
        entry (compactNetwork adj ts v t) u (cmpSrcNode adj ts v t) := f.le_cap _ _
    have h0 : entry (compactNetwork adj ts v t) u (cmpSrcNode adj ts v t) = 0 :=
      entry_compactNetwork_into_src hadj ts v.isLt t u
    have : f u (cmpSrcNode adj ts v t) = 0 := by omega
    rw [this, Nat.cast_zero]
  have hout : (∑ w : Fin (compactNetwork adj ts v t).length,
      (f (cmpSrcNode adj ts v t) w : ℤ)) =
      (f (cmpSrcNode adj ts v t) (cmpInNode adj ts v t v) : ℤ) := by
    refine Finset.sum_eq_single (cmpInNode adj ts v t v) ?_ fun h =>
      absurd (Finset.mem_univ _) h
    intro w _ hne
    have hle : f (cmpSrcNode adj ts v t) w ≤
        entry (compactNetwork adj ts v t) (cmpSrcNode adj ts v t) w := f.le_cap _ _
    have h0 : entry (compactNetwork adj ts v t) (cmpSrcNode adj ts v t) w = 0 := by
      by_contra hnz
      exact hne (pos_entry_from_src (Nat.pos_of_ne_zero hnz))
    have : f (cmpSrcNode adj ts v t) w = 0 := by omega
    rw [this, Nat.cast_zero]
  have hcap : f (cmpSrcNode adj ts v t) (cmpInNode adj ts v t v) ≤ ts.length := by
    have hle : f (cmpSrcNode adj ts v t) (cmpInNode adj ts v t v) ≤
        entry (compactNetwork adj ts v t) (cmpSrcNode adj ts v t) (cmpInNode adj ts v t v) :=
      f.le_cap _ _
    rwa [entry_src_in_v] at hle
  rw [hin, sub_zero, hout]
  exact Int.ofNat_le.mpr hcap

end Capacities

section PathsToFlow

variable {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length}

/-- Expand a vertex list `[x₀, x₁, …]` into `[x₀_in, x₀_out, x₁_in, x₁_out, …]`. -/
private def liftCmpVerts (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) :
    List (Fin adj.length) → List (Fin (compactNetwork adj ts v t).length)
  | [] => []
  | x :: rest => cmpInNode adj ts v t x :: cmpOutNode adj ts v t x :: liftCmpVerts adj ts v t rest

/-- Lift a terminal path `p` in `G` to a path `s_in :: liftCmpVerts p ++ [s_out]` in `H_{v,t}`. -/
private def liftCmpPath (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ)
    (p : List (Fin adj.length)) : List (Fin (compactNetwork adj ts v t).length) :=
  cmpSrcNode adj ts v t :: (liftCmpVerts adj ts v t p ++ [cmpSinkNode adj ts v t])

private theorem mem_liftCmpVerts {l : List (Fin adj.length)}
    {z : Fin (compactNetwork adj ts v t).length} (hz : z ∈ liftCmpVerts adj ts v t l) :
    ∃ x ∈ l, z = cmpInNode adj ts v t x ∨ z = cmpOutNode adj ts v t x := by
  induction l with
  | nil => simp only [liftCmpVerts, List.not_mem_nil] at hz
  | cons a rest ih =>
    simp only [liftCmpVerts, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz'
    · exact ⟨a, List.mem_cons_self, .inl rfl⟩
    · exact ⟨a, List.mem_cons_self, .inr rfl⟩
    · obtain ⟨x, hx, hxz⟩ := ih hz'
      exact ⟨x, List.mem_cons_of_mem a hx, hxz⟩

private theorem nodup_liftCmpVerts {l : List (Fin adj.length)} (hnd : l.Nodup) :
    (liftCmpVerts adj ts v t l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨ha_nm, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [liftCmpVerts, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨cmpInNode_ne_cmpOutNode a a, fun h => ?_⟩, fun h => ?_, ih hnd'⟩
    · obtain ⟨x, hx, heq | heq⟩ := mem_liftCmpVerts h
      · exact ha_nm (cmpInNode_injective heq ▸ hx)
      · exact cmpInNode_ne_cmpOutNode a x heq
    · obtain ⟨x, hx, heq | heq⟩ := mem_liftCmpVerts h
      · exact cmpInNode_ne_cmpOutNode x a heq.symm
      · exact ha_nm (cmpOutNode_injective heq ▸ hx)

private theorem nodup_liftCmpPath {p : List (Fin adj.length)} (hnd : p.Nodup) :
    (liftCmpPath adj ts v t p).Nodup := by
  unfold liftCmpPath
  refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨nodup_liftCmpVerts hnd,
    List.nodup_singleton _, fun z hz w hw heq => ?_⟩⟩
  · rw [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨x, _, heq | heq⟩ := mem_liftCmpVerts h
      · exact cmpInNode_ne_cmpSrcNode x heq.symm
      · exact cmpOutNode_ne_cmpSrcNode x heq.symm
    · exact cmpSrcNode_ne_cmpSinkNode h
  · rw [List.mem_singleton] at hw
    subst hw
    subst heq
    obtain ⟨x, _, heq | heq⟩ := mem_liftCmpVerts hz
    · exact cmpInNode_ne_cmpSinkNode x heq.symm
    · exact cmpOutNode_ne_cmpSinkNode x heq.symm

/-- If the split arc `(x_in, x_out)` appears in `liftCmpVerts l ++ [s_out]`, then `x ∈ l`. -/
private theorem mem_of_split_arc_mem_liftCmpVerts {l : List (Fin adj.length)} {x : Fin adj.length}
    (h : (cmpInNode adj ts v t x, cmpOutNode adj ts v t x) ∈
      pathArcs (liftCmpVerts adj ts v t l ++ [cmpSinkNode adj ts v t])) :
    x ∈ l := by
  induction l with
  | nil =>
    simp only [liftCmpVerts, List.nil_append, pathArcs_singleton, List.not_mem_nil] at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [liftCmpVerts, List.cons_append, List.nil_append, pathArcs_cons_cons,
        pathArcs_singleton, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (cmpInNode_injective h1).symm ▸ List.mem_cons_self
      · exact absurd h1 (cmpInNode_ne_cmpOutNode x a)
    | cons b rest' =>
      rw [liftCmpVerts, List.cons_append, List.cons_append, pathArcs_cons_cons, List.mem_cons] at h
      rcases h with h1 | h2
      · exact (cmpInNode_injective (Prod.mk.inj h1).1).symm ▸ List.mem_cons_self
      · rw [liftCmpVerts, List.cons_append, List.cons_append, pathArcs_cons_cons,
          List.mem_cons] at h2
        rcases h2 with h3 | h4
        · exact absurd (Prod.mk.inj h3).1 (cmpInNode_ne_cmpOutNode x a)
        · exact List.mem_cons_of_mem a (ih (by
            rw [liftCmpVerts, List.cons_append, List.cons_append]
            exact h4))

/-- If the split arc `(x_in, x_out)` appears in `liftCmpPath p`, then `x ∈ p`. -/
private theorem mem_of_split_arc_mem_liftCmpPath {p : List (Fin adj.length)} {x : Fin adj.length}
    (h : (cmpInNode adj ts v t x, cmpOutNode adj ts v t x) ∈
      pathArcs (liftCmpPath adj ts v t p)) :
    x ∈ p := by
  unfold liftCmpPath at h
  cases htail : liftCmpVerts adj ts v t p ++ [cmpSinkNode adj ts v t] with
  | nil => exact absurd htail (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | cons b rest =>
    rw [htail, pathArcs_cons_cons, List.mem_cons] at h
    rcases h with h1 | h2
    · exact absurd (Prod.mk.inj h1).1 (cmpInNode_ne_cmpSrcNode x)
    · rw [← htail] at h2
      exact mem_of_split_arc_mem_liftCmpVerts h2

private theorem liftCmpVerts_arcs_spec {l : List (Fin adj.length)} {u : Fin adj.length}
    (hlast : l.getLast? = some u) (hu : u ∈ terminalSetOf adj.length ts)
    (hchain : l.IsChain (graphOf adj).Adj) :
    ∀ e ∈ pathArcs (liftCmpVerts adj ts v t l ++ [cmpSinkNode adj ts v t]),
      (∃ x ∈ l, e = (cmpInNode adj ts v t x, cmpOutNode adj ts v t x)) ∨
        ts.length ≤ entry (compactNetwork adj ts v t) e.1 e.2 := by
  induction l with
  | nil => simp only [List.getLast?_nil, reduceCtorEq] at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      intro e he
      simp only [liftCmpVerts, List.cons_append, List.nil_append, pathArcs_cons_cons,
        pathArcs_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact .inl ⟨a, List.mem_cons_self, rfl⟩
      · exact .inr (k_le_entry_out_sink hu)
    | cons b rest' =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      have hlast' : (b :: rest').getLast? = some u := by
        simpa only [List.getLast?_cons_cons] using hlast
      intro e he
      rw [liftCmpVerts, List.cons_append, List.cons_append, pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | he1
      · exact .inl ⟨a, List.mem_cons_self, rfl⟩
      · rw [liftCmpVerts, List.cons_append, List.cons_append, pathArcs_cons_cons,
          List.mem_cons] at he1
        rcases he1 with rfl | he2
        · exact .inr (k_le_entry_out_in hab)
        · have he' : e ∈ pathArcs (liftCmpVerts adj ts v t (b :: rest') ++
              [cmpSinkNode adj ts v t]) := by
            rw [liftCmpVerts, List.cons_append, List.cons_append]
            exact he2
          rcases ih hlast' hchain' e he' with ⟨x, hx, rfl⟩ | hcap
          · exact .inl ⟨x, List.mem_cons_of_mem a hx, rfl⟩
          · exact .inr hcap

private theorem liftCmpPath_spec {p : List (Fin adj.length)} {u : Fin adj.length}
    (hp : IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v u p) :
    let q := liftCmpPath adj ts v t p
    q.Nodup ∧ q.head? = some (cmpSrcNode adj ts v t) ∧ q.getLast? = some (cmpSinkNode adj ts v t) ∧
      ∀ e ∈ pathArcs q,
        (∃ x ∈ p, x ≠ v ∧ x ≠ t ∧ e = (cmpInNode adj ts v t x, cmpOutNode adj ts v t x)) ∨
          ts.length ≤ entry (compactNetwork adj ts v t) e.1 e.2 := by
  obtain ⟨hu, ⟨hnd, hhead, hlast, hchain⟩, _⟩ := hp
  rcases p with _ | ⟨a, rest⟩
  · simp only [List.head?_nil, reduceCtorEq] at hhead
  have ha : a = v := by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hhead
  subst a
  refine ⟨nodup_liftCmpPath hnd, rfl, ?_, ?_⟩
  · unfold liftCmpPath
    rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · intro e he
    rw [liftCmpPath, liftCmpVerts, List.cons_append, List.cons_append, pathArcs_cons_cons,
      List.mem_cons] at he
    rcases he with rfl | he'
    · exact .inr (by rw [entry_src_in_v])
    · have he'' : e ∈ pathArcs (liftCmpVerts adj ts v t (v :: rest) ++
          [cmpSinkNode adj ts v t]) := by
        rw [liftCmpVerts, List.cons_append, List.cons_append]
        exact he'
      rcases liftCmpVerts_arcs_spec hlast hu hchain e he'' with ⟨x, hx, rfl⟩ | hcap
      · by_cases hvt : x = v ∨ x = t
        · exact .inr (by rw [entry_in_out_self, ite_eq_left hvt])
        · push Not at hvt
          exact .inl ⟨x, hx, hvt.left, hvt.right, rfl⟩
      · exact .inr hcap

/-- Any vertex of a terminal path that belongs to `T` is its terminal endpoint. -/
private theorem getLast?_eq_some_of_mem_terminals {V : Type*} {G : Digraph V} {T : Finset V}
    {v u x : V} {p : List V} (hp : IsTerminalPath G T v u p) (hxp : x ∈ p) (hxT : x ∈ T) :
    p.getLast? = some x := by
  obtain ⟨_, ⟨_, _, hlast, _⟩, hdrop⟩ := hp
  have hne : p ≠ [] := fun h => by simp only [h, List.getLast?_nil, reduceCtorEq] at hlast
  have hsplit : p = p.dropLast ++ [p.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlast_eq : p.getLast hne = u :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
  rw [hsplit, List.mem_append, List.mem_singleton] at hxp
  rcases hxp with hdl | rfl
  · exact absurd hxT (hdrop x hdl)
  · exact List.getLast?_eq_some_getLast hne

/-- Turning `IsCompactConnected` (including the pre-terminal convention) into an explicit `|T|`-path
family witnessing compact connectivity. -/
private theorem exists_compact_paths_of_isCompactConnected {V : Type*} [DecidableEq V]
    {G : Digraph V} {T : Finset V} {v t : V} (ht : t ∈ T)
    (hcomp : IsCompactConnected G T t v) :
    ∃ P : Fin T.card → List V,
      IsInternallyDisjointTerminalPaths G T T v P ∧
      ∀ t' ∈ T, t' ≠ t → (Finset.univ.filter fun i => (P i).getLast? = some t').card ≤ 1 := by
  obtain ⟨hv, hadj | ⟨P, hP, huniq⟩⟩ := hcomp
  · have hvt : v ≠ t := fun h => hv (h ▸ ht)
    refine ⟨fun _ => [v, t], ⟨fun _ => ⟨t, ht, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨ht, ⟨?_, rfl, rfl, List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton t⟩⟩, ?_⟩
      · exact List.nodup_cons.mpr
          ⟨fun h => hvt (List.mem_singleton.mp h), List.nodup_singleton t⟩
      · intro x hx
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil t []), List.dropLast_singleton,
          List.mem_singleton] at hx
        exact hx ▸ hv
    · intro _ _ _ x hx _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl rfl
      · exact .inr ht
    · intro t' _ hne
      have hempty :
          (Finset.univ.filter fun _ : Fin T.card => ([v, t] : List V).getLast? = some t') = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.some.injEq, Finset.notMem_empty, iff_false]
        exact hne.symm
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 1
  · exact ⟨P, hP, huniq⟩

/-- Capacity bound for the flow induced by a compact-connection family of `k = ts.length` paths
in `H_{v,t}` (Lemma A.12, paragraph 3). -/
private theorem compact_paths_flow_le_cap {P : Fin ts.length → List (Fin adj.length)}
    (hP : IsInternallyDisjointTerminalPaths (graphOf adj) (terminalSetOf adj.length ts)
      (terminalSetOf adj.length ts) v P)
    (huniq : ∀ t' ∈ terminalSetOf adj.length ts, t' ≠ t →
      (Finset.univ.filter fun i => (P i).getLast? = some t').card ≤ 1)
    (u w : Fin (compactNetwork adj ts v t).length) :
    (Finset.univ.filter fun i : Fin ts.length =>
      (u, w) ∈ pathArcs (liftCmpPath adj ts v t (P i))).card ≤
        entry (compactNetwork adj ts v t) u w := by
  by_cases hne : (Finset.univ.filter fun i : Fin ts.length =>
      (u, w) ∈ pathArcs (liftCmpPath adj ts v t (P i))).Nonempty
  · obtain ⟨i, hi⟩ := hne
    have hi_arc := (Finset.mem_filter.mp hi).2
    obtain ⟨ui, _, hui⟩ := hP.left i
    obtain ⟨_, _, _, harc⟩ := liftCmpPath_spec (t := t) hui
    rcases harc (u, w) hi_arc with ⟨x, _, hxv, hxt, heq⟩ | hk
    · obtain ⟨rfl, rfl⟩ : u = cmpInNode adj ts v t x ∧ w = cmpOutNode adj ts v t x :=
        Prod.mk.inj heq
      have hcard1 : (Finset.univ.filter fun i : Fin ts.length =>
          (cmpInNode adj ts v t x, cmpOutNode adj ts v t x) ∈
            pathArcs (liftCmpPath adj ts v t (P i))).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        by_contra hab
        have ha_mem := mem_of_split_arc_mem_liftCmpPath (Finset.mem_filter.mp ha).2
        have hb_mem := mem_of_split_arc_mem_liftCmpPath (Finset.mem_filter.mp hb).2
        rcases hP.right hab x ha_mem hb_mem with rfl | hxT
        · exact hxv rfl
        · obtain ⟨ta, _, hta⟩ := hP.left a
          obtain ⟨tb, _, htb⟩ := hP.left b
          have h2 : 1 < (Finset.univ.filter fun j => (P j).getLast? = some x).card :=
            Finset.one_lt_card.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  getLast?_eq_some_of_mem_terminals hta ha_mem hxT⟩,
               b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  getLast?_eq_some_of_mem_terminals htb hb_mem hxT⟩, hab⟩
          have hle1 := huniq x hxT hxt
          omega
      have hnotvt : ¬(x = v ∨ x = t) := fun h => h.elim hxv hxt
      rw [entry_in_out_self, ite_eq_right hnotvt]
      exact hcard1
    · exact ((Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])).trans hk
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.card_empty, Nat.zero_le]

/-- Net-flow conservation identity at every node `z` of `H_{v,t}` for the flow induced by a
compact-connection path family. -/
private theorem compact_paths_flow_net {P : Fin ts.length → List (Fin adj.length)}
    (hP : IsInternallyDisjointTerminalPaths (graphOf adj) (terminalSetOf adj.length ts)
      (terminalSetOf adj.length ts) v P)
    (z : Fin (compactNetwork adj ts v t).length) :
    let gFun (u w : Fin (compactNetwork adj ts v t).length) : ℕ :=
      (Finset.univ.filter fun i : Fin ts.length =>
        (u, w) ∈ pathArcs (liftCmpPath adj ts v t (P i))).card
    (∑ w, ((gFun z w : ℤ) - (gFun w z : ℤ))) =
      (ts.length : ℤ) *
        ((if cmpSrcNode adj ts v t = z then (1 : ℤ) else 0) -
          (if cmpSinkNode adj ts v t = z then 1 else 0)) := by
  intro gFun
  have hcast : ∀ u w, (gFun u w : ℤ) =
      ∑ i : Fin ts.length,
        if (u, w) ∈ pathArcs (liftCmpPath adj ts v t (P i)) then (1 : ℤ) else 0 := fun u w => by
    simp only [gFun, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [hcast, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin ts.length,
      (∑ w, ((if (z, w) ∈ pathArcs (liftCmpPath adj ts v t (P i)) then (1 : ℤ) else 0) -
        (if (w, z) ∈ pathArcs (liftCmpPath adj ts v t (P i)) then 1 else 0))) =
      (if cmpSrcNode adj ts v t = z then (1 : ℤ) else 0) -
        (if cmpSinkNode adj ts v t = z then 1 else 0) := by
    intro i
    obtain ⟨ui, _, hui⟩ := hP.left i
    obtain ⟨hnd, hhead, hlast, _⟩ := liftCmpPath_spec (t := t) hui
    exact sum_pathArcs_sign hnd hhead hlast z
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A compact-connection family of `k = ts.length` paths induces an integral `s_in`–`s_out` flow of
value `k` in `H_{v,t}` (Lemma A.12, paragraph 3). -/
private theorem exists_flow_of_compact_paths {P : Fin ts.length → List (Fin adj.length)}
    (hP : IsInternallyDisjointTerminalPaths (graphOf adj) (terminalSetOf adj.length ts)
      (terminalSetOf adj.length ts) v P)
    (huniq : ∀ t' ∈ terminalSetOf adj.length ts, t' ≠ t →
      (Finset.univ.filter fun i => (P i).getLast? = some t').card ≤ 1) :
    ∃ g : (MaxFlow.network (compactNetwork adj ts v t)
      (cmpSrcNode adj ts v t) (cmpSinkNode adj ts v t)).Flow, g.value = (ts.length : ℤ) := by
  let gFun (u w : Fin (compactNetwork adj ts v t).length) : ℕ :=
    (Finset.univ.filter fun i : Fin ts.length =>
      (u, w) ∈ pathArcs (liftCmpPath adj ts v t (P i))).card
  let g : (MaxFlow.network (compactNetwork adj ts v t)
      (cmpSrcNode adj ts v t) (cmpSinkNode adj ts v t)).Flow :=
    { toFun := gFun
      le_cap := compact_paths_flow_le_cap hP huniq
      conserve := fun z hzs hzt => by
        dsimp only [MaxFlow.network] at hzs hzt
        have hz := compact_paths_flow_net hP z
        dsimp only at hz
        rw [ite_eq_right hzs.symm, ite_eq_right hzt.symm, sub_self, mul_zero,
          Finset.sum_sub_distrib] at hz
        have heq : ((∑ u, gFun u z : ℕ) : ℤ) = ((∑ w, gFun z w : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Nat.cast_sum]
          exact (sub_eq_zero.mp hz).symm
        exact Int.ofNat.inj heq }
  refine ⟨g, ?_⟩
  rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub]
  have hs_net := compact_paths_flow_net hP (cmpSrcNode adj ts v t)
  dsimp only at hs_net
  rw [ite_eq_left rfl, ite_eq_right cmpSrcNode_ne_cmpSinkNode.symm, sub_zero, mul_one] at hs_net
  exact hs_net

end PathsToFlow

section FlowToPaths

variable {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length}

/-- Prepending a non-terminal `x` with an edge `(x, y)` to a terminal path `p'` starting at `y`
produces a terminal path `x :: p'` and lifts the split-arc and entry-node membership invariants. -/
private theorem unwrap_cmp_cons_step {x y u : Fin adj.length} {p' : List (Fin adj.length)}
    {rest'' : List (Fin (compactNetwork adj ts v t).length)}
    (hxT : x ∉ terminalSetOf adj.length ts) (hxy : (graphOf adj).Adj x y)
    (hx_nm : cmpInNode adj ts v t x ∉
      cmpOutNode adj ts v t x :: cmpInNode adj ts v t y :: rest'')
    (hp' : IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) y u p')
    (hp'arc : ∀ z ∈ p', (cmpInNode adj ts v t z, cmpOutNode adj ts v t z) ∈
      pathArcs (cmpInNode adj ts v t y :: rest''))
    (hp'in : ∀ z ∈ p', cmpInNode adj ts v t z ∈ cmpInNode adj ts v t y :: rest'') :
    IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) x u (x :: p') ∧
      (∀ z ∈ x :: p', (cmpInNode adj ts v t z, cmpOutNode adj ts v t z) ∈
        pathArcs (cmpInNode adj ts v t x :: cmpOutNode adj ts v t x ::
          cmpInNode adj ts v t y :: rest'')) ∧
      (∀ z ∈ x :: p', cmpInNode adj ts v t z ∈
        cmpInNode adj ts v t x :: cmpOutNode adj ts v t x ::
          cmpInNode adj ts v t y :: rest'') := by
  obtain ⟨hu, ⟨hp'nd, hp'head, hp'last, hp'chain⟩, hp'drop⟩ := hp'
  have hx_nmp' : x ∉ p' := fun h =>
    hx_nm (List.mem_cons_of_mem (cmpOutNode adj ts v t x) (hp'in x h))
  have hp'ne : p' ≠ [] := fun h => by
    simp only [h, List.head?_nil, reduceCtorEq] at hp'head
  have hchain_xp' : (x :: p').IsChain (graphOf adj).Adj := by
    rcases p' with _ | ⟨y', ys⟩
    · exact absurd rfl hp'ne
    simp only [List.head?_cons, Option.some.injEq] at hp'head
    subst hp'head
    exact List.isChain_cons_cons.mpr ⟨hxy, hp'chain⟩
  refine ⟨⟨hu, ⟨List.nodup_cons.mpr ⟨hx_nmp', hp'nd⟩, rfl,
    by rw [List.getLast?_cons_of_ne_nil hp'ne, hp'last], hchain_xp'⟩, fun z hz => ?_⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [List.dropLast_cons_of_ne_nil hp'ne] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hxT
    · exact hp'drop z hz'
  · rcases List.mem_cons.mp hz with rfl | hz'
    · simp only [pathArcs_cons_cons, List.mem_cons, true_or]
    · simp only [pathArcs_cons_cons, List.mem_cons]
      exact .inr (.inr (hp'arc z hz'))
  · rcases List.mem_cons.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hp'in z hz'))

/-- Base case of unwrapping: a positive-capacity path from `x_in` via `x_out` directly into
`s_out` must terminate immediately at `s_out` and yields the singleton terminal path `[x]`. -/
private theorem unwrap_cmp_sink_step (hts_lt : ∀ u ∈ ts, u < adj.length)
    {x : Fin adj.length} {rest'' : List (Fin (compactNetwork adj ts v t).length)}
    (hxT : x ∈ terminalSetOf adj.length ts)
    (harcs : ∀ e ∈ pathArcs (cmpInNode adj ts v t x :: cmpOutNode adj ts v t x ::
      cmpSinkNode adj ts v t :: rest''), 0 < entry (compactNetwork adj ts v t) e.1 e.2) :
    ∃ p : List (Fin adj.length),
      (∃ u, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) x u p) ∧
      (∀ y ∈ p, (cmpInNode adj ts v t y, cmpOutNode adj ts v t y) ∈
        pathArcs (cmpInNode adj ts v t x :: cmpOutNode adj ts v t x ::
          cmpSinkNode adj ts v t :: rest'')) ∧
      (∀ y ∈ p, cmpInNode adj ts v t y ∈
        cmpInNode adj ts v t x :: cmpOutNode adj ts v t x :: cmpSinkNode adj ts v t :: rest'') := by
  cases rest'' with
  | nil =>
    refine ⟨[x], ⟨x, hxT, ⟨List.nodup_singleton x, rfl, rfl, List.isChain_singleton x⟩,
      fun _ h => by simp only [List.dropLast_singleton, List.not_mem_nil] at h⟩,
      fun y hy => by
        rw [List.mem_singleton.mp hy]; simp only [pathArcs_cons_cons, List.mem_cons, true_or],
      fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self⟩
  | cons d rest''' =>
    exact absurd (harcs (cmpSinkNode adj ts v t, d)
      (by simp only [pathArcs_cons_cons, List.mem_cons, true_or, or_true]))
      (not_pos_entry_from_sink hts_lt d)

/-- Unwraps a simple positive-capacity path in `H_{v,t}` from `x_in` to `s_out` into a terminal
path in `G` starting at `x`. -/
private theorem unwrap_cmp_from_in (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length) :
    ∀ {m : ℕ} {q : List (Fin (compactNetwork adj ts v t).length)} {x : Fin adj.length},
      q.length ≤ m → q.Nodup → q.head? = some (cmpInNode adj ts v t x) →
      q.getLast? = some (cmpSinkNode adj ts v t) →
      (∀ e ∈ pathArcs q, 0 < entry (compactNetwork adj ts v t) e.1 e.2) →
      ∃ p : List (Fin adj.length),
        (∃ u, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) x u p) ∧
        (∀ y ∈ p, (cmpInNode adj ts v t y, cmpOutNode adj ts v t y) ∈ pathArcs q) ∧
        (∀ y ∈ p, cmpInNode adj ts v t y ∈ q)
  | 0, q, _, hlen, _, hhead, _, _ => by
    rcases q with _ | ⟨_, _⟩
    · simp only [List.head?_nil, reduceCtorEq] at hhead
    · simp only [List.length_cons] at hlen; omega
  | m + 1, q, x, hlen, hnd, hhead, hlast, harcs => by
    rcases q with _ | ⟨a, rest⟩
    · simp only [List.head?_nil, reduceCtorEq] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rcases rest with _ | ⟨b, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast (cmpInNode_ne_cmpSinkNode x)
    obtain rfl : b = cmpOutNode adj ts v t x := pos_entry_from_in (harcs
      (cmpInNode adj ts v t x, b) (by simp only [pathArcs_cons_cons, List.mem_cons, true_or]))
    rcases rest' with _ | ⟨c, rest''⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast (cmpOutNode_ne_cmpSinkNode x)
    have hbc := harcs (cmpOutNode adj ts v t x, c)
      (by simp only [pathArcs_cons_cons, List.mem_cons, true_or, or_true])
    rcases pos_entry_from_out hadj hterm hbc with ⟨hxT, rfl⟩ | ⟨hxT, y, rfl, hxy⟩
    · exact unwrap_cmp_sink_step hts_lt hxT harcs
    · obtain ⟨hx_nm, hnd1⟩ := List.nodup_cons.mp hnd
      obtain ⟨_, hnd2⟩ := List.nodup_cons.mp hnd1
      have hlen' : (cmpInNode adj ts v t y :: rest'').length ≤ m := by
        simp only [List.length_cons] at hlen ⊢; omega
      have hlast' : (cmpInNode adj ts v t y :: rest'').getLast? =
          some (cmpSinkNode adj ts v t) := by
        simpa only [List.getLast?_cons_cons] using hlast
      have harcs' : ∀ e ∈ pathArcs (cmpInNode adj ts v t y :: rest''),
          0 < entry (compactNetwork adj ts v t) e.1 e.2 := fun e he =>
        harcs e (by simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr (.inr he))
      obtain ⟨p', ⟨u, hp'⟩, hp'arc, hp'in⟩ :=
        unwrap_cmp_from_in hadj hterm hts_lt hlen' hnd2 rfl hlast' harcs'
      obtain ⟨htp, ha, hi⟩ := unwrap_cmp_cons_step hxT hxy hx_nm hp' hp'arc hp'in
      exact ⟨x :: p', ⟨u, htp⟩, ha, hi⟩

/-- Unwraps a simple positive-capacity `s_in`–`s_out` path in `H_{v,t}` into a terminal path in `G`
starting at `v`. -/
private theorem unwrap_cmp_from_src (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_lt : ∀ u ∈ ts, u < adj.length)
    {q : List (Fin (compactNetwork adj ts v t).length)}
    (hnd : q.Nodup) (hhead : q.head? = some (cmpSrcNode adj ts v t))
    (hlast : q.getLast? = some (cmpSinkNode adj ts v t))
    (harcs : ∀ e ∈ pathArcs q, 0 < entry (compactNetwork adj ts v t) e.1 e.2) :
    ∃ p : List (Fin adj.length),
      (∃ u, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v u p) ∧
      ∀ y ∈ p, (cmpInNode adj ts v t y, cmpOutNode adj ts v t y) ∈ pathArcs q := by
  rcases q with _ | ⟨a, rest⟩
  · simp only [List.head?_nil, reduceCtorEq] at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rcases rest with _ | ⟨b, rest'⟩
  · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd hlast cmpSrcNode_ne_cmpSinkNode
  have hab : 0 < entry (compactNetwork adj ts v t) (cmpSrcNode adj ts v t) b :=
    harcs (cmpSrcNode adj ts v t, b) (by simp only [pathArcs_cons_cons, List.mem_cons, true_or])
  obtain rfl : b = cmpInNode adj ts v t v := pos_entry_from_src hab
  obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
  have hlast' : (cmpInNode adj ts v t v :: rest').getLast? = some (cmpSinkNode adj ts v t) := by
    simpa only [List.getLast?_cons_cons] using hlast
  have harcs' : ∀ e ∈ pathArcs (cmpInNode adj ts v t v :: rest'),
      0 < entry (compactNetwork adj ts v t) e.1 e.2 := fun e he =>
    harcs e (by simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr he)
  obtain ⟨p, hp, harc, _⟩ := unwrap_cmp_from_in hadj hterm hts_lt le_rfl hnd' rfl hlast' harcs'
  exact ⟨p, hp, fun y hy => by
    simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr (harc y hy)⟩

/-- Unit capacity on split arcs `(x_in, x_out)` for `x ∉ {v, t}` forces at most one unwrapped
flow path to visit `x`. -/
private theorem flow_paths_split_le_one
    (f : (MaxFlow.network (compactNetwork adj ts v t)
      (cmpSrcNode adj ts v t) (cmpSinkNode adj ts v t)).Flow)
    {Q : Fin f.value.toNat → List (Fin (compactNetwork adj ts v t).length)}
    {P : Fin f.value.toNat → List (Fin adj.length)}
    (hcount : ∀ a b, (Finset.univ.filter fun i => (a, b) ∈ pathArcs (Q i)).card ≤ f a b)
    (hP_arc : ∀ i y, y ∈ P i → (cmpInNode adj ts v t y, cmpOutNode adj ts v t y) ∈ pathArcs (Q i))
    {x : Fin adj.length} (hxv : x ≠ v) (hxt : x ≠ t) :
    (Finset.univ.filter fun l : Fin f.value.toNat => x ∈ P l).card ≤ 1 := by
  have hsub : (Finset.univ.filter fun l : Fin f.value.toNat => x ∈ P l) ⊆
      Finset.univ.filter fun l =>
        (cmpInNode adj ts v t x, cmpOutNode adj ts v t x) ∈ pathArcs (Q l) := fun l hl =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_arc l x (Finset.mem_filter.mp hl).2⟩
  have hle := (Finset.card_le_card hsub).trans
    ((hcount (cmpInNode adj ts v t x) (cmpOutNode adj ts v t x)).trans
      (f.le_cap (cmpInNode adj ts v t x) (cmpOutNode adj ts v t x)))
  dsimp only [MaxFlow.network] at hle
  have hnotvt : ¬(x = v ∨ x = t) := fun h => h.elim hxv hxt
  rwa [entry_in_out_self, ite_eq_right hnotvt] at hle

/-- Any integral `s_in`–`s_out` flow of value `k = ts.length` in `H_{v,t}` decomposes into `k`
internally vertex-disjoint terminal paths witnessing `IsCompactConnected` (Lemma A.12,
paragraph 4). -/
private theorem isCompactConnected_of_flow
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = []) (hts_nd : ts.Nodup) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv : v ∉ terminalSetOf adj.length ts) (ht : t ∈ terminalSetOf adj.length ts)
    (f : (MaxFlow.network (compactNetwork adj ts v t)
      (cmpSrcNode adj ts v t) (cmpSinkNode adj ts v t)).Flow)
    (hval : f.value = (ts.length : ℤ)) :
    IsCompactConnected (graphOf adj) (terminalSetOf adj.length ts) t v := by
  obtain ⟨Q, hQ, hcount⟩ := f.exists_flowPaths
  have hunwrap : ∀ i : Fin f.value.toNat,
      ∃ p : List (Fin adj.length),
        (∃ u, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v u p) ∧
        ∀ y ∈ p, (cmpInNode adj ts v t y, cmpOutNode adj ts v t y) ∈ pathArcs (Q i) := fun i => by
    obtain ⟨hnd, hhead, hlast, hpos⟩ := hQ i
    exact unwrap_cmp_from_src hadj hterm hts_lt hnd hhead hlast fun e he =>
      lt_of_lt_of_le (hpos e he) (f.le_cap e.1 e.2)
  choose P hP_term hP_arc using hunwrap
  have hlen : (terminalSetOf adj.length ts).card = f.value.toNat := by
    rw [card_terminalSetOf hts_nd hts_lt, hval, Int.toNat_natCast]
  let P' : Fin (terminalSetOf adj.length ts).card → List (Fin adj.length) :=
    fun i => P (Fin.cast hlen i)
  refine ⟨hv, Or.inr ⟨P', ⟨fun i => ?_, fun i j hij x hxi hxj => ?_⟩, fun t' ht' hne => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hP_term (Fin.cast hlen i)
    exact ⟨u, hu.left, hu⟩
  · by_contra hnot
    push Not at hnot
    have h2 : 1 < (Finset.univ.filter fun l : Fin f.value.toNat => x ∈ P l).card :=
      Finset.one_lt_card.mpr
        ⟨Fin.cast hlen i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩,
         Fin.cast hlen j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩,
         fun h => hij (Fin.cast_injective hlen h)⟩
    have h1 := flow_paths_split_le_one f hcount hP_arc hnot.left (fun h => hnot.right (h ▸ ht))
    omega
  · refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hab
    have h2 : 1 < (Finset.univ.filter fun l : Fin f.value.toNat => t' ∈ P l).card :=
      Finset.one_lt_card.mpr
        ⟨Fin.cast hlen a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            List.mem_of_getLast? (Finset.mem_filter.mp ha).2⟩,
         Fin.cast hlen b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            List.mem_of_getLast? (Finset.mem_filter.mp hb).2⟩,
         fun h => hab (Fin.cast_injective hlen h)⟩
    have h1 := flow_paths_split_le_one f hcount hP_arc (fun h => hv (h ▸ ht')) hne
    omega

end FlowToPaths

section MainTheorem

/-- Reindexes a compact-connection witness from `Fin |T|` to `Fin ts.length` and lifts it to a flow
of value `ts.length` in `H_{v,t}`. -/
private theorem exists_flow_of_isCompactConnected
    {adj : List (List ℕ)} {ts : List ℕ}
    (hts_nd : ts.Nodup) (hts_lt : ∀ u ∈ ts, u < adj.length)
    {v t : Fin adj.length} (ht : t ∈ terminalSetOf adj.length ts)
    (hcomp : IsCompactConnected (graphOf adj) (terminalSetOf adj.length ts) t v) :
    ∃ g : (MaxFlow.network (compactNetwork adj ts v t)
      (cmpSrcNode adj ts v t) (cmpSinkNode adj ts v t)).Flow, g.value = (ts.length : ℤ) := by
  obtain ⟨P, hP, huniq⟩ := exists_compact_paths_of_isCompactConnected ht hcomp
  have hcard : (terminalSetOf adj.length ts).card = ts.length :=
    card_terminalSetOf hts_nd hts_lt
  let P' : Fin ts.length → List (Fin adj.length) := fun i => P (Fin.cast hcard.symm i)
  have hP' : IsInternallyDisjointTerminalPaths (graphOf adj) (terminalSetOf adj.length ts)
      (terminalSetOf adj.length ts) v P' :=
    ⟨fun i => hP.left (Fin.cast hcard.symm i), fun i j hij x hxi hxj =>
      hP.right (fun h => hij (Fin.cast_injective hcard.symm h)) x hxi hxj⟩
  refine exists_flow_of_compact_paths hP' fun t' ht' hne => ?_
  have hcard_eq : (Finset.univ.filter fun i : Fin ts.length => (P' i).getLast? = some t').card =
      (Finset.univ.filter fun i : Fin (terminalSetOf adj.length ts).card =>
        (P i).getLast? = some t').card :=
    Finset.card_bij (fun i _ => Fin.cast hcard.symm i)
      (fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => Fin.cast_injective hcard.symm h)
      (fun j hj => ⟨Fin.cast hcard j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
  rw [hcard_eq]
  exact huniq t' ht' hne

/-- **First half of Lemma A.12** (Appendix A): on a normalized graph with duplicate-free terminals
`ts`, for any non-terminal `v` and terminal `t`, `Algorithm.isCompactConnected adj ts v t = true`
if and only if `IsCompactConnected (graphOf adj) (terminalSetOf adj.length ts) t v`. -/
theorem isCompactConnected_iff
    {adj : List (List ℕ)} {ts : List ℕ}
    (hnorm : IsNormalized adj ts) (hts_nd : ts.Nodup) (hts_lt : ∀ u ∈ ts, u < adj.length)
    (v t : Fin adj.length) (hv : v ∉ terminalSetOf adj.length ts)
    (ht : t ∈ terminalSetOf adj.length ts) :
    Algorithm.isCompactConnected adj ts v t = true ↔
      IsCompactConnected (graphOf adj) (terminalSetOf adj.length ts) t v := by
  obtain ⟨f, hf_max, hf_res⟩ := MaxFlow.exists_isMaxFlow_maxFlowResidual
    (isSquare_compactNetwork adj ts v t)
    (cmpSrcNode_ne_cmpSinkNode (adj := adj) (ts := ts) (v := v) (t := t))
  have hmfv : (maxFlowValue (compactNetwork adj ts v t) (2 * adj.length)
      (2 * adj.length + 1) : ℤ) = f.value :=
    MaxFlow.maxFlowValue_eq_value_of_residual f hf_res
      fun u => entry_compactNetwork_into_src hnorm.adj_lt ts v.isLt t u
  unfold Algorithm.isCompactConnected
  rw [beq_iff_eq]
  constructor
  · intro heq
    have hf_val : f.value = (ts.length : ℤ) := by rw [← hmfv, heq]
    exact isCompactConnected_of_flow hnorm.adj_lt hnorm.terminals_empty hts_nd hts_lt hv ht f hf_val
  · intro hcomp
    obtain ⟨g, hg⟩ := exists_flow_of_isCompactConnected hts_nd hts_lt ht hcomp
    have hge : (ts.length : ℤ) ≤ f.value := hg ▸ hf_max g
    have hle : f.value ≤ (ts.length : ℤ) := flow_value_le_k hnorm.adj_lt f
    have hfeq : (maxFlowValue (compactNetwork adj ts v t) (2 * adj.length)
        (2 * adj.length + 1) : ℤ) = (ts.length : ℤ) := by omega
    exact Int.ofNat.inj hfeq

end MainTheorem

end Papers.arxiv_2608_30945

end
