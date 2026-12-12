/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2608_30945.Algorithm.Essential
public import Papers.arxiv_2608_30945.Basic.Network
public import Papers.arxiv_2608_30945.Statement.Instance
import CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Flow.EssentialNetwork

/-!
# Maximum flow of the Proposition 3.2 network equals terminal connectivity

Proves the second paragraph of the proof of Proposition 3.2 (Section 3) for
`Algorithm.essentialNetwork`: every maximum flow
from `s_in = 2n` to `s_out = 2n + 1` in `essentialNetwork adj ts v` has value equal to the
terminal connectivity `κ_G(v)` (`terminalConnectivity`).

* Disjoint paths to flow: `r` vertex-disjoint terminal paths from `v` lift to `r` simple paths
  from `s_in` to `s_out`; every split arc `(x_in, x_out)` (`x ≠ v`) lies on at most one path, and
  every other arc has capacity at least `K = ts.length + 1 > r`.
* Flow to disjoint paths: an integral flow decomposes (`Network.Flow.exists_flowPaths`) into simple
  `s_in`–`s_out` paths (discarding cycles), and the unit-capacity split arcs force their
  projections in `G` to be vertex-disjoint outside `v` and end at distinct terminals.

## Main results

* `essInNode`, `essOutNode`, `essSrcNode`, `essSinkNode`, `essNode_cases`: node constructors for
  `essentialNetwork adj ts v`.
* `isMaxFlow_value_eq_terminalConnectivity`: every maximum flow of `essentialNetwork adj ts v`
  from `2n` to `2n + 1` has value `terminalConnectivity (graphOf adj) (terminalSetOf n ts) v`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open Cslib.Algorithms.Lean.MaxFlow MaxFlow

section EssentialNodes

/-- The entry copy `x_in = 2x` of vertex `x` in `essentialNetwork adj ts v`. -/
@[expose] def essInNode (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) (x : Fin adj.length) :
    Fin (essentialNetwork adj ts v).length :=
  ⟨2 * x.val, by rw [length_essentialNetwork]; omega⟩

/-- The exit copy `x_out = 2x + 1` of vertex `x` in `essentialNetwork adj ts v`. -/
@[expose] def essOutNode (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) (x : Fin adj.length) :
    Fin (essentialNetwork adj ts v).length :=
  ⟨2 * x.val + 1, by rw [length_essentialNetwork]; omega⟩

/-- The source node `s_in = 2n` of `essentialNetwork adj ts v`. -/
@[expose] def essSrcNode (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    Fin (essentialNetwork adj ts v).length :=
  ⟨2 * adj.length, by rw [length_essentialNetwork]; omega⟩

/-- The sink node `s_out = 2n + 1` of `essentialNetwork adj ts v`. -/
@[expose] def essSinkNode (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    Fin (essentialNetwork adj ts v).length :=
  ⟨2 * adj.length + 1, by rw [length_essentialNetwork]; omega⟩

variable {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}

/-- Entry-node indices `2x` are injective. -/
theorem essInNode_injective : Function.Injective (essInNode adj ts v) := by
  intro x y h
  have hval : 2 * x.val = 2 * y.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Exit-node indices `2x + 1` are injective. -/
theorem essOutNode_injective : Function.Injective (essOutNode adj ts v) := by
  intro x y h
  have hval : 2 * x.val + 1 = 2 * y.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Entry nodes and exit nodes are disjoint. -/
theorem essInNode_ne_essOutNode (x y : Fin adj.length) :
    essInNode adj ts v x ≠ essOutNode adj ts v y := by
  intro h
  have hval : 2 * x.val = 2 * y.val + 1 := congrArg Fin.val h
  omega

/-- No entry node equals the source node. -/
theorem essInNode_ne_essSrcNode (x : Fin adj.length) :
    essInNode adj ts v x ≠ essSrcNode adj ts v := by
  intro h
  have hval : 2 * x.val = 2 * adj.length := congrArg Fin.val h
  omega

/-- No entry node equals the sink node. -/
theorem essInNode_ne_essSinkNode (x : Fin adj.length) :
    essInNode adj ts v x ≠ essSinkNode adj ts v := by
  intro h
  have hval : 2 * x.val = 2 * adj.length + 1 := congrArg Fin.val h
  omega

/-- No exit node equals the source node. -/
theorem essOutNode_ne_essSrcNode (x : Fin adj.length) :
    essOutNode adj ts v x ≠ essSrcNode adj ts v := by
  intro h
  have hval : 2 * x.val + 1 = 2 * adj.length := congrArg Fin.val h
  omega

/-- No exit node equals the sink node. -/
theorem essOutNode_ne_essSinkNode (x : Fin adj.length) :
    essOutNode adj ts v x ≠ essSinkNode adj ts v := by
  intro h
  have hval : 2 * x.val + 1 = 2 * adj.length + 1 := congrArg Fin.val h
  omega

/-- The source node and sink node are distinct. -/
theorem essSrcNode_ne_essSinkNode : essSrcNode adj ts v ≠ essSinkNode adj ts v := by
  intro h
  have hval : 2 * adj.length = 2 * adj.length + 1 := congrArg Fin.val h
  omega

/-- Every node of `essentialNetwork adj ts v` is the source, the sink, an entry node, or an exit
node. -/
theorem essNode_cases (z : Fin (essentialNetwork adj ts v).length) :
    z = essSrcNode adj ts v ∨ z = essSinkNode adj ts v ∨
      (∃ x, z = essInNode adj ts v x) ∨ (∃ x, z = essOutNode adj ts v x) := by
  have hz : z.val < 2 * adj.length + 2 := length_essentialNetwork adj ts v ▸ z.isLt
  by_cases hsrc : z.val = 2 * adj.length
  · exact .inl (Fin.ext hsrc)
  · by_cases hsink : z.val = 2 * adj.length + 1
    · exact .inr (.inl (Fin.ext hsink))
    · by_cases heven : z.val % 2 = 0
      · refine .inr (.inr (.inl ⟨⟨z.val / 2, by omega⟩, Fin.ext ?_⟩))
        dsimp only [essInNode]
        omega
      · refine .inr (.inr (.inr ⟨⟨z.val / 2, by omega⟩, Fin.ext ?_⟩))
        dsimp only [essOutNode]
        omega

end EssentialNodes

section EssentialCapacities

variable {adj : List (List ℕ)} {ts : List ℕ} {v : Fin adj.length}

private theorem mem_terminalSetOf_iff' {n : ℕ} {ts : List ℕ} {x : Fin n} :
    x ∈ terminalSetOf n ts ↔ (x : ℕ) ∈ ts := by
  simp only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_terminalSetOf_le_length (n : ℕ) (ts : List ℕ) :
    (terminalSetOf n ts).card ≤ ts.length := by
  have hsub : (terminalSetOf n ts).image Fin.val ⊆ ts.toFinset := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact List.mem_toFinset.mpr (mem_terminalSetOf_iff'.mp hx)
  calc (terminalSetOf n ts).card
      = ((terminalSetOf n ts).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ts.toFinset.card := Finset.card_le_card hsub
    _ ≤ ts.length := List.toFinset_card_le ts

private theorem entry_src_in_v :
    entry (essentialNetwork adj ts v) (essSrcNode adj ts v) (essInNode adj ts v v) =
      ts.length + 1 := by
  dsimp only [essSrcNode, essInNode]
  rw [entry_essentialNetwork_src adj ts v (by omega)]
  simp only [↓reduceIte]

private theorem entry_in_out_self (x : Fin adj.length) :
    entry (essentialNetwork adj ts v) (essInNode adj ts v x) (essOutNode adj ts v x) =
      if x = v then ts.length + 1 else 1 := by
  dsimp only [essInNode, essOutNode]
  rw [entry_essentialNetwork_in adj ts v x.isLt (by omega)]
  simp only [↓reduceIte]
  by_cases h : x = v
  · subst h
    simp only [↓reduceIte]
  · have hval : (x : ℕ) ≠ (v : ℕ) := fun hc => h (Fin.ext hc)
    simp only [h, hval, ↓reduceIte]

private theorem K_le_entry_out_in {x y : Fin adj.length} (hxy : (graphOf adj).Adj x y) :
    ts.length + 1 ≤
      entry (essentialNetwork adj ts v) (essOutNode adj ts v x) (essInNode adj ts v y) := by
  dsimp only [essOutNode, essInNode]
  rw [entry_essentialNetwork_out_in adj ts v x.isLt y.isLt]
  have hpos : 1 ≤ (adj.getD x []).count (y : ℕ) := List.count_pos_iff.mpr hxy
  exact Nat.le_mul_of_pos_left _ hpos

private theorem K_le_entry_out_sink {t : Fin adj.length} (ht : t ∈ terminalSetOf adj.length ts) :
    ts.length + 1 ≤
      entry (essentialNetwork adj ts v) (essOutNode adj ts v t) (essSinkNode adj ts v) := by
  dsimp only [essOutNode, essSinkNode]
  rw [entry_essentialNetwork_out_sink adj ts v t.isLt]
  have hpos : 1 ≤ ts.count (t : ℕ) := List.count_pos_iff.mpr (mem_terminalSetOf_iff'.mp ht)
  exact Nat.le_mul_of_pos_left _ hpos

private theorem pos_entry_from_src {w : Fin (essentialNetwork adj ts v).length}
    (h : 0 < entry (essentialNetwork adj ts v) (essSrcNode adj ts v) w) :
    w = essInNode adj ts v v := by
  have hw : w.val < 2 * adj.length + 2 := length_essentialNetwork adj ts v ▸ w.isLt
  dsimp only [essSrcNode] at h
  rw [entry_essentialNetwork_src adj ts v hw] at h
  by_cases heq : w.val = 2 * v.val
  · exact Fin.ext heq
  · simp only [heq, ↓reduceIte] at h
    exact absurd h (Nat.lt_irrefl 0)

private theorem pos_entry_from_in {x : Fin adj.length}
    {w : Fin (essentialNetwork adj ts v).length}
    (h : 0 < entry (essentialNetwork adj ts v) (essInNode adj ts v x) w) :
    w = essOutNode adj ts v x := by
  have hw : w.val < 2 * adj.length + 2 := length_essentialNetwork adj ts v ▸ w.isLt
  dsimp only [essInNode] at h
  rw [entry_essentialNetwork_in adj ts v x.isLt hw] at h
  by_cases heq : w.val = 2 * x.val + 1
  · exact Fin.ext heq
  · simp only [heq, ↓reduceIte] at h
    exact absurd h (Nat.lt_irrefl 0)

private theorem not_pos_entry_from_sink (hts : ∀ t ∈ ts, t < adj.length)
    (w : Fin (essentialNetwork adj ts v).length) :
    ¬(0 < entry (essentialNetwork adj ts v) (essSinkNode adj ts v) w) := by
  dsimp only [essSinkNode]
  rw [entry_essentialNetwork_from_sink adj hts]
  exact Nat.lt_irrefl 0

private theorem pos_entry_from_out (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ t ∈ ts, adj.getD t [] = []) {x : Fin adj.length}
    {w : Fin (essentialNetwork adj ts v).length}
    (h : 0 < entry (essentialNetwork adj ts v) (essOutNode adj ts v x) w) :
    (x ∈ terminalSetOf adj.length ts ∧ w = essSinkNode adj ts v) ∨
      (x ∉ terminalSetOf adj.length ts ∧
        ∃ y : Fin adj.length, w = essInNode adj ts v y ∧ (graphOf adj).Adj x y) := by
  rcases essNode_cases w with rfl | rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · dsimp only [essOutNode, essSrcNode] at h
    rw [entry_essentialNetwork_into_src hadj ts v.isLt] at h
    exact absurd h (Nat.lt_irrefl 0)
  · dsimp only [essOutNode, essSinkNode] at h
    rw [entry_essentialNetwork_out_sink adj ts v x.isLt] at h
    have hcnt : 0 < ts.count (x : ℕ) := Nat.pos_of_mul_pos_right h
    exact .inl ⟨mem_terminalSetOf_iff'.mpr (List.count_pos_iff.mp hcnt), rfl⟩
  · dsimp only [essOutNode, essInNode] at h
    rw [entry_essentialNetwork_out_in adj ts v x.isLt y.isLt] at h
    have hcnt : 0 < (adj.getD x []).count (y : ℕ) := Nat.pos_of_mul_pos_right h
    have hmem : (y : ℕ) ∈ adj.getD x [] := List.count_pos_iff.mp hcnt
    have hx_nt : x ∉ terminalSetOf adj.length ts := by
      intro hxT
      rw [hterm x (mem_terminalSetOf_iff'.mp hxT)] at hmem
      simp only [List.not_mem_nil] at hmem
    exact .inr ⟨hx_nt, y, rfl, hmem⟩
  · dsimp only [essOutNode] at h
    rw [entry_essentialNetwork_out_out adj ts v x.isLt y.isLt] at h
    exact absurd h (Nat.lt_irrefl 0)

end EssentialCapacities

section PathsToFlow

variable {adj : List (List ℕ)} {ts : List ℕ} {v : Fin adj.length}

/-- Expand a vertex list `[x₀, x₁, …]` into `[x₀_in, x₀_out, x₁_in, x₁_out, …]`. -/
private def liftVerts (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    List (Fin adj.length) → List (Fin (essentialNetwork adj ts v).length)
  | [] => []
  | x :: rest => essInNode adj ts v x :: essOutNode adj ts v x :: liftVerts adj ts v rest

/-- Lift a terminal path `p` in `G` to a path `s_in :: liftVerts p ++ [s_out]` in `H`. -/
private def liftEssPath (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ)
    (p : List (Fin adj.length)) : List (Fin (essentialNetwork adj ts v).length) :=
  essSrcNode adj ts v :: (liftVerts adj ts v p ++ [essSinkNode adj ts v])

private theorem mem_liftVerts {l : List (Fin adj.length)}
    {z : Fin (essentialNetwork adj ts v).length} (hz : z ∈ liftVerts adj ts v l) :
    ∃ x ∈ l, z = essInNode adj ts v x ∨ z = essOutNode adj ts v x := by
  induction l with
  | nil => simp only [liftVerts, List.not_mem_nil] at hz
  | cons a rest ih =>
    simp only [liftVerts, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz'
    · exact ⟨a, List.mem_cons_self, .inl rfl⟩
    · exact ⟨a, List.mem_cons_self, .inr rfl⟩
    · obtain ⟨x, hx, hxz⟩ := ih hz'
      exact ⟨x, List.mem_cons_of_mem a hx, hxz⟩

private theorem nodup_liftVerts {l : List (Fin adj.length)} (hnd : l.Nodup) :
    (liftVerts adj ts v l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨ha_nm, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [liftVerts, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨essInNode_ne_essOutNode a a, fun h => ?_⟩, fun h => ?_, ih hnd'⟩
    · obtain ⟨x, hx, heq | heq⟩ := mem_liftVerts h
      · exact ha_nm (essInNode_injective heq ▸ hx)
      · exact essInNode_ne_essOutNode a x heq
    · obtain ⟨x, hx, heq | heq⟩ := mem_liftVerts h
      · exact essInNode_ne_essOutNode x a heq.symm
      · exact ha_nm (essOutNode_injective heq ▸ hx)

private theorem nodup_liftEssPath {p : List (Fin adj.length)} (hnd : p.Nodup) :
    (liftEssPath adj ts v p).Nodup := by
  unfold liftEssPath
  refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨nodup_liftVerts hnd,
    List.nodup_singleton _, fun z hz w hw heq => ?_⟩⟩
  · rw [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨x, _, heq | heq⟩ := mem_liftVerts h
      · exact essInNode_ne_essSrcNode x heq.symm
      · exact essOutNode_ne_essSrcNode x heq.symm
    · exact essSrcNode_ne_essSinkNode h
  · rw [List.mem_singleton] at hw
    subst hw
    subst heq
    obtain ⟨x, _, heq | heq⟩ := mem_liftVerts hz
    · exact essInNode_ne_essSinkNode x heq.symm
    · exact essOutNode_ne_essSinkNode x heq.symm

private theorem liftVerts_arcs_spec {l : List (Fin adj.length)} {t : Fin adj.length}
    (hlast : l.getLast? = some t) (ht : t ∈ terminalSetOf adj.length ts)
    (hchain : l.IsChain (graphOf adj).Adj) :
    ∀ e ∈ pathArcs (liftVerts adj ts v l ++ [essSinkNode adj ts v]),
      (∃ x ∈ l, e = (essInNode adj ts v x, essOutNode adj ts v x)) ∨
        ts.length + 1 ≤ entry (essentialNetwork adj ts v) e.1 e.2 := by
  induction l with
  | nil => simp only [List.getLast?_nil, reduceCtorEq] at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      intro e he
      simp only [liftVerts, List.cons_append, List.nil_append, pathArcs_cons_cons,
        pathArcs_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact .inl ⟨a, List.mem_cons_self, rfl⟩
      · exact .inr (K_le_entry_out_sink ht)
    | cons b rest' =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      have hlast' : (b :: rest').getLast? = some t := by
        simpa only [List.getLast?_cons_cons] using hlast
      intro e he
      rw [liftVerts, List.cons_append, List.cons_append, pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | he1
      · exact .inl ⟨a, List.mem_cons_self, rfl⟩
      · rw [liftVerts, List.cons_append, List.cons_append, pathArcs_cons_cons, List.mem_cons] at he1
        rcases he1 with rfl | he2
        · exact .inr (K_le_entry_out_in hab)
        · have he' : e ∈ pathArcs (liftVerts adj ts v (b :: rest') ++ [essSinkNode adj ts v]) := by
            rw [liftVerts, List.cons_append, List.cons_append]
            exact he2
          rcases ih hlast' hchain' e he' with ⟨x, hx, rfl⟩ | hcap
          · exact .inl ⟨x, List.mem_cons_of_mem a hx, rfl⟩
          · exact .inr hcap

private theorem liftEssPath_spec {p : List (Fin adj.length)} {t : Fin adj.length}
    (hp : IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v t p) :
    let q := liftEssPath adj ts v p
    q.Nodup ∧ q.head? = some (essSrcNode adj ts v) ∧ q.getLast? = some (essSinkNode adj ts v) ∧
      ∀ e ∈ pathArcs q,
        (∃ x ∈ p, x ≠ v ∧ e = (essInNode adj ts v x, essOutNode adj ts v x)) ∨
          ts.length + 1 ≤ entry (essentialNetwork adj ts v) e.1 e.2 := by
  obtain ⟨ht, ⟨hnd, hhead, hlast, hchain⟩, _⟩ := hp
  rcases p with _ | ⟨a, rest⟩
  · simp only [List.head?_nil, reduceCtorEq] at hhead
  have ha : a = v := by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hhead
  subst a
  refine ⟨nodup_liftEssPath hnd, rfl, ?_, ?_⟩
  · unfold liftEssPath
    rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · intro e he
    rw [liftEssPath, liftVerts, List.cons_append, List.cons_append, pathArcs_cons_cons,
      List.mem_cons] at he
    rcases he with rfl | he'
    · exact .inr (by rw [entry_src_in_v])
    · have he'' : e ∈ pathArcs (liftVerts adj ts v (v :: rest) ++ [essSinkNode adj ts v]) := by
        rw [liftVerts, List.cons_append, List.cons_append]
        exact he'
      rcases liftVerts_arcs_spec hlast ht hchain e he'' with ⟨x, hx, rfl⟩ | hcap
      · by_cases hxv : x = v
        · subst hxv
          exact .inr (by rw [entry_in_out_self]; simp only [↓reduceIte, le_refl])
        · exact .inl ⟨x, hx, hxv, rfl⟩
      · exact .inr hcap

/-- If the split arc `(x_in, x_out)` for `x ≠ v` lies on the lifted path `liftEssPath (P a)`,
then `x ∈ P a`. -/
private theorem mem_of_split_arc_mem_liftEssPath {x : Fin adj.length} {p : List (Fin adj.length)}
    {t : Fin adj.length} (hp : IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v t p)
    (hxv : x ≠ v) (harc : (essInNode adj ts v x, essOutNode adj ts v x) ∈
      pathArcs (liftEssPath adj ts v p)) :
    x ∈ p := by
  obtain ⟨_, _, _, hspec⟩ := liftEssPath_spec hp
  rcases hspec _ harc with ⟨xa, hxa, _, heq⟩ | hK'
  · exact essInNode_injective (Prod.mk.inj heq).1 ▸ hxa
  · rw [entry_in_out_self, ite_eq_right hxv] at hK'
    have hpos : 0 < ts.length :=
      List.length_pos_of_mem (mem_terminalSetOf_iff'.mp hp.mem_terminals)
    omega

/-- Summing indicator flows along lifted internally disjoint terminal paths respects the
capacities of `essentialNetwork adj ts v`. -/
private theorem liftedPaths_le_cap {r : ℕ} {P : Fin r → List (Fin adj.length)}
    (hP : IsDisjointTerminalPaths (graphOf adj) (terminalSetOf adj.length ts) v P)
    (u w : Fin (essentialNetwork adj ts v).length) :
    (Finset.univ.filter fun i : Fin r => (u, w) ∈ pathArcs (liftEssPath adj ts v (P i))).card ≤
      entry (essentialNetwork adj ts v) u w := by
  have hr_le : r ≤ ts.length + 1 :=
    (hP.card_le_card_terminals.trans (card_terminalSetOf_le_length adj.length ts)).trans
      (Nat.le_succ _)
  by_cases hne : (Finset.univ.filter fun i : Fin r =>
      (u, w) ∈ pathArcs (liftEssPath adj ts v (P i))).Nonempty
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨ti, hti⟩ := hP.isTerminalPath i
    obtain ⟨_, _, _, harc⟩ := liftEssPath_spec hti
    rcases harc (u, w) (Finset.mem_filter.mp hi).2 with ⟨x, _, hxv, heq⟩ | hK
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [entry_in_out_self, ite_eq_right hxv]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      obtain ⟨ta, hta⟩ := hP.isTerminalPath a
      obtain ⟨tb, htb⟩ := hP.isTerminalPath b
      exact hxv (hP.eq_of_mem hab x
        (mem_of_split_arc_mem_liftEssPath hta hxv (Finset.mem_filter.mp ha).2)
        (mem_of_split_arc_mem_liftEssPath htb hxv (Finset.mem_filter.mp hb).2))
    · have hle_r : (Finset.univ.filter fun i : Fin r =>
          (u, w) ∈ pathArcs (liftEssPath adj ts v (P i))).card ≤ r :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)
      exact hle_r.trans (hr_le.trans hK)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.card_empty, Nat.zero_le]

/-- Lifting `r` internally disjoint terminal paths yields a flow of value `r` in
`essentialNetwork adj ts v`. -/
private theorem exists_flow_of_isDisjointTerminalPaths
    {r : ℕ} {P : Fin r → List (Fin adj.length)}
    (hP : IsDisjointTerminalPaths (graphOf adj) (terminalSetOf adj.length ts) v P)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1) :
    ∃ g : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow, g.value = (r : ℤ) := by
  have hs_eq : s = essSrcNode adj ts v := Fin.ext hs
  have ht_eq : t = essSinkNode adj ts v := Fin.ext ht
  let Q : Fin r → List (Fin (essentialNetwork adj ts v).length) :=
    fun i => liftEssPath adj ts v (P i)
  let gFun (u w : Fin (essentialNetwork adj ts v).length) : ℕ :=
    (Finset.univ.filter fun i : Fin r => (u, w) ∈ pathArcs (Q i)).card
  have hnet : ∀ z, (∑ w, ((gFun z w : ℤ) - (gFun w z : ℤ))) =
      (r : ℤ) * ((if s = z then (1 : ℤ) else 0) - (if t = z then 1 else 0)) := fun z => by
    have hcast : ∀ u w, (gFun u w : ℤ) =
        ∑ i : Fin r, if (u, w) ∈ pathArcs (Q i) then (1 : ℤ) else 0 := fun u w => by
      simp only [gFun, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp only [hcast, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin r,
        (∑ w, ((if (z, w) ∈ pathArcs (Q i) then (1 : ℤ) else 0) -
          (if (w, z) ∈ pathArcs (Q i) then 1 else 0))) =
        (if s = z then (1 : ℤ) else 0) - (if t = z then 1 else 0) := fun i => by
      obtain ⟨ti, hti⟩ := hP.isTerminalPath i
      obtain ⟨hnd, hhead, hlast, _⟩ := liftEssPath_spec hti
      exact sum_pathArcs_sign hnd (hs_eq.symm ▸ hhead) (ht_eq.symm ▸ hlast) z
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let g : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow :=
    { toFun := gFun
      le_cap := liftedPaths_le_cap hP
      conserve := fun z hzs hzt => by
        have hsz : s ≠ z := hzs.symm
        have htz : t ≠ z := hzt.symm
        have hz := hnet z
        rw [ite_eq_right hsz, ite_eq_right htz, sub_self, mul_zero,
          Finset.sum_sub_distrib] at hz
        have heq : ((∑ u, gFun u z : ℕ) : ℤ) = ((∑ w, gFun z w : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Nat.cast_sum]; omega
        exact Int.ofNat.inj heq }
  refine ⟨g, ?_⟩
  rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub]
  have hts : t ≠ s := fun h => essSrcNode_ne_essSinkNode (hs_eq.symm.trans (h.symm.trans ht_eq))
  have hs_net := hnet s
  rw [ite_eq_left rfl, ite_eq_right hts, sub_zero, mul_one] at hs_net
  exact hs_net

end PathsToFlow

section FlowToPaths

variable {adj : List (List ℕ)} {ts : List ℕ} {v : Fin adj.length}

/-- Prepends a non-terminal `x` onto an unwrapped terminal path `p'` starting at an out-neighbour
`y`, extending the split-arc and membership witnesses along `essInNode x :: essOutNode x :: q'`. -/
private theorem unwrap_ess_cons_step {x y t : Fin adj.length} {p' : List (Fin adj.length)}
    {rest'' : List (Fin (essentialNetwork adj ts v).length)}
    (hxT : x ∉ terminalSetOf adj.length ts) (hxy : (graphOf adj).Adj x y)
    (hx_nm : essInNode adj ts v x ∉ essOutNode adj ts v x :: essInNode adj ts v y :: rest'')
    (hp' : IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) y t p')
    (hp'arc : ∀ z ∈ p',
      (essInNode adj ts v z, essOutNode adj ts v z) ∈ pathArcs (essInNode adj ts v y :: rest''))
    (hp'in : ∀ z ∈ p', essInNode adj ts v z ∈ essInNode adj ts v y :: rest'') :
    IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) x t (x :: p') ∧
      (∀ z ∈ x :: p', (essInNode adj ts v z, essOutNode adj ts v z) ∈
        pathArcs (essInNode adj ts v x :: essOutNode adj ts v x ::
          essInNode adj ts v y :: rest'')) ∧
      (∀ z ∈ x :: p', essInNode adj ts v z ∈
        essInNode adj ts v x :: essOutNode adj ts v x :: essInNode adj ts v y :: rest'') := by
  obtain ⟨ht, ⟨hp'nd, hp'head, hp'last, hp'chain⟩, hp'drop⟩ := hp'
  have hx_nmp' : x ∉ p' := fun h => hx_nm (List.mem_cons_of_mem _ (hp'in x h))
  have hp'ne : p' ≠ [] := fun h => by simp only [h, List.head?_nil, reduceCtorEq] at hp'head
  have hchain_xp' : (x :: p').IsChain (graphOf adj).Adj := by
    rcases p' with _ | ⟨y', ys⟩
    · exact absurd rfl hp'ne
    simp only [List.head?_cons, Option.some.injEq] at hp'head; subst hp'head
    exact List.isChain_cons_cons.mpr ⟨hxy, hp'chain⟩
  refine ⟨⟨ht, ⟨List.nodup_cons.mpr ⟨hx_nmp', hp'nd⟩, rfl,
    by rw [List.getLast?_cons_of_ne_nil hp'ne, hp'last], hchain_xp'⟩, fun z hz => ?_⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [List.dropLast_cons_of_ne_nil hp'ne] at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hxT
    · exact hp'drop z hz'
  · rcases List.mem_cons.mp hz with rfl | hz'
    · simp only [pathArcs_cons_cons, List.mem_cons, true_or]
    · simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr (.inr (hp'arc z hz'))
  · rcases List.mem_cons.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hp'in z hz'))

/-- Unwraps a simple positive-capacity path from `x_in` to `s_out` in `essentialNetwork adj ts v`
into a terminal path starting at `x` in `G`. -/
private theorem unwrap_ess_from_in (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ t ∈ ts, adj.getD t [] = []) (hts_lt : ∀ t ∈ ts, t < adj.length) :
    ∀ {m : ℕ} {q : List (Fin (essentialNetwork adj ts v).length)} {x : Fin adj.length},
      q.length ≤ m → q.Nodup → q.head? = some (essInNode adj ts v x) →
      q.getLast? = some (essSinkNode adj ts v) →
      (∀ e ∈ pathArcs q, 0 < entry (essentialNetwork adj ts v) e.1 e.2) →
      ∃ p : List (Fin adj.length),
        (∃ t, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) x t p) ∧
        (∀ y ∈ p, (essInNode adj ts v y, essOutNode adj ts v y) ∈ pathArcs q) ∧
        (∀ y ∈ p, essInNode adj ts v y ∈ q)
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
      exact absurd hlast (essInNode_ne_essSinkNode x)
    obtain rfl : b = essOutNode adj ts v x := pos_entry_from_in
      (harcs (essInNode adj ts v x, b) (by simp only [pathArcs_cons_cons, List.mem_cons, true_or]))
    rcases rest' with _ | ⟨c, rest''⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast (essOutNode_ne_essSinkNode x)
    have hbc := harcs (essOutNode adj ts v x, c)
      (by simp only [pathArcs_cons_cons, List.mem_cons, true_or, or_true])
    rcases pos_entry_from_out hadj hterm hbc with ⟨hxT, rfl⟩ | ⟨hxT, y, rfl, hxy⟩
    · cases rest'' with
      | nil =>
        exact ⟨[x], ⟨x, hxT, ⟨List.nodup_singleton x, rfl, rfl, List.isChain_singleton x⟩,
          fun _ h => by simp only [List.dropLast_singleton, List.not_mem_nil] at h⟩,
          fun _ hy => by
            rw [List.mem_singleton.mp hy]; simp only [pathArcs_cons_cons, List.mem_cons, true_or],
          fun _ hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self⟩
      | cons d rest''' =>
        exact absurd (harcs (essSinkNode adj ts v, d)
          (by simp only [pathArcs_cons_cons, List.mem_cons, true_or, or_true]))
          (not_pos_entry_from_sink hts_lt d)
    · obtain ⟨hx_nm, hnd1⟩ := List.nodup_cons.mp hnd; obtain ⟨_, hnd2⟩ := List.nodup_cons.mp hnd1
      have hlen' : (essInNode adj ts v y :: rest'').length ≤ m := by
        simp only [List.length_cons] at hlen ⊢; omega
      obtain ⟨p', ⟨t, hp'⟩, hp'arc, hp'in⟩ := unwrap_ess_from_in hadj hterm hts_lt hlen' hnd2 rfl
        (by simpa only [List.getLast?_cons_cons] using hlast) fun e he =>
          harcs e (by simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr (.inr he))
      obtain ⟨htp, harc', hin'⟩ := unwrap_ess_cons_step hxT hxy hx_nm hp' hp'arc hp'in
      exact ⟨x :: p', ⟨t, htp⟩, harc', hin'⟩

private theorem unwrap_ess_from_src (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ t ∈ ts, adj.getD t [] = []) (hts_lt : ∀ t ∈ ts, t < adj.length)
    {q : List (Fin (essentialNetwork adj ts v).length)}
    (hnd : q.Nodup) (hhead : q.head? = some (essSrcNode adj ts v))
    (hlast : q.getLast? = some (essSinkNode adj ts v))
    (harcs : ∀ e ∈ pathArcs q, 0 < entry (essentialNetwork adj ts v) e.1 e.2) :
    ∃ p : List (Fin adj.length),
      (∃ t, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v t p) ∧
      ∀ y ∈ p, (essInNode adj ts v y, essOutNode adj ts v y) ∈ pathArcs q := by
  rcases q with _ | ⟨a, rest⟩
  · simp only [List.head?_nil, reduceCtorEq] at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rcases rest with _ | ⟨b, rest'⟩
  · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd hlast essSrcNode_ne_essSinkNode
  have hab : 0 < entry (essentialNetwork adj ts v) (essSrcNode adj ts v) b :=
    harcs (essSrcNode adj ts v, b) (by simp only [pathArcs_cons_cons, List.mem_cons, true_or])
  obtain rfl : b = essInNode adj ts v v := pos_entry_from_src hab
  obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
  have hlast' : (essInNode adj ts v v :: rest').getLast? = some (essSinkNode adj ts v) := by
    simpa only [List.getLast?_cons_cons] using hlast
  have harcs' : ∀ e ∈ pathArcs (essInNode adj ts v v :: rest'),
      0 < entry (essentialNetwork adj ts v) e.1 e.2 := fun e he =>
    harcs e (by simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr he)
  obtain ⟨p, hp, harc, _⟩ := unwrap_ess_from_in hadj hterm hts_lt le_rfl hnd' rfl hlast' harcs'
  exact ⟨p, hp, fun y hy => by
    simp only [pathArcs_cons_cons, List.mem_cons]; exact .inr (harc y hy)⟩

private theorem flow_value_le_terminalConnectivity
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ t ∈ ts, adj.getD t [] = []) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    (f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow) :
    f.value ≤ (terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v : ℤ) := by
  have hs_eq : s = essSrcNode adj ts v := Fin.ext hs
  have ht_eq : t = essSinkNode adj ts v := Fin.ext ht
  obtain ⟨Q, hQ, hcount⟩ := f.exists_flowPaths
  have hunwrap : ∀ i : Fin f.value.toNat,
      ∃ p : List (Fin adj.length),
        (∃ w, IsTerminalPath (graphOf adj) (terminalSetOf adj.length ts) v w p) ∧
        ∀ y ∈ p, (essInNode adj ts v y, essOutNode adj ts v y) ∈ pathArcs (Q i) := by
    intro i
    obtain ⟨hnd, hhead, hlast, hpos⟩ := hQ i
    exact unwrap_ess_from_src hadj hterm hts_lt hnd (hs_eq ▸ hhead) (ht_eq ▸ hlast) fun e he =>
      lt_of_lt_of_le (hpos e he) (f.le_cap e.1 e.2)
  choose P hP_term hP_arc using hunwrap
  have hdisj_eq : Pairwise fun i j => ∀ x ∈ P i, x ∈ P j → x = v := by
    intro i j hij x hxi hxj
    by_contra hxv
    have h2 : 1 < (Finset.univ.filter fun l =>
        (essInNode adj ts v x, essOutNode adj ts v x) ∈ pathArcs (Q l)).card :=
      Finset.one_lt_card.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_arc i x hxi⟩,
         j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_arc j x hxj⟩, hij⟩
    have hle := (hcount (essInNode adj ts v x) (essOutNode adj ts v x)).trans
      (f.le_cap (essInNode adj ts v x) (essOutNode adj ts v x))
    dsimp only [MaxFlow.network] at hle
    rw [entry_in_out_self, ite_eq_right hxv] at hle
    exact Nat.not_lt.mpr hle h2
  have hends_ne : Pairwise fun i j => (P i).getLast? ≠ (P j).getLast? := by
    intro i j hij hlast
    obtain ⟨wi, hwiT, ⟨_, _, hli, _⟩, _⟩ := hP_term i
    have hlj : (P j).getLast? = some wi := hlast.symm.trans hli
    have hEq : wi = v := hdisj_eq hij wi (List.mem_of_getLast? hli) (List.mem_of_getLast? hlj)
    exact hv (mem_terminalSetOf_iff'.mp (hEq ▸ hwiT))
  have hle_nat : f.value.toNat ≤
      terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v :=
    IsDisjointTerminalPaths.le_terminalConnectivity ⟨hP_term, hends_ne, hdisj_eq⟩
  omega

end FlowToPaths

/-- Second paragraph of the proof of Proposition 3.2: every maximum flow `f` in
`essentialNetwork adj ts v` from `s_in = 2n` to `s_out = 2n + 1` has value equal to the terminal
connectivity `κ_G(v)` (`terminalConnectivity`). -/
theorem isMaxFlow_value_eq_terminalConnectivity
    {adj : List (List ℕ)} {ts : List ℕ} {v : Fin adj.length}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ t ∈ ts, adj.getD t [] = []) (hts_lt : ∀ t ∈ ts, t < adj.length)
    (hv : (v : ℕ) ∉ ts)
    {s t : Fin (essentialNetwork adj ts v).length}
    (hs : (s : ℕ) = 2 * adj.length) (ht : (t : ℕ) = 2 * adj.length + 1)
    {f : (MaxFlow.network (essentialNetwork adj ts v) s t).Flow}
    (hf : f.IsMaxFlow) :
    f.value = (terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v : ℤ) := by
  have hle : f.value ≤ (terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v : ℤ) :=
    flow_value_le_terminalConnectivity hadj hterm hts_lt hv hs ht f
  obtain ⟨P, hP⟩ :=
    exists_isDisjointTerminalPaths_terminalConnectivity (graphOf adj)
      (terminalSetOf adj.length ts) v
  obtain ⟨g, hg⟩ := exists_flow_of_isDisjointTerminalPaths hP hs ht
  have hge : (terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v : ℤ) ≤ f.value :=
    hg ▸ hf g
  omega

end Papers.arxiv_2608_30945.Algorithm

end
