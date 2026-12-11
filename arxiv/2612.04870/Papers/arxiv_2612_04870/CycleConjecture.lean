module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Ilic, "A sharp lower bound for
   line graphs and counterexamples to two claw-free Randic conjectures", arXiv:2612.04870 (v1),
   https://arxiv.org/abs/2612.04870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_04870.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Conjecture 1.1 and Remark 2.2

Theorem 1.4 implies Conjecture 1.1 of Zhang and Wu: a connected graph `G` of order `n ≥ 3` with
`δ(G) ≥ 2` satisfies `R(L(G)) ≥ R(G)`, with equality iff `G ≅ C_n`. The only extra ingredient is
that a connected graph in which every component is a cycle is isomorphic to `C_n`.

Remark 2.2: the hypothesis `δ(G) ≥ 2` cannot be dropped, since `R(K_{1,3}) = √3 > 3/2 =
R(L(K_{1,3}))`.

## Main declarations

- `nonempty_iso_cycleGraph_iff`: for connected `G` of order `n ≥ 3`, `G.IsCycles ↔ G ≅ C_n`.
- `conjecture_line`: Conjecture 1.1.
- `randic_star`, `randic_lineGraph_star`: Remark 2.2.

## Source correspondence

`arXiv:2612.04870v1`: Conjecture 1.1, the last sentence of Theorem 1.4, and Remark 2.2.
-/

public section

namespace Papers.arxiv_2612_04870

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : (cycleGraph n).degree v = 2 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cycleGraph_degree_three_le

omit [DecidableEq V] in
/-- Isomorphic graphs have equal degrees. -/
theorem degree_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (v : V) :
    H.degree (φ v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun w => ⟨φ.symm w, by
        have := w.prop; rw [mem_neighborSet] at this ⊢
        rw [← φ.map_adj_iff, φ.apply_symm_apply]; exact this⟩
      invFun := fun w => ⟨φ w, by
        have := w.prop; rw [mem_neighborSet] at this ⊢; exact φ.map_adj_iff.mpr this⟩
      left_inv := fun w => by simp
      right_inv := fun w => by simp }

omit [DecidableEq V] in
/-- An injective homomorphism between graphs of the same finite order, all of whose vertices have
degree `2`, is an isomorphism. -/
theorem iso_of_copy_of_two_regular {W : Type*} [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : Copy H G) (hcard : Fintype.card W = Fintype.card V) (hH : ∀ v, H.degree v = 2)
    (hG : ∀ v, G.degree v = 2) : Nonempty (H ≃g G) := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  refine ⟨⟨Equiv.ofBijective f hbij, fun {a b} => ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  refine ⟨fun h => ?_, fun h => f.toHom.map_adj h⟩
  have hsub : (H.neighborFinset a).map f.toEmbedding ⊆ G.neighborFinset (f a) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_neighborFinset _ _ _).mpr (f.toHom.map_adj ((mem_neighborFinset _ _ _).mp hy))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hH, hG])
  have hb : f b ∈ G.neighborFinset (f a) := (mem_neighborFinset _ _ _).mpr h
  rw [← heq] at hb
  obtain ⟨c, hc, hcb⟩ := Finset.mem_map.mp hb
  rw [show c = b from f.injective hcb] at hc
  exact (mem_neighborFinset _ _ _).mp hc

omit [DecidableEq V] in
/-- A connected graph of order `n ≥ 3` is isomorphic to `C_n` iff all its components are cycles
(equivalently, it is `2`-regular). -/
theorem nonempty_iso_cycleGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) ↔ ∀ v, G.degree v = 2 := by
  classical
  constructor
  · rintro ⟨φ⟩ v
    rw [← degree_iso φ v, cycleGraph_degree hn]
  · intro h2
    have hcyc : G.IsCycles := (isCycles_iff_degree_eq_two G fun v => (h2 v).ge).mpr h2
    obtain ⟨v⟩ := hG.nonempty
    have hne : (G.neighborSet v).Nonempty := by
      have : 0 < G.degree v := by rw [h2]; norm_num
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp this
      exact ⟨w, hw⟩
    obtain ⟨p, hp, hverts⟩ :=
      hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := G.connectedComponentMk v) rfl hne
    have hham : p.IsHamiltonianCycle := by
      rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
      refine ⟨hp, fun w => ?_⟩
      have : w ∈ p.toSubgraph.verts := by
        rw [hverts, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact hG.preconnected w v
      exact (Walk.mem_verts_toSubgraph p).mp this
    have hcont : cycleGraph (Fintype.card V) ⊑ G :=
      (cycleGraph_isContained_iff (by omega)).mpr ⟨v, p, hp, hham.length_eq⟩
    obtain ⟨f⟩ := hcont
    obtain ⟨φ⟩ := iso_of_copy_of_two_regular f (Fintype.card_fin _) (cycleGraph_degree hn) h2
    exact ⟨φ.symm⟩

/-- **Conjecture 1.1** (Zhang–Wu), proved in Theorem 1.4: if `G` is a connected graph of order
`n ≥ 3` with `δ(G) ≥ 2`, then `R(L(G)) ≥ R(G)`, with equality iff `G ≅ C_n`. -/
theorem conjecture_line (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) (hδ : ∀ v, 2 ≤ G.degree v) :
    randic G ≤ randic G.lineGraph ∧
      (randic G.lineGraph = randic G ↔ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  obtain ⟨h1, h2, h3, h4⟩ := line_graph_chain G hδ
  refine ⟨by linarith, ?_⟩
  rw [randic_lineGraph_eq_randic_iff G hδ, isCycles_iff_degree_eq_two G hδ,
    nonempty_iso_cycleGraph_iff G hG hn]

/-! ### Remark 2.2 -/

/-- The star `K_{1,3}`. -/
abbrev star3 : SimpleGraph (Fin 1 ⊕ Fin 3) := completeBipartiteGraph (Fin 1) (Fin 3)

/-- Decidable adjacency for `K_{1,3}` (scoped, to avoid a global instance). -/
scoped instance star3DecidableAdj : DecidableRel star3.Adj := fun u v => by
  unfold star3 completeBipartiteGraph; infer_instance

theorem star3_degree_center (a : Fin 1) : star3.degree (.inl a) = 3 := by revert a; decide

theorem star3_degree_leaf (b : Fin 3) : star3.degree (.inr b) = 1 := by revert b; decide

/-- **Remark 2.2**, first half: `R(K_{1,3}) = √3`. -/
theorem randic_star : randic star3 = Real.sqrt 3 := by
  have h := two_mul_randic star3
  have hterm : ∀ u, ∀ v ∈ star3.neighborFinset u,
      1 / Real.sqrt ((star3.degree u : ℝ) * star3.degree v) = 1 / Real.sqrt 3 := by
    intro u v hv
    rw [mem_neighborFinset] at hv
    rcases u with a | b <;> rcases v with c | d <;>
      simp_all [star3_degree_center, star3_degree_leaf]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl (hterm u)] at h
  simp only [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
    Fintype.sum_sum_type, star3_degree_center, star3_degree_leaf, Finset.card_univ,
    Fintype.card_fin] at h
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have h6 : 2 * randic star3 = 6 / Real.sqrt 3 := by
    rw [h]; push_cast; ring
  rw [eq_div_iff hpos.ne'] at h6
  nlinarith

/-- Every edge of `K_{1,3}` has degree `3 + 1 - 2 = 2` in `L(K_{1,3})`. -/
theorem star3_lineGraph_degree (e : star3.edgeSet) : star3.lineGraph.degree e = 2 := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with
  | h u v =>
    have hadj : star3.Adj u v := star3.mem_edgeSet.mp he'
    have h := lineGraph_degree_eq star3 ⟨s(u, v), he'⟩ rfl
    have huv : (star3.degree u : ℝ) + star3.degree v = 4 := by
      rcases u with a | b <;> rcases v with c | d
      · simp at hadj
      · rw [star3_degree_center, star3_degree_leaf]; norm_num
      · rw [star3_degree_leaf, star3_degree_center]; norm_num
      · simp at hadj
    exact_mod_cast (by linarith : (star3.lineGraph.degree ⟨s(u, v), he'⟩ : ℝ) = 2)

theorem card_edgeSet_star3 : Fintype.card star3.edgeSet = 3 := by
  have h := sum_degrees_eq_twice_card_edges star3
  simp only [Fintype.sum_sum_type, star3_degree_center, star3_degree_leaf, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← edgeFinset_card]
  omega

/-- **Remark 2.2**, second half: `R(L(K_{1,3})) = 3/2` (here `δ(K_{1,3}) = 1`), so
`R(K_{1,3}) = √3 > 3/2 = R(L(K_{1,3}))` and the hypothesis `δ(G) ≥ 2` of Theorem 1.4 cannot be
dropped. -/
theorem randic_lineGraph_star :
    randic star3.lineGraph = 3 / 2 ∧ randic star3.lineGraph < randic star3 := by
  have h := two_mul_degreeEdgeSum_of_regular star3.lineGraph star3_lineGraph_degree
    (fun a b => 1 / Real.sqrt ((a : ℝ) * b)) (fun a b => by rw [mul_comm])
  rw [card_edgeSet_star3] at h
  have h4 : Real.sqrt ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 := by
    rw [show ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h4] at h
  have hR : randic star3.lineGraph = 3 / 2 := by
    rw [randic]; push_cast at h; linarith
  refine ⟨hR, ?_⟩
  rw [hR, randic_star]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- The hypotheses of Theorem 1.4 / Conjecture 1.1 are satisfiable: `K_3` is connected, has
order `3` and minimum degree `2`. -/
theorem conjecture_line_hyps_nonvacuous :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ 3 ≤ Fintype.card (Fin 3) ∧
      ∀ v, 2 ≤ (⊤ : SimpleGraph (Fin 3)).degree v :=
  ⟨connected_top, by simp, fun v => by
    have := complete_graph_degree (V := Fin 3) v
    simp only [Fintype.card_fin] at this
    exact this.ge⟩

end Papers.arxiv_2612_04870
