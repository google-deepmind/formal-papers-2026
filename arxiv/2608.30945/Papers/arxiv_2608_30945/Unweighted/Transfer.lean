/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Graph
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Unweighted.Critical

/-!
# Transfer of criticality (Claim 4.14.1 and Lemma 4.14)

Formalizes Lemma 4.14 (Transfer of criticality) and Claim 4.14.1 from Section 4.3 of the paper:

* `IsMatchingWithSecondary`: a matching `M = {(p t, t) : t ∈ T}` saturating `T` together with a
  secondary edge `e_t = (p t, q t)` distinct from `(p t, t)` for every `t ∈ T`.
* `claim_4_14_1`: if `e_{t_i}` is critical for assigning `v` to `t` and `e_{t_j}` is critical for
  assigning `v` to `t_i`, then the connectivity of `v` is `κ_G(v) - 1` in each of `G ∖ e_{t_i}`,
  `G ∖ e_{t_j}`, and `G ∖ {e_{t_i}, e_{t_j}}`.
* `lemma_4_14`: under the same hypotheses, `e_{t_j}` is also critical for assigning `v` to `t`,
  proved via the union and intersection of the tightest minimum cuts in `G ∖ e_{t_i}` and
  `G ∖ e_{t_j}`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- A matching `M = {(p t, t) : t ∈ T}` saturating `T` together with secondary edges
`e_t = (p t, q t)` distinct from `(p t, t)` for every `t ∈ T` (Section 4.1). -/
structure IsMatchingWithSecondary (G : Digraph V) (T : Finset V) (p q : V → V) : Prop where
  /-- Distinct terminals are matched to distinct vertices. -/
  injOn : Set.InjOn p ↑T
  /-- Every terminal `t ∈ T` receives its matching edge `(p t, t)`. -/
  adj_matching : ∀ t ∈ T, G.Adj (p t) t
  /-- Every matched vertex `p t` has its secondary edge `(p t, q t)`. -/
  adj_secondary : ∀ t ∈ T, G.Adj (p t) (q t)
  /-- Each secondary edge `(p t, q t)` is distinct from the matching edge `(p t, t)`. -/
  secondary_ne : ∀ t ∈ T, q t ≠ t

/-- The conclusion of Claim 4.14.1: `κ_H(v) = κ_{G_i}(v) = κ_{G_j}(v) = κ_G(v) - 1`, expressed
without natural-number subtraction. -/
structure AllConnsEqualSpec (G : Digraph V) (T : Finset V) (p q : V → V) (t_i t_j v : V) :
    Prop where
  /-- `κ_H(v) + 1 = κ_G(v)` where `H = G ∖ {e_{t_i}, e_{t_j}}`. -/
  conn_H : terminalConnectivity (deleteEdge (deleteEdge G (p t_j) (q t_j)) (p t_i) (q t_i))
    T v + 1 = terminalConnectivity G T v
  /-- `κ_{G_i}(v) + 1 = κ_G(v)` where `G_i = G ∖ e_{t_i}`. -/
  conn_Gi : terminalConnectivity (deleteEdge G (p t_i) (q t_i)) T v + 1 =
    terminalConnectivity G T v
  /-- `κ_{G_j}(v) + 1 = κ_G(v)` where `G_j = G ∖ e_{t_j}`. -/
  conn_Gj : terminalConnectivity (deleteEdge G (p t_j) (q t_j)) T v + 1 =
    terminalConnectivity G T v

/-- **Claim 4.14.1** (Section 4.3): if `e_{t_i}` is critical for assigning `v` to `t` and `e_{t_j}`
is critical for assigning `v` to `t_i`, then the terminal connectivity of `v` equals `κ_G(v) - 1`
in each of `G ∖ e_{t_i}`, `G ∖ e_{t_j}`, and `G ∖ {e_{t_i}, e_{t_j}}`. -/
theorem claim_4_14_1 [DecidableEq V] {G : Digraph V} {T : Finset V} {p q : V → V}
    (hM : IsMatchingWithSecondary G T p q) {t_i t_j v t : V} (hi : t_i ∈ T) (hj : t_j ∈ T)
    (hcrit_i : IsCritical G T (p t_i) (q t_i) v t)
    (hcrit_j : IsCritical G T (p t_j) (q t_j) v t_i) :
    AllConnsEqualSpec G T p q t_i t_j v := by
  let G_j := deleteEdge G (p t_j) (q t_j)
  let H := deleteEdge G_j (p t_i) (q t_i)
  have hGi : terminalConnectivity (deleteEdge G (p t_i) (q t_i)) T v + 1 =
      terminalConnectivity G T v := hcrit_i.connectivity_deleteEdge
  have hGj : terminalConnectivity G_j T v + 1 = terminalConnectivity G T v :=
    hcrit_j.connectivity_deleteEdge
  have hadj_Gj : G_j.Adj (p t_i) t_i := by
    refine ⟨hM.adj_matching t_i hi, fun ⟨hp, hq⟩ => ?_⟩
    have hEq : t_i = t_j := hM.injOn hi hj hp
    exact hM.secondary_ne t_j hj (hq.symm.trans hEq)
  have hH_ge : terminalConnectivity G_j T v ≤ terminalConnectivity H T v :=
    terminalConnectivity_deleteEdge_ge_of_not_essential hcrit_j.left.not_mem hi hadj_Gj
      (hM.secondary_ne t_i hi) hcrit_j.right
  have hH_le : terminalConnectivity H T v ≤ terminalConnectivity G_j T v :=
    terminalConnectivity_mono_adj (G₁ := H) (G₂ := G_j) (fun _ _ h => h.left) T v
  have hH_eq : terminalConnectivity H T v = terminalConnectivity G_j T v := le_antisymm hH_le hH_ge
  exact ⟨hH_eq.symm ▸ hGj, hGi, hGj⟩

/-! ### Private helpers for Lemma 4.14 -/

/-- A cut separating `v` from `T` in a supergraph also separates `v` from `T` in any subgraph. -/
private theorem separates_mono {G₁ G₂ : Digraph V} (hsub : ∀ x y, G₁.Adj x y → G₂.Adj x y)
    {T : Finset V} {v : V} {C : Cut V} (hC : C.Separates G₂ T v) :
    C.Separates G₁ T v :=
  ⟨hC.disjoint_LS, hC.disjoint_LR, hC.disjoint_SR, hC.cover, hC.mem_R, hC.disjoint_T_R,
    fun x hxR y hyL hxy => hC.no_edge x hxR y hyL (hsub x y hxy)⟩

/-- Edge deletions commute. -/
private theorem deleteEdge_comm (G : Digraph V) (a₁ b₁ a₂ b₂ : V) :
    deleteEdge (deleteEdge G a₁ b₁) a₂ b₂ = deleteEdge (deleteEdge G a₂ b₂) a₁ b₁ := by
  ext x y
  simp only [deleteEdge]
  tauto

/-- In the contradiction setup of Lemma 4.14, both secondary endpoints `q t_i` and `q t_j` lie in
the left side of `C_i ∩ C_j`, hence `q t_i ∈ L(C_j)` and `q t_j ∈ L(C_i)`. -/
private theorem secondary_heads_mem_left [Finite V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {p q : V → V} {t_i t_j v t : V}
    (ht : t ∈ T) (hi : t_i ∈ T)
    (hnot_t_Gi : ¬IsEssential (deleteEdge G (p t_i) (q t_i)) T t v)
    (hnot_ti_Gj : ¬IsEssential (deleteEdge G (p t_j) (q t_j)) T t_i v)
    {C_i C_j : Cut V}
    (hCiH : C_i.IsMinCut (deleteEdge (deleteEdge G (p t_j) (q t_j)) (p t_i) (q t_i)) T v)
    (hCjH : C_j.IsMinCut (deleteEdge (deleteEdge G (p t_j) (q t_j)) (p t_i) (q t_i)) T v)
    (hconn_i : terminalConnectivity (deleteEdge (deleteEdge G (p t_j) (q t_j)) (p t_i) (q t_i))
      T v = terminalConnectivity (deleteEdge G (p t_i) (q t_i)) T v)
    (hconn_j : terminalConnectivity (deleteEdge (deleteEdge G (p t_j) (q t_j)) (p t_i) (q t_i))
      T v = terminalConnectivity (deleteEdge G (p t_j) (q t_j)) T v)
    (ht_Cj : t ∈ C_j.S) (hti_Ci : t_i ∈ C_i.S) :
    q t_i ∈ C_j.L ∧ q t_j ∈ C_i.L := by
  have := Fintype.ofFinite V
  let G_i := deleteEdge G (p t_i) (q t_i)
  let G_j := deleteEdge G (p t_j) (q t_j)
  let H := deleteEdge G_j (p t_i) (q t_i)
  have hInter : (C_i.inter C_j).IsMinCut H T v := (corollary_2_7 hCiH hCjH).left
  have ht_inter_S : t ∈ (C_i.inter C_j).S := by
    refine hInter.left.mem_S_iff.mpr ⟨?_, Finset.disjoint_left.mp hInter.left.disjoint_T_R ht⟩
    intro htL
    exact (hCjH.left.mem_S_iff.mp ht_Cj).left (Finset.mem_inter.mp htL).right
  have hti_inter_S : t_i ∈ (C_i.inter C_j).S := by
    refine hInter.left.mem_S_iff.mpr ⟨?_, Finset.disjoint_left.mp hInter.left.disjoint_T_R hi⟩
    intro htiL
    exact (hCiH.left.mem_S_iff.mp hti_Ci).left (Finset.mem_inter.mp htiL).left
  have hnot_sep_Gi : ¬(C_i.inter C_j).Separates G_i T v := fun hsep =>
    hnot_t_Gi (isEssential_of_mem_minCut_S ht ⟨hsep, hInter.right.trans hconn_i⟩ ht_inter_S)
  have hnot_sep_Gj : ¬(C_i.inter C_j).Separates G_j T v := fun hsep =>
    hnot_ti_Gj (isEssential_of_mem_minCut_S hi ⟨hsep, hInter.right.trans hconn_j⟩ hti_inter_S)
  have hInter_Gi : (C_i.inter C_j).Separates (deleteEdge G_i (p t_j) (q t_j)) T v :=
    deleteEdge_comm G (p t_j) (q t_j) (p t_i) (q t_i) ▸ hInter.left
  have hqj_L : q t_j ∈ (C_i.inter C_j).L :=
    (cut_crosses_of_separates_deleteEdge_not_separates hInter_Gi hnot_sep_Gi).right
  have hqi_L : q t_i ∈ (C_i.inter C_j).L :=
    (cut_crosses_of_separates_deleteEdge_not_separates hInter.left hnot_sep_Gj).right
  exact ⟨(Finset.mem_inter.mp hqi_L).right, (Finset.mem_inter.mp hqj_L).left⟩

/-- If `C_i ∪ C_j` separates `v` from `T` in `G ∖ {e_{t_i}, e_{t_j}}` and `p t_j ∉ R(C_i)`,
`p t_i ∉ R(C_j)`, then neither deleted edge can leave `R(C_i ∪ C_j) = R(C_i) ∩ R(C_j)`, so
`C_i ∪ C_j` is already a valid cut in `G`. -/
private theorem union_cut_separates_of_not_mem_R [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {p q : V → V} {t_i t_j v : V} {C_i C_j : Cut V}
    (hUnion : (C_i.union C_j).Separates
      (deleteEdge (deleteEdge G (p t_j) (q t_j)) (p t_i) (q t_i)) T v)
    (hpj_not_Ri : p t_j ∉ C_i.R) (hpi_not_Rj : p t_i ∉ C_j.R) :
    (C_i.union C_j).Separates G T v := by
  refine ⟨hUnion.disjoint_LS, hUnion.disjoint_LR, hUnion.disjoint_SR,
    hUnion.cover, hUnion.mem_R, hUnion.disjoint_T_R, fun x hxR y hyL hxy => ?_⟩
  obtain ⟨hxRi, hxRj⟩ := Finset.mem_inter.mp hxR
  have hnot_ej : ¬(x = p t_j ∧ y = q t_j) := fun ⟨h, _⟩ => hpj_not_Ri (h ▸ hxRi)
  have hnot_ei : ¬(x = p t_i ∧ y = q t_i) := fun ⟨h, _⟩ => hpi_not_Rj (h ▸ hxRj)
  exact hUnion.no_edge x hxR y hyL ⟨⟨hxy, hnot_ej⟩, hnot_ei⟩

/-- Contradiction core of Lemma 4.14: given tightest minimum cuts `C_i` in `G_i` and `C_j` in `G_j`
that remain minimum cuts in `H = G ∖ {e_{t_i}, e_{t_j}}` with `t_i ∈ S(C_i)` and `t ∈ S(C_j)`,
`C_i ∪ C_j` is a valid cut in `G` of size `κ_H(v) < κ_G(v)`, a contradiction. -/
private theorem lemma_4_14_cut_contradiction [Finite V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {p q : V → V} (hM : IsMatchingWithSecondary G T p q) {t_i t_j v t : V}
    (ht : t ∈ T) (hi : t_i ∈ T) (hj : t_j ∈ T) (hpi_ne_pj : p t_i ≠ p t_j)
    (hnot_t_Gi : ¬IsEssential (deleteEdge G (p t_i) (q t_i)) T t v)
    (hnot_ti_Gj : ¬IsEssential (deleteEdge G (p t_j) (q t_j)) T t_i v)
    (hconns : AllConnsEqualSpec G T p q t_i t_j v)
    {C_i C_j : Cut V}
    (hCi_min : C_i.IsMinCut (deleteEdge G (p t_i) (q t_i)) T v)
    (hCj_min : C_j.IsMinCut (deleteEdge G (p t_j) (q t_j)) T v)
    (hti_Ci : t_i ∈ C_i.S) (ht_Cj : t ∈ C_j.S) : False := by
  have := Fintype.ofFinite V
  let G_i := deleteEdge G (p t_i) (q t_i)
  let G_j := deleteEdge G (p t_j) (q t_j)
  let H := deleteEdge G_j (p t_i) (q t_i)
  have hH_conn : terminalConnectivity H T v + 1 = terminalConnectivity G T v := hconns.conn_H
  have hGi_conn : terminalConnectivity G_i T v + 1 = terminalConnectivity G T v := hconns.conn_Gi
  have hGj_conn : terminalConnectivity G_j T v + 1 = terminalConnectivity G T v := hconns.conn_Gj
  have hconn_i : terminalConnectivity H T v = terminalConnectivity G_i T v := by omega
  have hconn_j : terminalConnectivity H T v = terminalConnectivity G_j T v := by omega
  have hCiH : C_i.IsMinCut H T v :=
    ⟨separates_mono (G₁ := H) (G₂ := G_i) (fun _ _ h => ⟨h.left.left, h.right⟩) hCi_min.left,
      hCi_min.right.trans hconn_i.symm⟩
  have hCjH : C_j.IsMinCut H T v :=
    ⟨separates_mono (G₁ := H) (G₂ := G_j) (fun _ _ h => h.left) hCj_min.left,
      hCj_min.right.trans hconn_j.symm⟩
  obtain ⟨hqi_Cj, hqj_Ci⟩ := secondary_heads_mem_left ht hi hnot_t_Gi hnot_ti_Gj
    hCiH hCjH hconn_i hconn_j ht_Cj hti_Ci
  have hpj_not_Ri : p t_j ∉ C_i.R := fun hpjR =>
    hCi_min.left.no_edge (p t_j) hpjR (q t_j) hqj_Ci
      ⟨hM.adj_secondary t_j hj, fun h => hpi_ne_pj h.left.symm⟩
  have hpi_not_Rj : p t_i ∉ C_j.R := fun hpiR =>
    hCj_min.left.no_edge (p t_i) hpiR (q t_i) hqi_Cj
      ⟨hM.adj_secondary t_i hi, fun h => hpi_ne_pj h.left⟩
  have hUnion : (C_i.union C_j).IsMinCut H T v := (corollary_2_7 hCiH hCjH).right
  have hle : terminalConnectivity G T v ≤ (C_i.union C_j).size :=
    terminalConnectivity_le_cut_size (union_cut_separates_of_not_mem_R hUnion.left hpj_not_Ri
      hpi_not_Rj)
  have hsz : (C_i.union C_j).size = terminalConnectivity H T v := hUnion.right
  omega

/-- **Lemma 4.14** (Transfer of criticality, Section 4.3): given a matching
`M = {(p t, t) : t ∈ T}` and secondary edges `e_t = (p t, q t)` distinct from `(p t, t)`, if
`e_{t_i}` is critical for assigning `v` to `t`, then every `e_{t_j}` critical for assigning `v`
to `t_i` is also critical for assigning `v` to `t`. -/
theorem lemma_4_14 [Finite V] [DecidableEq V] {G : Digraph V} {T : Finset V} {p q : V → V}
    (hM : IsMatchingWithSecondary G T p q) {t_i t_j v t : V} (hi : t_i ∈ T) (hj : t_j ∈ T)
    (hcrit_i : IsCritical G T (p t_i) (q t_i) v t)
    (hcrit_j : IsCritical G T (p t_j) (q t_j) v t_i) :
    IsCritical G T (p t_j) (q t_j) v t := by
  have := Fintype.ofFinite V
  by_contra hnot_j
  let G_i := deleteEdge G (p t_i) (q t_i)
  let G_j := deleteEdge G (p t_j) (q t_j)
  have hv : v ∉ T := hcrit_i.left.not_mem
  have ht : t ∈ T := hcrit_i.left.mem
  have hti_ess_G := lemma_4_9 G T hi (hM.adj_matching t_i hi) (hM.secondary_ne t_i hi) hcrit_i
  have hnot_own_i := lemma_4_13 G T (v := v) (hM.adj_matching t_i hi) (hM.secondary_ne t_i hi)
  have hti_ess_Gi : IsEssential G_i T t_i v := by by_contra h; exact hnot_own_i ⟨hti_ess_G, h⟩
  have ht_ess_Gj : IsEssential G_j T t v := by by_contra h; exact hnot_j ⟨hcrit_i.left, h⟩
  have hpi_ne_pj : p t_i ≠ p t_j := fun hp => hnot_own_i ((hM.injOn hi hj hp) ▸ hcrit_j)
  exact lemma_4_14_cut_contradiction hM ht hi hj hpi_ne_pj hcrit_i.right hcrit_j.right
    (claim_4_14_1 hM hi hj hcrit_i hcrit_j)
    (tightestMinCut_isMinCut G_i T hv) (tightestMinCut_isMinCut G_j T hv)
    ((lemma_3_1 G_i T hv hi).mp hti_ess_Gi) ((lemma_3_1 G_j T hv ht).mp ht_ess_Gj)

end Papers.arxiv_2608_30945

end
