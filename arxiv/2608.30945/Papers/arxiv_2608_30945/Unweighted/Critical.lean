/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Graph
public import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Critical edges, assignability, and own secondary edges (Lemmas 4.9 and 4.13)

Formalizes the foundational critical-edge results of Section 4 of the paper, together with the
shared cut-crossing and path-rerouting lemmas reused in the proof of Lemma 4.14 and Claim 4.14.1:

* `IsCritical.connectivity_deleteEdge`: a critical edge lowers `κ_G(v)` by exactly one.
* `cut_crosses_of_separates_deleteEdge_not_separates`, `cut_crosses_deleted_edge`: a cut valid in
  `G ∖ (a, b)` that is invalid in `G` (for instance, of size `< κ_G(v)`) must have `a ∈ R(C)` and
  `b ∈ L(C)`.
* `terminalConnectivity_deleteEdge_ge_of_not_essential`: path-rerouting lemma showing that if
  `t_i ∈ T` is not essential for `v` in `H` and `(p_i, t_i)` is an edge of `H` distinct from
  `(p_i, q_i)`, then deleting `(p_i, q_i)` does not lower `κ_H(v)`.
* `lemma_4_9`: if `e_i = (p_i, q_i)` is critical for assigning `v` to `t`, then `t_i` is essential
  for `v`.
* `lemma_4_13`: `e_i = (p_i, q_i)` is not critical for assigning any vertex `v` to `t_i`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Basic consequences of criticality and cut crossing -/

/-- Deleting an edge critical for assigning `v` to `t` reduces `κ_G(v)` by exactly one. -/
theorem IsCritical.connectivity_deleteEdge [DecidableEq V] {G : Digraph V} {T : Finset V}
    {a b v t : V} (hcrit : IsCritical G T a b v t) :
    terminalConnectivity (deleteEdge G a b) T v + 1 = terminalConnectivity G T v := by
  have hle : terminalConnectivity (deleteEdge G a b) T v ≤ terminalConnectivity G T v :=
    terminalConnectivity_mono_adj (G₁ := deleteEdge G a b) (G₂ := G) (fun _ _ h => h.left) T v
  have hge : terminalConnectivity G T v - 1 ≤ terminalConnectivity (deleteEdge G a b) T v :=
    (lemma_3_3 G T a b v).left
  have hne : terminalConnectivity (deleteEdge G a b) T v ≠ terminalConnectivity G T v := fun heq =>
    hcrit.right ((lemma_3_3 G T a b v).right heq t hcrit.left)
  omega

/-- If a cut `C` separates `v` from `T` in `G ∖ (a, b)` but not in `G`, then `(a, b)` crosses `C`
from `R(C)` to `L(C)`. -/
theorem cut_crosses_of_separates_deleteEdge_not_separates {G : Digraph V} {T : Finset V}
    {a b v : V} {C : Cut V}
    (hsep : C.Separates (deleteEdge G a b) T v) (hnot : ¬C.Separates G T v) :
    a ∈ C.R ∧ b ∈ C.L := by
  by_contra h
  apply hnot
  refine ⟨hsep.disjoint_LS, hsep.disjoint_LR, hsep.disjoint_SR, hsep.cover, hsep.mem_R,
    hsep.disjoint_T_R, fun x hxR y hyL hxy => ?_⟩
  have hne : ¬(x = a ∧ y = b) := fun ⟨hxa, hyb⟩ => h ⟨hxa ▸ hxR, hyb ▸ hyL⟩
  exact hsep.no_edge x hxR y hyL ⟨hxy, hne⟩

/-- If a cut `C` separates `v` from `T` in `G ∖ (a, b)` and has size strictly less than `κ_G(v)`,
then `(a, b)` crosses `C` from `R(C)` to `L(C)`. -/
theorem cut_crosses_deleted_edge {G : Digraph V} {T : Finset V} {a b v : V} {C : Cut V}
    (hsep : C.Separates (deleteEdge G a b) T v) (hlt : C.size < terminalConnectivity G T v) :
    a ∈ C.R ∧ b ∈ C.L :=
  cut_crosses_of_separates_deleteEdge_not_separates hsep fun hG =>
    Nat.not_le_of_gt hlt (terminalConnectivity_le_cut_size hG)

/-! ### Path rerouting and Lemma 4.9 -/

/-- The first vertex of any consecutive pair of a list lies in `dropLast`. -/
private theorem fst_mem_dropLast_of_mem_zip_tail :
    ∀ {l : List V} {e : V × V}, e ∈ l.zip l.tail → e.1 ∈ l.dropLast
  | [], _, he => by cases he
  | [_], _, he => by
    simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil] at he
  | x :: y :: rest, e, he => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest), List.mem_cons]
    rcases he with rfl | he'
    · exact Or.inl rfl
    · exact Or.inr (fst_mem_dropLast_of_mem_zip_tail he')

/-- A terminal path in `H` not using `(a, b)` remains a terminal path in `deleteEdge H a b`. -/
private theorem isTerminalPath_deleteEdge_of_not_mem {H : Digraph V} {T : Finset V}
    {a b v u : V} {p : List V} (hp : IsTerminalPath H T v u p) (hab : (a, b) ∉ p.zip p.tail) :
    IsTerminalPath (deleteEdge H a b) T v u p := by
  refine ⟨hp.mem_terminals, ⟨hp.nodup, hp.head?_eq, hp.getLast?_eq, ?_⟩,
    hp.not_mem_terminals_dropLast⟩
  rw [Digraph.isChain_iff_forall_mem_zip_tail]
  intro e he
  have hadj : H.Adj e.1 e.2 := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.isChain) e he
  refine ⟨hadj, fun hEq => hab ?_⟩
  have heEq : e = (a, b) := Prod.ext hEq.left hEq.right
  exact heEq ▸ he

/-- The prefix `pref ++ [p_i]` of a simple path `path = pref ++ p_i :: suff` in `H` uses no edge
leaving `p_i`, so it remains a directed chain in `deleteEdge H p_i q_i`. -/
private theorem reroute_prefix_isChain {H : Digraph V} {p_i q_i : V} {pref suff path : List V}
    (hnd : path.Nodup) (hchain : path.IsChain H.Adj) (hsplit : path = (pref ++ [p_i]) ++ suff) :
    (pref ++ [p_i]).IsChain (deleteEdge H p_i q_i).Adj := by
  have hpref_nd : (pref ++ [p_i]).Nodup := (List.nodup_append.mp (hsplit ▸ hnd)).left
  have hp_not_pref : p_i ∉ pref := fun h =>
    (List.nodup_append.mp hpref_nd).right.right p_i h p_i List.mem_cons_self rfl
  have hpref_chain_H : (pref ++ [p_i]).IsChain H.Adj :=
    (List.isChain_append.mp (hsplit ▸ hchain)).left
  rw [Digraph.isChain_iff_forall_mem_zip_tail]
  intro e he
  have heH : H.Adj e.1 e.2 :=
    (Digraph.isChain_iff_forall_mem_zip_tail.mp hpref_chain_H) e he
  have he1 : e.1 ∈ pref := by
    simpa only [List.dropLast_concat] using fst_mem_dropLast_of_mem_zip_tail he
  exact ⟨heH, fun hEq => hp_not_pref (hEq.left ▸ he1)⟩

/-- Reroute a single terminal path using `(p_i, q_i)` by keeping its prefix up to `p_i` and
finishing with the edge `(p_i, t_i)`. -/
private theorem reroute_terminalPath {H : Digraph V} {T : Finset V} {v u p_i t_i q_i : V}
    {path : List V} (hp : IsTerminalPath H T v u path) (ht_i : t_i ∈ T) (hadj : H.Adj p_i t_i)
    (hne : q_i ≠ t_i) (ht_not : t_i ∉ path) (hmem_arc : (p_i, q_i) ∈ path.zip path.tail) :
    ∃ path' : List V,
      IsTerminalPath (deleteEdge H p_i q_i) T v t_i path' ∧
      ∀ x ∈ path', x = t_i ∨ x ∈ path := by
  have hp_mem : p_i ∈ path := (List.of_mem_zip hmem_arc).left
  have hp_not_T : p_i ∉ T :=
    hp.not_mem_terminals_dropLast p_i (fst_mem_dropLast_of_mem_zip_tail hmem_arc)
  obtain ⟨pref, suff, hpath⟩ := List.append_of_mem hp_mem
  have hpath_split : path = (pref ++ [p_i]) ++ suff := by
    rw [List.append_assoc, List.singleton_append]
    exact hpath
  have hpref_nd : (pref ++ [p_i]).Nodup := (List.nodup_append.mp (hpath_split ▸ hp.nodup)).left
  have hpref_sub : ∀ x ∈ pref ++ [p_i], x ∈ path := fun x hx =>
    hpath_split ▸ List.mem_append_left suff hx
  let path' : List V := (pref ++ [p_i]) ++ [t_i]
  refine ⟨path', ⟨ht_i, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨hpref_nd, List.nodup_singleton t_i, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy
    exact ht_not ((hy ▸ hxy) ▸ hpref_sub x hx)
  · have hne_pref : pref ++ [p_i] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil p_i [])
    have h1 : path'.head? = (pref ++ [p_i]).head? := List.head?_append_of_ne_nil _ hne_pref
    have h2 : path.head? = (pref ++ [p_i]).head? :=
      hpath_split ▸ List.head?_append_of_ne_nil _ hne_pref
    exact h1.trans (h2.symm.trans hp.head?_eq)
  · simp only [path', List.getLast?_concat]
  · refine List.isChain_append.mpr
      ⟨reroute_prefix_isChain hp.nodup hp.isChain hpath_split, List.isChain_singleton t_i,
        fun a ha b hb => ?_⟩
    rw [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    exact ⟨hadj, fun h => hne h.right.symm⟩
  · intro x hx
    have hx' : x ∈ pref ++ [p_i] := by simpa only [path', List.dropLast_concat] using hx
    rw [List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hxpref | rfl
    · have hdrop : path.dropLast = pref ++ (p_i :: suff).dropLast := by
        rw [hpath, List.dropLast_append_of_ne_nil (List.cons_ne_nil p_i suff)]
      exact hp.not_mem_terminals_dropLast x (hdrop ▸ List.mem_append_left _ hxpref)
    · exact hp_not_T
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun hx1 => Or.inr (hpref_sub x hx1)) Or.inl

/-- If `t_i ∈ T` is not essential for `v ∉ T` in `H`, then there is a maximum family of
`κ_H(v)` vertex-disjoint terminal paths from `v` in `H` none of which contains `t_i`. -/
private theorem exists_disjointTerminalPaths_avoiding_of_not_essential [DecidableEq V]
    {H : Digraph V} {T : Finset V} {v t_i : V} (hv : v ∉ T) (ht_i : t_i ∈ T)
    (hnot : ¬IsEssential H T t_i v) :
    ∃ P : Fin (terminalConnectivity H T v) → List V,
      IsDisjointTerminalPaths H T v P ∧ ∀ k, t_i ∉ P k := by
  have hvt : v ≠ t_i := fun h => hv (h ▸ ht_i)
  have hle : terminalConnectivity (removeVertex H t_i) (T.erase t_i) v ≤
      terminalConnectivity H T v := terminalConnectivity_removeVertex_le H T hvt
  have hge : terminalConnectivity H T v ≤
      terminalConnectivity (removeVertex H t_i) (T.erase t_i) v + 1 :=
    terminalConnectivity_le_removeVertex_add_one H T hv ht_i
  have hne : terminalConnectivity (removeVertex H t_i) (T.erase t_i) v + 1 ≠
      terminalConnectivity H T v := fun h => hnot ⟨hv, ht_i, h⟩
  have heq : terminalConnectivity (removeVertex H t_i) (T.erase t_i) v =
      terminalConnectivity H T v := by omega
  obtain ⟨Q, hQ⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
    (removeVertex H t_i) (T.erase t_i) v
  obtain ⟨hQG, hQne⟩ := (isDisjointTerminalPaths_removeVertex_iff ht_i).mp hQ
  let P : Fin (terminalConnectivity H T v) → List V := fun k => Q (Fin.cast heq.symm k)
  refine ⟨P, ⟨fun k => hQG.isTerminalPath (Fin.cast heq.symm k),
    fun i j hij => hQG.ends_ne (Fin.cast_injective _ |>.ne hij),
    fun i j hij => hQG.eq_of_mem (Fin.cast_injective _ |>.ne hij)⟩, fun k hmem => ?_⟩
  obtain ⟨u, hu⟩ := hQG.isTerminalPath (Fin.cast heq.symm k)
  rcases hu.mem_dropLast_or_eq hmem with hdl | rfl
  · exact hu.not_mem_terminals_dropLast t_i hdl ht_i
  · exact hQne (Fin.cast heq.symm k) hu.getLast?_eq

/-- Replacing the unique path `P k₀` that uses `(p_i, q_i)` by a rerouted path `path'` ending at
`t_i` (which no path of `P` visits) preserves `IsDisjointTerminalPaths` in `deleteEdge H p_i q_i`.
-/
private theorem update_rerouted_isDisjointTerminalPaths {H : Digraph V}
    {T : Finset V} {v p_i t_i q_i : V} {r : ℕ} {P : Fin r → List V}
    (hP : IsDisjointTerminalPaths H T v P) (havoid : ∀ k, t_i ∉ P k)
    {k₀ : Fin r} (hk₀ : (p_i, q_i) ∈ (P k₀).zip (P k₀).tail) {path' : List V}
    (hpath' : IsTerminalPath (deleteEdge H p_i q_i) T v t_i path')
    (hsub : ∀ x ∈ path', x = t_i ∨ x ∈ P k₀) :
    IsDisjointTerminalPaths (deleteEdge H p_i q_i) T v (Function.update P k₀ path') := by
  refine ⟨fun k => ?_, fun i j hij => ?_, fun i j hij x hxi hxj => ?_⟩
  · by_cases hk : k = k₀
    · subst hk
      exact ⟨t_i, by simpa only [Function.update_self] using hpath'⟩
    · obtain ⟨u, hu⟩ := hP.isTerminalPath k
      have hnotarc : (p_i, q_i) ∉ (P k).zip (P k).tail := fun h =>
        hP.arcDisjoint hk (p_i, q_i) h hk₀
      exact ⟨u, by simpa only [Function.update_of_ne hk] using
        isTerminalPath_deleteEdge_of_not_mem hu hnotarc⟩
  · by_cases hi : i = k₀
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hij.symm, hpath'.getLast?_eq]
      exact fun hlast => havoid j (List.mem_of_getLast? hlast.symm)
    · by_cases hj : j = k₀
      · subst hj
        simp only [Function.update_self, Function.update_of_ne hi, hpath'.getLast?_eq]
        exact fun hlast => havoid i (List.mem_of_getLast? hlast)
      · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
        exact hP.ends_ne hij
  · by_cases hi : i = k₀
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hij.symm] at hxi hxj
      rcases hsub x hxi with rfl | hxP
      · exact absurd hxj (havoid j)
      · exact hP.eq_of_mem hij x hxP hxj
    · by_cases hj : j = k₀
      · subst hj
        simp only [Function.update_self, Function.update_of_ne hi] at hxi hxj
        rcases hsub x hxj with rfl | hxP
        · exact absurd hxi (havoid i)
        · exact hP.eq_of_mem hij x hxi hxP
      · simp only [Function.update_of_ne hi, Function.update_of_ne hj] at hxi hxj
        exact hP.eq_of_mem hij x hxi hxj

/-- Path-rerouting lemma (used in both Lemma 4.9 and Claim 4.14.1): if `t_i ∈ T` is not essential
for `v ∉ T` in `H`, `H.Adj p_i t_i`, and `q_i ≠ t_i`, then deleting `(p_i, q_i)` does not decrease
the terminal connectivity of `v`. -/
theorem terminalConnectivity_deleteEdge_ge_of_not_essential [DecidableEq V]
    {H : Digraph V} {T : Finset V} {v p_i t_i q_i : V}
    (hv : v ∉ T) (ht_i : t_i ∈ T) (hadj : H.Adj p_i t_i) (hne : q_i ≠ t_i)
    (hnot : ¬IsEssential H T t_i v) :
    terminalConnectivity H T v ≤ terminalConnectivity (deleteEdge H p_i q_i) T v := by
  obtain ⟨P, hP, havoid⟩ := exists_disjointTerminalPaths_avoiding_of_not_essential hv ht_i hnot
  by_cases hex : ∃ k₀, (p_i, q_i) ∈ (P k₀).zip (P k₀).tail
  · obtain ⟨k₀, hk₀⟩ := hex
    obtain ⟨_, hu₀⟩ := hP.isTerminalPath k₀
    obtain ⟨path', hpath', hsub⟩ := reroute_terminalPath hu₀ ht_i hadj hne (havoid k₀) hk₀
    exact (update_rerouted_isDisjointTerminalPaths hP havoid hk₀ hpath' hsub)
      |>.le_terminalConnectivity
  · refine IsDisjointTerminalPaths.le_terminalConnectivity (P := P) ⟨fun k => ?_, hP.ends_ne,
      hP.eq_of_mem⟩
    obtain ⟨u, hu⟩ := hP.isTerminalPath k
    exact ⟨u, isTerminalPath_deleteEdge_of_not_mem hu fun h => hex ⟨k, h⟩⟩

/-- **Lemma 4.9** (Criticality implies assignability, Section 4.2): let `(p_i, t_i)` be an edge to
a terminal `t_i ∈ T`, and let `e_i = (p_i, q_i)` be an edge distinct from `(p_i, t_i)`. If `e_i`
is critical for assigning a non-terminal `v` to a terminal `t`, then `t_i` is essential for `v`. -/
theorem lemma_4_9 [DecidableEq V] (G : Digraph V) (T : Finset V) {p_i t_i q_i v t : V}
    (ht_i : t_i ∈ T) (hadj : G.Adj p_i t_i) (hne : q_i ≠ t_i)
    (hcrit : IsCritical G T p_i q_i v t) :
    IsEssential G T t_i v := by
  by_contra hnot
  have hge := terminalConnectivity_deleteEdge_ge_of_not_essential
    hcrit.left.not_mem ht_i hadj hne hnot
  have hdrop := hcrit.connectivity_deleteEdge
  omega

/-! ### Lemma 4.13: Own secondary edge is not critical -/

/-- **Lemma 4.13** (Section 4.3): let `(p_i, t_i)` be an edge to a terminal `t_i`, and let
`e_i = (p_i, q_i)` be an edge distinct from `(p_i, t_i)`. Then `e_i` is not critical for assigning
any vertex `v` to `t_i`. -/
theorem lemma_4_13 [Finite V] [DecidableEq V] (G : Digraph V) (T : Finset V) {p_i t_i q_i v : V}
    (hadj : G.Adj p_i t_i) (hne : q_i ≠ t_i) :
    ¬IsCritical G T p_i q_i v t_i := by
  intro hcrit
  let G' := deleteEdge G p_i q_i
  have hdrop : terminalConnectivity G' T v + 1 = terminalConnectivity G T v :=
    hcrit.connectivity_deleteEdge
  obtain ⟨C, hCmin⟩ := exists_minCut G' T hcrit.left.not_mem
  have hlt : C.size < terminalConnectivity G T v := by
    have hsz : C.size = terminalConnectivity G' T v := hCmin.right
    omega
  obtain ⟨hpR, _⟩ := cut_crosses_deleted_edge hCmin.left hlt
  have hadj' : G'.Adj p_i t_i := ⟨hadj, fun h => hne h.right.symm⟩
  have ht_not_L : t_i ∉ C.L := fun htL => hCmin.left.no_edge p_i hpR t_i htL hadj'
  have ht_not_R : t_i ∉ C.R := Finset.disjoint_left.mp hCmin.left.disjoint_T_R hcrit.left.mem
  have htS : t_i ∈ C.S := hCmin.left.mem_S_iff.mpr ⟨ht_not_L, ht_not_R⟩
  exact hcrit.right (isEssential_of_mem_minCut_S hcrit.left.mem hCmin htS)

end Papers.arxiv_2608_30945

end
