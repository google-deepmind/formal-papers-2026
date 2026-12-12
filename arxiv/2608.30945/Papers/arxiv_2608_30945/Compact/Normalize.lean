/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Bridge.Normalize
public import Papers.arxiv_2608_30945.Statement.Relaxed

/-!
# Normalization and isomorphism invariance of compact connectivity

Shows that `IsInternallyDisjointTerminalPaths`, `IsCompactConnected`, `compactSet`, and
`SatisfiesCompactConnectivityCondition` are preserved by digraph isomorphisms (`Digraph.Iso`) and
by removing self-loops, duplicate edges, and outgoing edges of terminals (`Algorithm.normalize`).

## Main results

* `isCompactConnected_iff_of_adj_nonterm_ne`,
  `satisfiesCompactConnectivityCondition_iff_of_adj_nonterm_ne`:
  invariance on a single vertex type for digraphs agreeing on non-loop edges leaving non-terminals.
* `isCompactConnected_map_iff`, `satisfiesCompactConnectivityCondition_map_iff`: invariance along
  any digraph isomorphism `e : G.Iso G'`.
* `isCompactConnected_graphOf_normalize_iff`,
  `satisfiesCompactConnectivityCondition_graphOf_normalize_iff`: invariance under
  `Algorithm.normalize`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section SameVertexType

variable {V : Type*} {G G' : Digraph V} {T : Finset V}

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same internally
vertex-disjoint terminal path families. -/
theorem isInternallyDisjointTerminalPaths_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) {T' : Finset V} {v : V} {r : ℕ}
    {P : Fin r → List V} :
    IsInternallyDisjointTerminalPaths G' T T' v P ↔
      IsInternallyDisjointTerminalPaths G T T' v P := by
  unfold IsInternallyDisjointTerminalPaths
  refine and_congr_left fun _ => forall_congr' fun i => exists_congr fun u =>
    and_congr_right fun _ => isTerminalPath_iff_of_adj_nonterm_ne hadj

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same compact-connected
pairs `(t, v)` for every terminal `t ∈ T`. -/
theorem isCompactConnected_iff_of_adj_nonterm_ne [DecidableEq V]
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) {t : V} (ht : t ∈ T) (v : V) :
    IsCompactConnected G' T t v ↔ IsCompactConnected G T t v := by
  unfold IsCompactConnected
  refine and_congr_right fun hv => ?_
  have hne : v ≠ t := fun h => hv (h ▸ ht)
  refine or_congr (hadj v t hv hne) (exists_congr fun P => and_congr_left fun _ => ?_)
  exact isInternallyDisjointTerminalPaths_iff_of_adj_nonterm_ne hadj

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same `compactSet` for
every terminal `t ∈ T`. -/
theorem compactSet_eq_of_adj_nonterm_ne [Fintype V] [DecidableEq V]
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) {t : V} (ht : t ∈ T) :
    compactSet G' T t = compactSet G T t := by
  ext v
  simp only [compactSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact isCompactConnected_iff_of_adj_nonterm_ne hadj ht v

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals satisfy the compact connectivity
condition simultaneously. -/
theorem satisfiesCompactConnectivityCondition_iff_of_adj_nonterm_ne [Fintype V] [DecidableEq V]
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c : V → ℕ) :
    SatisfiesCompactConnectivityCondition G' T c ↔
      SatisfiesCompactConnectivityCondition G T c := by
  unfold SatisfiesCompactConnectivityCondition
  refine and_congr_right fun _ => forall₂_congr fun T' hT' => ?_
  have hbi : T'.biUnion (compactSet G' T) = T'.biUnion (compactSet G T) :=
    Finset.biUnion_congr rfl fun t ht => compactSet_eq_of_adj_nonterm_ne hadj (hT' ht)
  rw [hbi]

end SameVertexType

section Isomorphism

variable {V W : Type*} {G : Digraph V} {G' : Digraph W}

private lemma mem_map_iso_iff (e : G.Iso G') {T : Finset V} {v : V} :
    e v ∈ T.map e.toEquiv.toEmbedding ↔ v ∈ T := by
  simp only [mem_map_equiv, ← RelIso.coe_fn_toEquiv, Equiv.symm_apply_apply]

/-- Digraph isomorphisms preserve and reflect internally vertex-disjoint terminal path families. -/
theorem isInternallyDisjointTerminalPaths_map_iff (e : G.Iso G') {T T' : Finset V} {v : V}
    {r : ℕ} {P : Fin r → List V} :
    IsInternallyDisjointTerminalPaths G' (T.map e.toEquiv.toEmbedding)
        (T'.map e.toEquiv.toEmbedding) (e v) (fun i => (P i).map e) ↔
      IsInternallyDisjointTerminalPaths G T T' v P := by
  unfold IsInternallyDisjointTerminalPaths
  constructor
  · rintro ⟨hterm, hpair⟩
    refine ⟨fun i => ?_, fun i j hij x hxi hxj => ?_⟩
    · obtain ⟨w, hw, hp⟩ := hterm i
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
      exact ⟨u, hu, (isTerminalPath_map_iff e).mp hp⟩
    · rcases hpair hij (e x) (List.mem_map_of_mem hxi) (List.mem_map_of_mem hxj) with hxv | hxT
      · exact .inl (e.injective hxv)
      · exact .inr ((mem_map_iso_iff e).mp hxT)
  · rintro ⟨hterm, hpair⟩
    refine ⟨fun i => ?_, fun i j hij y hyi hyj => ?_⟩
    · obtain ⟨u, hu, hp⟩ := hterm i
      exact ⟨e u, (mem_map_iso_iff e).mpr hu, (isTerminalPath_map_iff e).mpr hp⟩
    · obtain ⟨xi, hxi, rfl⟩ := List.mem_map.mp hyi
      obtain ⟨xj, hxj, heq⟩ := List.mem_map.mp hyj
      have hxx : xi = xj := e.injective heq.symm
      rcases hpair hij xi hxi (hxx ▸ hxj) with rfl | hxT
      · exact .inl rfl
      · exact .inr ((mem_map_iso_iff e).mpr hxT)

private lemma filter_getLast?_map_card [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    {r : ℕ} (P : Fin r → List V) (u : V) :
    (univ.filter fun i : Fin r => ((P i).map e).getLast? = some (e u)).card =
      (univ.filter fun i : Fin r => (P i).getLast? = some u).card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getLast?_map]
  cases h : (P i).getLast? with
  | none => simp only [Option.map_none, reduceCtorEq]
  | some a => simp only [Option.map_some, Option.some.injEq, e.injective.eq_iff]

private lemma isCompactConnected_map_of_iso [DecidableEq V] [DecidableEq W]
    (e : G.Iso G') {T : Finset V} {t v : V} (h : IsCompactConnected G T t v) :
    IsCompactConnected G' (T.map e.toEquiv.toEmbedding) (e t) (e v) := by
  obtain ⟨hv, hadj | ⟨P, hP, huniq⟩⟩ := h
  · exact ⟨(mem_map_iso_iff e).not.mpr hv, .inl (e.map_rel_iff.mpr hadj)⟩
  · have hcard : (T.map e.toEquiv.toEmbedding).card = T.card := Finset.card_map _
    let P' : Fin (T.map e.toEquiv.toEmbedding).card → List V := fun i => P (Fin.cast hcard i)
    refine ⟨(mem_map_iso_iff e).not.mpr hv, .inr ⟨fun i => (P' i).map e, ?_, ?_⟩⟩
    · rw [isInternallyDisjointTerminalPaths_map_iff e]
      exact ⟨fun i => hP.left (Fin.cast hcard i), fun i j hij x hxi hxj =>
        hP.right (fun h => hij (Fin.cast_injective hcard h)) x hxi hxj⟩
    · intro w hw hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
      have hut : u ≠ t := fun h => hne (congrArg e h)
      have hfilt : (univ.filter fun i : Fin (T.map e.toEquiv.toEmbedding).card =>
            ((P' i).map e).getLast? = some (e.toEquiv.toEmbedding u)).card =
          (univ.filter fun i : Fin (T.map e.toEquiv.toEmbedding).card =>
            (P' i).getLast? = some u).card := by
        simpa only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] using
          filter_getLast?_map_card e.toEquiv P' u
      rw [hfilt]
      have hbij : (univ.filter fun i : Fin (T.map e.toEquiv.toEmbedding).card =>
            (P' i).getLast? = some u).card =
          (univ.filter fun i : Fin T.card => (P i).getLast? = some u).card := by
        refine Finset.card_bij (fun i _ => Fin.cast hcard i) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro _ _ _ _ heq
          exact Fin.cast_injective hcard heq
        · intro j hj
          exact ⟨Fin.cast hcard.symm j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
      rw [hbij]
      exact huniq u hu hut

/-- Digraph isomorphisms preserve and reflect `IsCompactConnected`. -/
theorem isCompactConnected_map_iff [DecidableEq V] [DecidableEq W]
    (e : G.Iso G') (T : Finset V) (t v : V) :
    IsCompactConnected G' (T.map e.toEquiv.toEmbedding) (e t) (e v) ↔
      IsCompactConnected G T t v := by
  constructor
  · intro h
    have hback := isCompactConnected_map_of_iso e.symm h
    have hT : (T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = T := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
        rw [RelIso.symm_apply_apply] at hyx
        exact hyx ▸ hy
      · intro hx
        exact ⟨e x, ⟨x, hx, rfl⟩, RelIso.symm_apply_apply e x⟩
    simpa only [hT, RelIso.symm_apply_apply] using hback
  · exact isCompactConnected_map_of_iso e

/-- Digraph isomorphisms map `compactSet` to `compactSet`. -/
theorem compactSet_map [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : G.Iso G') (T : Finset V) (t : V) :
    compactSet G' (T.map e.toEquiv.toEmbedding) (e t) =
      (compactSet G T t).map e.toEquiv.toEmbedding := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [compactSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_map_iso_iff e]
  exact isCompactConnected_map_iff e T t v

/-- Cardinality of the union of compact sets is preserved under digraph isomorphism. -/
private theorem card_biUnion_compactSet_map [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : G.Iso G') (T T' : Finset V) :
    ((T'.map e.toEquiv.toEmbedding).biUnion (compactSet G' (T.map e.toEquiv.toEmbedding))).card =
      (T'.biUnion (compactSet G T)).card := by
  have heq : (T'.map e.toEquiv.toEmbedding).biUnion
      (compactSet G' (T.map e.toEquiv.toEmbedding)) =
      (T'.biUnion (compactSet G T)).map e.toEquiv.toEmbedding := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [Finset.mem_biUnion, mem_map_iso_iff e]
    constructor
    · rintro ⟨w', hw', hv⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw'
      dsimp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hv
      rw [compactSet_map e T u, mem_map_iso_iff e] at hv
      exact ⟨u, hu, hv⟩
    · rintro ⟨u, hu, hv⟩
      refine ⟨e u, (mem_map_iso_iff e).mpr hu, ?_⟩
      rw [compactSet_map e T u, mem_map_iso_iff e]
      exact hv
  rw [heq, Finset.card_map]

/-- Digraph isomorphisms preserve and reflect `SatisfiesCompactConnectivityCondition`. -/
theorem satisfiesCompactConnectivityCondition_map_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : G.Iso G') (T : Finset V) (c : V → ℕ) :
    SatisfiesCompactConnectivityCondition G' (T.map e.toEquiv.toEmbedding) (c ∘ e.symm) ↔
      SatisfiesCompactConnectivityCondition G T c := by
  unfold SatisfiesCompactConnectivityCondition
  have hsum_eq : ∑ t ∈ T.map e.toEquiv.toEmbedding, (c ∘ e.symm) t = ∑ t ∈ T, c t := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv,
      RelIso.symm_apply_apply]
  have hcard_eq : Fintype.card W - (T.map e.toEquiv.toEmbedding).card =
      Fintype.card V - T.card := by
    rw [Finset.card_map, Fintype.card_congr e.toEquiv]
  rw [hsum_eq, hcard_eq]
  refine and_congr_right fun _ => ⟨fun h T' hT' => ?_, fun h S hS => ?_⟩
  · have h1 := h (T'.map e.toEquiv.toEmbedding) (Finset.map_subset_map.mpr hT')
    rw [Finset.sum_map, card_biUnion_compactSet_map e T T'] at h1
    refine (le_of_eq ?_).trans h1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv,
      RelIso.symm_apply_apply]
  · let T' : Finset V := S.map e.symm.toEquiv.toEmbedding
    have hS_eq : T'.map e.toEquiv.toEmbedding = S := by
      ext w
      simp only [T', Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyw⟩
        rw [RelIso.apply_symm_apply] at hyw
        exact hyw ▸ hy
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, RelIso.apply_symm_apply e w⟩
    have hT' : T' ⊆ T := fun x hx =>
      (mem_map_iso_iff e).mp (hS (hS_eq ▸ (mem_map_iso_iff e).mpr hx))
    rw [← hS_eq, Finset.sum_map, card_biUnion_compactSet_map e T T']
    have hsum' : ∑ x ∈ T', (c ∘ e.symm) (e.toEquiv.toEmbedding x) = ∑ x ∈ T', c x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.comp_apply, Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv,
        RelIso.symm_apply_apply]
    rw [hsum']
    exact h T' hT'

end Isomorphism

section NormalizeTransfer

private lemma terminalSetOf_map_normalize (adj : List (List ℕ)) (ts : List ℕ) :
    (terminalSetOf (Algorithm.normalize adj ts).length ts).map
      (graphOfNormalizeIso adj ts).toEquiv.toEmbedding = terminalSetOf adj.length ts := by
  ext v
  simp only [mem_map_equiv, terminalSetOf, mem_filter, mem_univ, true_and, graphOfNormalizeIso,
    finCongr_symm, finCongr_apply, Fin.val_cast]

private lemma normalizedGraph_adj_nonterm_ne' (adj : List (List ℕ)) (ts : List ℕ) :
    ∀ u v : Fin adj.length, u ∉ terminalSetOf adj.length ts → u ≠ v →
      ((normalizedGraph adj ts).Adj u v ↔ (graphOf adj).Adj u v) := by
  intro u v hu hne
  rw [normalizedGraph_adj_iff]
  exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨hu, hne, hadj⟩⟩

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same compact-connected
pairs `(t, v)` for every terminal `t`. -/
theorem isCompactConnected_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    {t : Fin (Algorithm.normalize adj ts).length}
    (ht : t ∈ terminalSetOf (Algorithm.normalize adj ts).length ts)
    (v : Fin (Algorithm.normalize adj ts).length) :
    IsCompactConnected (graphOf (Algorithm.normalize adj ts))
        (terminalSetOf (Algorithm.normalize adj ts).length ts) t v ↔
      IsCompactConnected (graphOf adj) (terminalSetOf adj.length ts)
        (t.cast (normalize_length adj ts)) (v.cast (normalize_length adj ts)) := by
  rw [← isCompactConnected_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_normalize]
  have ht' : t.cast (normalize_length adj ts) ∈ terminalSetOf adj.length ts := by
    simpa only [terminalSetOf, mem_filter, mem_univ, true_and, Fin.val_cast] using ht
  exact isCompactConnected_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne' adj ts) ht' _

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` satisfy the compact connectivity
condition simultaneously. -/
theorem satisfiesCompactConnectivityCondition_graphOf_normalize_iff (adj : List (List ℕ))
    (ts : List ℕ) (c : Fin adj.length → ℕ) :
    SatisfiesCompactConnectivityCondition (graphOf (Algorithm.normalize adj ts))
        (terminalSetOf (Algorithm.normalize adj ts).length ts)
        (fun v => c (v.cast (normalize_length adj ts))) ↔
      SatisfiesCompactConnectivityCondition (graphOf adj) (terminalSetOf adj.length ts) c := by
  rw [← satisfiesCompactConnectivityCondition_map_iff (graphOfNormalizeIso adj ts),
    terminalSetOf_map_normalize]
  have hc : (fun v => c (v.cast (normalize_length adj ts))) ∘
      (graphOfNormalizeIso adj ts).symm = c := by
    funext v
    rfl
  rw [hc]
  exact satisfiesCompactConnectivityCondition_iff_of_adj_nonterm_ne
    (normalizedGraph_adj_nonterm_ne' adj ts) c

end NormalizeTransfer

end Papers.arxiv_2608_30945

end
