/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2608_30945.Basic.Graph

/-!
# Isomorphism invariance of terminal connectivity and partitions

Isomorphism invariance along a digraph isomorphism `e : G.Iso G'` (`RelIso G.Adj G'.Adj`) for
the notions of `Papers.arxiv_2608_30945.Statement.Defs` and
`Papers.arxiv_2608_30945.Basic.Graph`: directed paths, terminal paths, connectivity to a vertex,
terminal connectivity `κ_G(v)`, `k`-`T`-connectivity, essential terminals, critical edges,
pre-terminals, out-degree, flow-essential assignments, split-assignments, connected and
Győri–Lovász partitions, part weights, and maximum non-terminal weight.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V W : Type*} {G : Digraph V} {G' : Digraph W}

private lemma mem_map_iso_iff (e : G.Iso G') {T : Finset V} {v : V} :
    e v ∈ T.map e.toEquiv.toEmbedding ↔ v ∈ T := by
  simp only [mem_map_equiv, ← RelIso.coe_fn_toEquiv, Equiv.symm_apply_apply]

private lemma dropLast_map {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    exact congrArg (f a :: ·) (dropLast_map f (b :: l))

private lemma mem_map_iso_symm_iff (e : G.Iso G') {T : Finset V} {w : W} :
    w ∈ T.map e.toEquiv.toEmbedding ↔ e.symm w ∈ T :=
  mem_map_equiv

/-- Mapping a list of vertices along a digraph isomorphism preserves and reflects simple directed
paths. -/
theorem isDipath_map_iff (e : G.Iso G') {u v : V} {p : List V} :
    G'.IsDipath (e u) (e v) (p.map e) ↔ G.IsDipath u v p := by
  simp only [Digraph.IsDipath, List.nodup_map_iff e.injective, List.head?_map, List.getLast?_map,
    List.isChain_map]
  constructor
  · rintro ⟨hnodup, hhead, hlast, hchain⟩
    refine ⟨hnodup, ?_, ?_, ?_⟩
    · cases hp : p.head? with
      | none => simp only [hp, Option.map_none, reduceCtorEq] at hhead
      | some a =>
        simp only [hp, Option.map_some, Option.some.injEq] at hhead
        exact congrArg some (e.injective hhead)
    · cases hp : p.getLast? with
      | none => simp only [hp, Option.map_none, reduceCtorEq] at hlast
      | some a =>
        simp only [hp, Option.map_some, Option.some.injEq] at hlast
        exact congrArg some (e.injective hlast)
    · exact hchain.imp fun _ _ h => e.map_rel_iff.mp h
  · rintro ⟨hnodup, hhead, hlast, hchain⟩
    exact ⟨hnodup, by rw [hhead]; rfl, by rw [hlast]; rfl,
      hchain.imp fun _ _ h => e.map_rel_iff.mpr h⟩

/-- Mapping a path along a digraph isomorphism preserves and reflects `IsTerminalPath`. -/
theorem isTerminalPath_map_iff (e : G.Iso G') {T : Finset V} {v t : V} {p : List V} :
    IsTerminalPath G' (T.map e.toEquiv.toEmbedding) (e v) (e t) (p.map e) ↔
      IsTerminalPath G T v t p := by
  simp only [IsTerminalPath, mem_map_iso_iff, isDipath_map_iff, dropLast_map, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Digraph isomorphisms preserve and reflect `IsConnectedTo`. -/
theorem isConnectedTo_image_iff (e : G.Iso G') {S : Set V} {v : V} :
    IsConnectedTo G' (e '' S) (e v) ↔ IsConnectedTo G S v := by
  constructor
  · intro h u hu
    obtain ⟨q, hq, hqS⟩ := h (e u) ⟨u, hu, rfl⟩
    refine ⟨q.map e.symm, ?_, ?_⟩
    · have hq' : G.IsDipath (e.symm (e u)) (e.symm (e v)) (q.map e.symm) :=
        (isDipath_map_iff e.symm).mpr hq
      simpa only [RelIso.symm_apply_apply] using hq'
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := hqS y hy
      simpa only [RelIso.symm_apply_apply] using hz
  · intro h u' hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨p, hp, hpS⟩ := h u hu
    refine ⟨p.map e, (isDipath_map_iff e).mpr hp, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hpS x hx, rfl⟩

/-- Digraph isomorphisms preserve and reflect families of disjoint terminal paths. -/
theorem isDisjointTerminalPaths_map_iff (e : G.Iso G') {T : Finset V} {v : V} {r : ℕ}
    {P : Fin r → List V} :
    IsDisjointTerminalPaths G' (T.map e.toEquiv.toEmbedding) (e v) (fun i => (P i).map e) ↔
      IsDisjointTerminalPaths G T v P := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨t', ht'⟩ := h.isTerminalPath i
      refine ⟨e.symm t', ?_⟩
      have ht'' : e (e.symm t') = t' := e.apply_symm_apply t'
      rw [← ht''] at ht'
      exact (isTerminalPath_map_iff e).mp ht'
    · intro i j hij heq
      apply h.ends_ne hij
      simp only [List.getLast?_map, heq]
    · intro i j hij x hxi hxj
      exact e.injective (h.eq_of_mem hij (e x) (List.mem_map_of_mem hxi) (List.mem_map_of_mem hxj))
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨t, ht⟩ := h.isTerminalPath i
      exact ⟨e t, (isTerminalPath_map_iff e).mpr ht⟩
    · intro i j hij heq
      apply h.ends_ne hij
      simp only [List.getLast?_map] at heq
      cases hi : (P i).getLast? <;> cases hj : (P j).getLast? <;>
        simp only [hi, hj, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at heq
      · rfl
      · exact congrArg some (e.injective heq)
    · intro i j hij y hyi hyj
      obtain ⟨xi, hxi, rfl⟩ := List.mem_map.mp hyi
      obtain ⟨xj, hxj, heq⟩ := List.mem_map.mp hyj
      have hxx : xi = xj := e.injective heq.symm
      rw [h.eq_of_mem hij xi hxi (hxx ▸ hxj)]

/-- Digraph isomorphisms preserve terminal connectivity `κ_G(v)`. -/
theorem terminalConnectivity_map (e : G.Iso G') (T : Finset V) (v : V) :
    terminalConnectivity G' (T.map e.toEquiv.toEmbedding) (e v) = terminalConnectivity G T v := by
  unfold terminalConnectivity
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨fun i => (Q i).map e.symm, (isDisjointTerminalPaths_map_iff e).mp ?_⟩
    convert hQ using 1
    ext i
    simp only [List.map_map, Function.comp_def, RelIso.apply_symm_apply, List.map_id']
  · rintro ⟨P, hP⟩
    exact ⟨fun i => (P i).map e, (isDisjointTerminalPaths_map_iff e).mpr hP⟩

/-- Digraph isomorphisms preserve and reflect `k`-`T`-connectivity. -/
theorem isKTConnected_map_iff (e : G.Iso G') (T : Finset V) (k : ℕ) :
    IsKTConnected G' (T.map e.toEquiv.toEmbedding) k ↔ IsKTConnected G T k := by
  simp only [IsKTConnected, card_map]
  constructor
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun v hv => ?_⟩
    rw [← terminalConnectivity_map e T v]
    exact hconn (e v) (by rwa [mem_map_iso_iff])
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun w hw => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [terminalConnectivity_map e T v]
    exact hconn v (by rwa [mem_map_iso_iff] at hw)

/-- A digraph isomorphism restricts to an isomorphism after removing a vertex's incident arcs. -/
private def removeVertexIso (e : G.Iso G') (x : V) :
    (removeVertex G x).Iso (removeVertex G' (e x)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [removeVertex, RelIso.coe_fn_toEquiv, e.map_rel_iff, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]

/-- A digraph isomorphism restricts to an isomorphism after deleting an edge. -/
private def deleteEdgeIso (e : G.Iso G') (a b : V) :
    (deleteEdge G a b).Iso (deleteEdge G' (e a) (e b)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [deleteEdge, RelIso.coe_fn_toEquiv, e.map_rel_iff, EmbeddingLike.apply_eq_iff_eq]

private lemma map_erase_eq [DecidableEq V] [DecidableEq W] (e : V ≃ W) (T : Finset V) (t : V) :
    (T.map e.toEmbedding).erase (e t) = (T.erase t).map e.toEmbedding := by
  ext w
  simp only [mem_erase, mem_map_equiv, ne_eq]
  constructor
  · rintro ⟨hne, hw⟩
    exact ⟨fun h => hne (by rw [← h, Equiv.apply_symm_apply]), hw⟩
  · rintro ⟨hne, hw⟩
    exact ⟨fun h => hne (by rw [h, Equiv.symm_apply_apply]), hw⟩

/-- Digraph isomorphisms preserve and reflect flow-essential terminals (`IsEssential`). -/
theorem isEssential_map_iff [DecidableEq V] [DecidableEq W] (e : G.Iso G') (T : Finset V)
    (t v : V) :
    IsEssential G' (T.map e.toEquiv.toEmbedding) (e t) (e v) ↔ IsEssential G T t v := by
  have h1 : terminalConnectivity (removeVertex G' (e t))
      ((T.map e.toEquiv.toEmbedding).erase (e t)) (e v) =
      terminalConnectivity (removeVertex G t) (T.erase t) v := by
    rw [← RelIso.coe_fn_toEquiv (f := e), map_erase_eq e.toEquiv T t,
      RelIso.coe_fn_toEquiv (f := e)]
    exact terminalConnectivity_map (removeVertexIso e t) (T.erase t) v
  have h2 := terminalConnectivity_map e T v
  constructor
  · intro h
    refine ⟨(mem_map_iso_iff e).not.mp h.not_mem, (mem_map_iso_iff e).mp h.mem, ?_⟩
    rw [← h1, ← h2]
    exact h.connectivity_eq
  · intro h
    refine ⟨(mem_map_iso_iff e).not.mpr h.not_mem, (mem_map_iso_iff e).mpr h.mem, ?_⟩
    rw [h1, h2]
    exact h.connectivity_eq

/-- Digraph isomorphisms preserve and reflect critical edges (`IsCritical`). -/
theorem isCritical_map_iff [DecidableEq V] [DecidableEq W] (e : G.Iso G') (T : Finset V)
    (a b v t : V) :
    IsCritical G' (T.map e.toEquiv.toEmbedding) (e a) (e b) (e v) (e t) ↔
      IsCritical G T a b v t := by
  have hdel : IsEssential (deleteEdge G' (e a) (e b)) (T.map e.toEquiv.toEmbedding) (e t) (e v) ↔
      IsEssential (deleteEdge G a b) T t v :=
    isEssential_map_iff (deleteEdgeIso e a b) T t v
  simp only [IsCritical, isEssential_map_iff e]
  exact and_congr_right fun _ => not_congr hdel

/-- Digraph isomorphisms map pre-terminal sets to pre-terminal sets. -/
theorem preTerminals_map (e : G.Iso G') (T S : Finset V) :
    preTerminals G' (T.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding) =
      e '' preTerminals G T S := by
  ext w
  simp only [preTerminals, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hw, t', ht', hadj⟩
    refine ⟨e.symm w, ⟨(mem_map_iso_symm_iff e).not.mp hw, e.symm t',
      (mem_map_iso_symm_iff e).mp ht', ?_⟩, e.apply_symm_apply w⟩
    exact e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hadj)
  · rintro ⟨v, ⟨hv, t, ht, hadj⟩, rfl⟩
    exact ⟨(mem_map_iso_iff e).not.mpr hv, e t, (mem_map_iso_iff e).mpr ht,
      e.map_rel_iff.mpr hadj⟩

/-- Digraph isomorphisms preserve out-degrees (`outDegree`). -/
theorem outDegree_map (e : G.Iso G') (p : V) :
    outDegree G' (e p) = outDegree G p := by
  unfold outDegree
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hw
    exact ⟨e.symm w, e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hw),
      e.apply_symm_apply w⟩
  · rintro ⟨u, hu, rfl⟩
    exact e.map_rel_iff.mpr hu

private lemma set_part_eq_image (e : G.Iso G') (part : V → V) (t : V) :
    {x : W | e (part (e.symm x)) = e t} = e '' {v : V | part v = t} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h
    exact ⟨e.symm w, h, e.apply_symm_apply w⟩
  · rintro ⟨v, hv, rfl⟩
    simpa only [RelIso.symm_apply_apply] using hv

/-- Digraph isomorphisms preserve and reflect `IsConnectedPartition`. -/
theorem isConnectedPartition_map_iff (e : G.Iso G') (T : Finset V) (part : V → V) :
    IsConnectedPartition G' (T.map e.toEquiv.toEmbedding) (fun x => e (part (e.symm x))) ↔
      IsConnectedPartition G T part := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v
      have hv := (mem_map_iso_iff e).mp (h.mem (e v))
      simpa only [RelIso.symm_apply_apply] using hv
    · intro t ht
      have ht' := h.self (e t) ((mem_map_iso_iff e).mpr ht)
      exact e.injective (by simpa only [RelIso.symm_apply_apply] using ht')
    · intro t ht
      have hc := h.connected (e t) ((mem_map_iso_iff e).mpr ht)
      rw [set_part_eq_image e part t] at hc
      exact (isConnectedTo_image_iff e).mp hc
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro w
      exact (mem_map_iso_iff e).mpr (h.mem (e.symm w))
    · intro w hw
      obtain ⟨t, rfl⟩ := e.surjective w
      have ht : t ∈ T := (mem_map_iso_iff e).mp hw
      simp only [RelIso.symm_apply_apply, h.self t ht]
    · intro w hw
      obtain ⟨t, rfl⟩ := e.surjective w
      have ht : t ∈ T := (mem_map_iso_iff e).mp hw
      rw [set_part_eq_image e part t]
      exact (isConnectedTo_image_iff e).mpr (h.connected t ht)

/-- Moving a split-assignment along an equivalence preserves and reflects `IsSplitAssignment`. -/
theorem isSplitAssignment_map_iff (e : V ≃ W) (T : Finset V) (w : V → ℕ) (α : V → V → ℕ) :
    IsSplitAssignment (T.map e.toEmbedding) (w ∘ e.symm) (fun x y => α (e.symm x) (e.symm y)) ↔
      IsSplitAssignment T w α := by
  simp only [IsSplitAssignment, sum_map, Function.Embedding.coeFn_mk, Function.comp_apply]
  constructor
  · intro h v hv
    have hv' := h (e v) (by simpa only [mem_map_equiv, Equiv.symm_apply_apply] using hv)
    simpa only [Equiv.symm_apply_apply] using hv'
  · intro h x hx
    obtain ⟨v, rfl⟩ := e.surjective x
    have hv : v ∉ T := by simpa only [mem_map_equiv, Equiv.symm_apply_apply] using hx
    simpa only [Equiv.symm_apply_apply] using h v hv

section Finite

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Moving an assignment along an equivalence maps `assignedTo` by the equivalence. -/
theorem assignedTo_map (e : V ≃ W) (T : Finset V) (σ : V → V) (t : V) :
    assignedTo (T.map e.toEmbedding) (fun x => e (σ (e.symm x))) (e t) =
      (assignedTo T σ t).map e.toEmbedding := by
  ext w
  simp only [assignedTo, mem_filter, mem_univ, true_and, mem_map_equiv,
    EmbeddingLike.apply_eq_iff_eq]

/-- Digraph isomorphisms preserve and reflect `IsFlowEssentialAssignment`. -/
theorem isFlowEssentialAssignment_map_iff (e : G.Iso G') (T : Finset V) (c : V → ℕ)
    (σ : V → V) :
    IsFlowEssentialAssignment G' (T.map e.toEquiv.toEmbedding) (c ∘ e.symm)
      (fun x => e (σ (e.symm x))) ↔ IsFlowEssentialAssignment G T c σ := by
  simp only [IsFlowEssentialAssignment]
  constructor
  · rintro ⟨hess, hcard⟩
    refine ⟨fun v hv => ?_, fun t ht => ?_⟩
    · have h := hess (e v) ((mem_map_iso_iff e).not.mpr hv)
      simpa only [RelIso.symm_apply_apply, isEssential_map_iff] using h
    · have h := hcard (e t) ((mem_map_iso_iff e).mpr ht)
      have heq : assignedTo (T.map e.toEquiv.toEmbedding) (fun x => e (σ (e.symm x))) (e t) =
          (assignedTo T σ t).map e.toEquiv.toEmbedding := assignedTo_map e.toEquiv T σ t
      rw [heq, card_map] at h
      simpa only [Function.comp_apply, RelIso.symm_apply_apply] using h
  · rintro ⟨hess, hcard⟩
    refine ⟨fun w hw => ?_, fun t' ht' => ?_⟩
    · obtain ⟨v, rfl⟩ := e.surjective w
      have hv : v ∉ T := (mem_map_iso_iff e).not.mp hw
      simpa only [RelIso.symm_apply_apply, isEssential_map_iff] using hess v hv
    · obtain ⟨t, rfl⟩ := e.surjective t'
      have ht : t ∈ T := (mem_map_iso_iff e).mp ht'
      have heq : assignedTo (T.map e.toEquiv.toEmbedding) (fun x => e (σ (e.symm x))) (e t) =
          (assignedTo T σ t).map e.toEquiv.toEmbedding := assignedTo_map e.toEquiv T σ t
      rw [heq, card_map]
      simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hcard t ht

/-- Digraph isomorphisms preserve and reflect `SatisfiesFlowEssentialAssignmentCondition`. -/
theorem satisfiesFlowEssentialAssignmentCondition_map_iff (e : G.Iso G') (T : Finset V)
    (c : V → ℕ) :
    SatisfiesFlowEssentialAssignmentCondition G' (T.map e.toEquiv.toEmbedding) (c ∘ e.symm) ↔
      SatisfiesFlowEssentialAssignmentCondition G T c := by
  constructor
  · rintro ⟨σ', hσ'⟩
    refine ⟨fun v => e.symm (σ' (e v)), (isFlowEssentialAssignment_map_iff e T c _).mp ?_⟩
    convert hσ' using 1
    funext x
    simp only [RelIso.apply_symm_apply]
  · rintro ⟨σ, hσ⟩
    exact ⟨fun x => e (σ (e.symm x)), (isFlowEssentialAssignment_map_iff e T c σ).mpr hσ⟩

private lemma filter_not_mem_map (e : V ≃ W) (T : Finset V) :
    (univ.filter fun w : W => w ∉ T.map e.toEmbedding) =
      (univ.filter fun v : V => v ∉ T).map e.toEmbedding := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_map_equiv]

/-- Digraph isomorphisms preserve and reflect `IsSplitAssignmentWitness`. -/
theorem isSplitAssignmentWitness_map_iff (e : G.Iso G') (T : Finset V) (c w : V → ℕ)
    (α : V → V → ℕ) :
    IsSplitAssignmentWitness G' (T.map e.toEquiv.toEmbedding) (c ∘ e.symm) (w ∘ e.symm)
      (fun x y => α (e.symm x) (e.symm y)) ↔ IsSplitAssignmentWitness G T c w α := by
  constructor
  · intro h
    refine ⟨(isSplitAssignment_map_iff e.toEquiv T w α).mp h.isSplitAssignment, ?_, ?_⟩
    · intro v hv t ht hpos
      have hpos' : 0 < α (e.symm (e v)) (e.symm (e t)) := by
        simpa only [RelIso.symm_apply_apply] using hpos
      exact (isEssential_map_iff e T t v).mp
        (h.isEssential (e v) ((mem_map_iso_iff e).not.mpr hv)
          (e t) ((mem_map_iso_iff e).mpr ht) hpos')
    · intro t ht
      have hle := h.sum_le (e t) ((mem_map_iso_iff e).mpr ht)
      rw [filter_not_mem_map e.toEquiv T, sum_map] at hle
      simpa only [Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv, RelIso.symm_apply_apply,
        Function.comp_apply] using hle
  · intro h
    refine ⟨(isSplitAssignment_map_iff e.toEquiv T w α).mpr h.isSplitAssignment, ?_, ?_⟩
    · intro x hx y hy hpos
      obtain ⟨v, rfl⟩ := e.surjective x
      obtain ⟨t, rfl⟩ := e.surjective y
      have hpos' : 0 < α v t := by simpa only [RelIso.symm_apply_apply] using hpos
      exact (isEssential_map_iff e T t v).mpr
        (h.isEssential v ((mem_map_iso_iff e).not.mp hx) t ((mem_map_iso_iff e).mp hy) hpos')
    · intro y hy
      obtain ⟨t, rfl⟩ := e.surjective y
      rw [filter_not_mem_map e.toEquiv T, sum_map]
      simpa only [Function.Embedding.coeFn_mk, RelIso.coe_fn_toEquiv, RelIso.symm_apply_apply,
        Function.comp_apply] using h.sum_le t ((mem_map_iso_iff e).mp hy)

/-- Digraph isomorphisms preserve and reflect `SatisfiesSplitAssignmentCondition`. -/
theorem satisfiesSplitAssignmentCondition_map_iff (e : G.Iso G') (T : Finset V) (c w : V → ℕ) :
    SatisfiesSplitAssignmentCondition G' (T.map e.toEquiv.toEmbedding) (c ∘ e.symm)
      (w ∘ e.symm) ↔ SatisfiesSplitAssignmentCondition G T c w := by
  constructor
  · rintro ⟨α', hα'⟩
    refine ⟨fun u v => α' (e u) (e v),
      (isSplitAssignmentWitness_map_iff e T c w _).mp ?_⟩
    convert hα' using 1
    funext x y
    simp only [RelIso.apply_symm_apply]
  · rintro ⟨α, hα⟩
    exact ⟨fun x y => α (e.symm x) (e.symm y),
      (isSplitAssignmentWitness_map_iff e T c w α).mpr hα⟩

/-- Moving a partition along an equivalence maps `partOf` by the equivalence. -/
theorem partOf_map (e : V ≃ W) (part : V → V) (t : V) :
    partOf (fun x => e (part (e.symm x))) (e t) = (partOf part t).map e.toEmbedding := by
  ext w
  simp only [partOf, mem_filter, mem_univ, true_and, mem_map_equiv, EmbeddingLike.apply_eq_iff_eq]

/-- Digraph isomorphisms preserve and reflect `IsGLPartition`. -/
theorem isGLPartition_map_iff (e : G.Iso G') (T : Finset V) (c : V → ℕ) (part : V → V) :
    IsGLPartition G' (T.map e.toEquiv.toEmbedding) (c ∘ e.symm)
      (fun x => e (part (e.symm x))) ↔ IsGLPartition G T c part := by
  constructor
  · intro h
    refine ⟨(isConnectedPartition_map_iff e T part).mp h.isConnectedPartition, fun t ht => ?_⟩
    have hc := h.card_partOf (e t) ((mem_map_iso_iff e).mpr ht)
    have heq : partOf (fun x => e (part (e.symm x))) (e t) =
        (partOf part t).map e.toEquiv.toEmbedding := partOf_map e.toEquiv part t
    rw [heq, card_map] at hc
    simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hc
  · intro h
    refine ⟨(isConnectedPartition_map_iff e T part).mpr h.isConnectedPartition, fun w hw => ?_⟩
    obtain ⟨t, rfl⟩ := e.surjective w
    have heq : partOf (fun x => e (part (e.symm x))) (e t) =
        (partOf part t).map e.toEquiv.toEmbedding := partOf_map e.toEquiv part t
    rw [heq, card_map]
    simpa only [Function.comp_apply, RelIso.symm_apply_apply] using
      h.card_partOf t ((mem_map_iso_iff e).mp hw)

/-- Moving a partition and weight function along an equivalence preserves `partWeight`. -/
theorem partWeight_map (e : V ≃ W) (T : Finset V) (w : V → ℕ) (part : V → V) (t : V) :
    partWeight (T.map e.toEmbedding) (w ∘ e.symm) (fun x => e (part (e.symm x))) (e t) =
      partWeight T w part t := by
  unfold partWeight
  have hfilter : ((partOf (fun x => e (part (e.symm x))) (e t)).filter
      (· ∉ T.map e.toEmbedding)) =
      ((partOf part t).filter (· ∉ T)).map e.toEmbedding := by
    ext x
    simp only [mem_filter, partOf_map, mem_map_equiv]
  rw [hfilter, sum_map]
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply]

/-- Moving a weight function along an equivalence preserves `maxWeight`. -/
theorem maxWeight_map (e : V ≃ W) (T : Finset V) (w : V → ℕ) :
    maxWeight (T.map e.toEmbedding) (w ∘ e.symm) = maxWeight T w := by
  unfold maxWeight
  rw [filter_not_mem_map e T, sup_map]
  simp only [Function.comp_def, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

end Finite

end Papers.arxiv_2608_30945

end
