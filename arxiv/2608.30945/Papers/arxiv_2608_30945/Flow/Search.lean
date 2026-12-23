/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2608_30945.Basic.Network
import Mathlib.Data.List.Chain

/-!
# Correctness of breadth-first search in the residual matrix

Proves that the breadth-first search `search` and parent-following reconstruction `Search.pathTo` of
`Papers.arxiv_2608_30945.Algorithm.MaxFlow` find a shortest augmenting path in the sense of
`Cslib.Algorithms.Lean.MaxFlow.Network.Flow.IsShortestAugmentingPath` whenever the sink is
reachable, and return `none` when no augmenting path exists.

The proof tracks exact `resDist` layers across iterations of `Search.next`: after `k` layers,
`reached` contains all vertices at residual distance at most `k`, `layer` contains those at
distance exactly `k`, and every reached non-source vertex points to a parent one layer closer along
a positive residual arc.

## Main results

* `not_exists_augmentingPath_of_search_pathTo_eq_none`: if `Search.pathTo` returns `none`, then no
  augmenting path exists.
* `exists_isShortestAugmentingPath_of_search_pathTo_eq_some`: if `Search.pathTo` returns
  `some path`, then `path` is the `Fin.val`-image of a shortest augmenting path.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

section ListHelpers

/-- In-bounds `List.getD` reads the element at index `i`. -/
private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- For an in-bounds index, `List.getD` does not depend on the default value. -/
private theorem getD_default_irrel {α : Type*} (l : List α) (d₁ d₂ : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d₁ = l.getD i d₂ := by
  rw [getD_eq_getElem_of_lt l d₁ hi, getD_eq_getElem_of_lt l d₂ hi]

/-- Reading an entry of `List.set` via `List.getD` at an in-bounds index. -/
private theorem getD_set_of_lt {α : Type*} (l : List α) (i : ℕ) (x d : α) {j : ℕ}
    (hj : j < l.length) :
    (l.set i x).getD j d = if j = i then x else l.getD j d := by
  have hj' : j < (l.set i x).length := by rwa [List.length_set]
  rw [getD_eq_getElem_of_lt _ d hj', getD_eq_getElem_of_lt _ d hj, List.getElem_set]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, hij, ↓reduceIte]

/-- Folding a step that ignores list elements iterates the step `l.length` times. -/
private theorem foldl_const_eq_iterate {α β : Type*} (l : List α) (g : β → β) (init : β) :
    l.foldl (fun x _ => g x) init = g^[l.length] init := by
  induction l generalizing init with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply, ih]

end ListHelpers

section BFSInvariant

variable {cap res : List (List ℕ)} {s t : Fin cap.length}

/-- One candidate-neighbor relaxation step inside `Search.next`. -/
private def relaxNode (res : List (List ℕ)) (u : ℕ) (acc : Search) (w : ℕ) : Search :=
  if !(acc.reached.getD w true) && 0 < entry res u w then
    { reached := acc.reached.set w true, parent := acc.parent.set w u,
      layer := acc.layer ++ [w] }
  else acc

/-- Relaxing all candidate out-neighbors of `u` inside `Search.next`. -/
private def relaxLayer (res : List (List ℕ)) (acc : Search) (u : ℕ) : Search :=
  (List.range res.length).foldl (relaxNode res u) acc

/-- `Search.next` equals folding `relaxLayer` over `S.layer`. -/
private theorem searchNext_eq_foldl (res : List (List ℕ)) (S : Search) :
    Search.next res S = S.layer.foldl (relaxLayer res) { S with layer := [] } := rfl

/-- Loop invariant for `(Search.next res)^[k] (Search.start N s)`: `reached` contains all vertices
at residual distance `≤ k`, `layer` contains those at distance `= k`, and every reached non-source
vertex has a parent at distance one less connected by a positive residual arc. -/
private structure LayerInv (f : (network cap s t).Flow) (k : ℕ) (S : Search) : Prop where
  len_reached : S.reached.length = cap.length
  len_parent : S.parent.length = cap.length
  reached_iff : ∀ v : Fin cap.length,
    S.reached.getD v.1 false = true ↔ f.resDist v ≤ k ∧ f.resDist v < cap.length
  layer_iff : ∀ x : ℕ,
    x ∈ S.layer ↔ ∃ v : Fin cap.length, v.1 = x ∧ f.resDist v = k ∧ f.resDist v < cap.length
  parent_spec : ∀ v : Fin cap.length,
    0 < f.resDist v → f.resDist v ≤ k → f.resDist v < cap.length →
    ∃ u : Fin cap.length,
      S.parent.getD v.1 s.1 = u.1 ∧ f.resDist v = f.resDist u + 1 ∧ 0 < f.resCap u v

/-- Inner fold invariant during one call to `Search.next res S₀`. -/
private structure StepInv (f : (network cap s t).Flow) (k : ℕ) (S₀ acc : Search) : Prop where
  len_reached : acc.reached.length = cap.length
  len_parent : acc.parent.length = cap.length
  mono_reached : ∀ v : Fin cap.length,
    S₀.reached.getD v.1 false = true → acc.reached.getD v.1 false = true
  mono_parent : ∀ v : Fin cap.length,
    S₀.reached.getD v.1 false = true → acc.parent.getD v.1 s.1 = S₀.parent.getD v.1 s.1
  reached_bound : ∀ v : Fin cap.length,
    acc.reached.getD v.1 false = true → f.resDist v ≤ k + 1 ∧ f.resDist v < cap.length
  layer_iff : ∀ x : ℕ,
    x ∈ acc.layer ↔
      ∃ v : Fin cap.length,
        v.1 = x ∧ f.resDist v = k + 1 ∧ f.resDist v < cap.length ∧
        acc.reached.getD v.1 false = true
  parent_spec : ∀ v : Fin cap.length,
    acc.reached.getD v.1 false = true → 0 < f.resDist v →
    ∃ u : Fin cap.length,
      acc.parent.getD v.1 s.1 = u.1 ∧ f.resDist v = f.resDist u + 1 ∧ 0 < f.resCap u v

/-- `relaxNode` preserves the length of `reached`. -/
private theorem length_reached_relaxNode (res : List (List ℕ)) (u : ℕ) (acc : Search) (w : ℕ) :
    (relaxNode res u acc w).reached.length = acc.reached.length := by
  unfold relaxNode
  split_ifs
  · exact List.length_set
  · rfl

/-- `relaxNode` never marks a reached vertex as unreached. -/
private theorem relaxNode_reached_mono (res : List (List ℕ)) (u w : ℕ) {acc : Search}
    {v : ℕ} (hv : v < acc.reached.length) (h : acc.reached.getD v false = true) :
    (relaxNode res u acc w).reached.getD v false = true := by
  unfold relaxNode
  split_ifs
  · rw [getD_set_of_lt _ _ _ _ hv]
    split_ifs <;> simp only [h]
  · exact h

/-- If `(u, w)` has positive residual capacity, `relaxNode` leaves `w` marked reached. -/
private theorem relaxNode_reaches_self (res : List (List ℕ)) (u : ℕ) {acc : Search}
    {w : ℕ} (hw : w < acc.reached.length) (hpos : 0 < entry res u w) :
    (relaxNode res u acc w).reached.getD w false = true := by
  unfold relaxNode
  have hdef : acc.reached.getD w true = acc.reached.getD w false :=
    getD_default_irrel acc.reached true false hw
  cases hcur : acc.reached.getD w false with
  | true =>
    have hcond : (!(acc.reached.getD w true) && decide (0 < entry res u w)) = false := by
      rw [hdef, hcur]; rfl
    rw [ite_eq_right (by simp only [hcond, Bool.false_eq_true, not_false_eq_true])]
    exact hcur
  | false =>
    have hcond : (!(acc.reached.getD w true) && decide (0 < entry res u w)) = true := by
      rw [hdef, hcur]; simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]; exact hpos
    rw [ite_eq_left (by simp only [hcond])]
    rw [getD_set_of_lt _ _ _ _ hw, ite_eq_left rfl]

/-- A newly discovered neighbor `w₀` of a distance-`k` vertex `u₀` has exact distance `k + 1` and
is strictly below `cap.length`. -/
private theorem resDist_eq_succ_of_unreached {f : (network cap s t).Flow} {k : ℕ} {S₀ : Search}
    (hL : LayerInv f k S₀) {u₀ w₀ : Fin cap.length}
    (hu_dist : f.resDist u₀ = k) (hu_lt : f.resDist u₀ < cap.length)
    (hw_unreached : S₀.reached.getD w₀.1 false = false) (hpos : 0 < f.resCap u₀ w₀) :
    f.resDist w₀ = k + 1 ∧ f.resDist w₀ < cap.length := by
  have hle : f.resDist w₀ ≤ k + 1 := by
    rw [← hu_dist]
    exact f.resDist_le_add_one_of_pos_resCap hpos
  have hu_reach : f.ResReachable s u₀ := by
    have hcard : f.resDist u₀ < Fintype.card (Fin cap.length) := by
      rwa [Fintype.card_fin]
    exact (f.resDist_lt_card_iff_resReachable u₀).mp hcard
  have hw_reach : f.ResReachable s w₀ := Relation.ReflTransGen.tail hu_reach hpos
  have hw_lt : f.resDist w₀ < cap.length := by
    have hcard := (f.resDist_lt_card_iff_resReachable w₀).mpr hw_reach
    rwa [Fintype.card_fin] at hcard
  have hnotle : ¬ f.resDist w₀ ≤ k := by
    intro hwk
    have ht : S₀.reached.getD w₀.1 false = true := (hL.reached_iff w₀).mpr ⟨hwk, hw_lt⟩
    rw [hw_unreached] at ht
    exact Bool.false_ne_true ht
  exact ⟨by omega, hw_lt⟩

/-- Discovering `w₀` at distance `k + 1` maintains the layer characterization of `StepInv`. -/
private theorem stepInv_discover_layer_iff {f : (network cap s t).Flow} {k : ℕ} {S₀ acc : Search}
    (hS : StepInv f k S₀ acc) {w₀ : Fin cap.length}
    (hw_dist : f.resDist w₀ = k + 1) (hw_lt : f.resDist w₀ < cap.length) (x : ℕ) :
    x ∈ acc.layer ++ [w₀.1] ↔
      ∃ v : Fin cap.length, v.1 = x ∧ f.resDist v = k + 1 ∧ f.resDist v < cap.length ∧
        (acc.reached.set w₀.1 true).getD v.1 false = true := by
  have hw_lt_acc : w₀.1 < acc.reached.length := by rw [hS.len_reached]; exact w₀.2
  rw [List.mem_append, List.mem_singleton, hS.layer_iff x]
  constructor
  · rintro (⟨v, rfl, hvd, hvlt, hvr⟩ | rfl)
    · refine ⟨v, rfl, hvd, hvlt, ?_⟩
      have hv_lt : v.1 < acc.reached.length := by rw [hS.len_reached]; exact v.2
      rw [getD_set_of_lt _ _ _ _ hv_lt]
      split_ifs
      · rfl
      · exact hvr
    · exact ⟨w₀, rfl, hw_dist, hw_lt, by
        rw [getD_set_of_lt _ _ _ _ hw_lt_acc, ite_eq_left rfl]⟩
  · rintro ⟨v, rfl, hvd, hvlt, hvr⟩
    by_cases hvw : v.1 = w₀.1
    · exact Or.inr hvw
    · have hv_lt : v.1 < acc.reached.length := by rw [hS.len_reached]; exact v.2
      rw [getD_set_of_lt _ _ _ _ hv_lt, ite_eq_right hvw] at hvr
      exact Or.inl ⟨v, rfl, hvd, hvlt, hvr⟩

/-- Discovering `w₀` from `u₀` maintains the parent invariant of `StepInv`. -/
private theorem stepInv_discover_parent_spec {f : (network cap s t).Flow} {k : ℕ} {S₀ acc : Search}
    (hS : StepInv f k S₀ acc) {u₀ w₀ : Fin cap.length}
    (hu_dist : f.resDist u₀ = k) (hw_dist : f.resDist w₀ = k + 1) (hpos : 0 < f.resCap u₀ w₀)
    (v : Fin cap.length) (hv : (acc.reached.set w₀.1 true).getD v.1 false = true)
    (hvpos : 0 < f.resDist v) :
    ∃ u : Fin cap.length,
      (acc.parent.set w₀.1 u₀.1).getD v.1 s.1 = u.1 ∧
        f.resDist v = f.resDist u + 1 ∧ 0 < f.resCap u v := by
  have hv_lt_r : v.1 < acc.reached.length := by rw [hS.len_reached]; exact v.2
  have hv_lt_p : v.1 < acc.parent.length := by rw [hS.len_parent]; exact v.2
  rw [getD_set_of_lt _ _ _ _ hv_lt_r] at hv
  rw [getD_set_of_lt _ _ _ _ hv_lt_p]
  by_cases hvw : v.1 = w₀.1
  · have : v = w₀ := Fin.ext hvw
    subst this
    rw [ite_eq_left rfl]
    exact ⟨u₀, rfl, by omega, hpos⟩
  · rw [ite_eq_right hvw] at hv ⊢
    exact hS.parent_spec v hv hvpos

/-- `relaxNode` preserves `StepInv` when `u₀` lies at distance `k < cap.length` and `w₀ : Fin N`. -/
private theorem stepInv_relaxNode {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    {k : ℕ} {S₀ acc : Search} (hL : LayerInv f k S₀) (hS : StepInv f k S₀ acc)
    {u₀ w₀ : Fin cap.length} (hu_dist : f.resDist u₀ = k) (hu_lt : f.resDist u₀ < cap.length) :
    StepInv f k S₀ (relaxNode res u₀.1 acc w₀.1) := by
  unfold relaxNode
  split_ifs with hcond
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    obtain ⟨hacc_false, hpos_entry⟩ := hcond
    have hw_lt_acc : w₀.1 < acc.reached.length := by rw [hS.len_reached]; exact w₀.2
    have hacc_f : acc.reached.getD w₀.1 false = false := by
      rwa [← getD_default_irrel acc.reached true false hw_lt_acc]
    have hS0_f : S₀.reached.getD w₀.1 false = false := by
      cases h : S₀.reached.getD w₀.1 false with
      | false => rfl
      | true =>
        have := hS.mono_reached w₀ h
        rw [hacc_f] at this
        exact absurd this Bool.false_ne_true
    have hpos : 0 < f.resCap u₀ w₀ := by rwa [← hres u₀ w₀]
    obtain ⟨hw_dist, hw_lt⟩ := resDist_eq_succ_of_unreached hL hu_dist hu_lt hS0_f hpos
    refine ⟨by rw [List.length_set, hS.len_reached], by rw [List.length_set, hS.len_parent],
      ?_, ?_, ?_, stepInv_discover_layer_iff hS hw_dist hw_lt,
      stepInv_discover_parent_spec hS hu_dist hw_dist hpos⟩
    · intro v hv
      have hv_lt : v.1 < acc.reached.length := by rw [hS.len_reached]; exact v.2
      rw [getD_set_of_lt _ _ _ _ hv_lt]
      split_ifs
      · rfl
      · exact hS.mono_reached v hv
    · intro v hv
      have hv_lt : v.1 < acc.parent.length := by rw [hS.len_parent]; exact v.2
      have hv_ne : v.1 ≠ w₀.1 := by
        intro heq
        rw [Fin.ext heq, hS0_f] at hv
        exact Bool.false_ne_true hv
      rw [getD_set_of_lt _ _ _ _ hv_lt, ite_eq_right hv_ne]
      exact hS.mono_parent v hv
    · intro v hv
      have hv_lt : v.1 < acc.reached.length := by rw [hS.len_reached]; exact v.2
      rw [getD_set_of_lt _ _ _ _ hv_lt] at hv
      by_cases hvw : v.1 = w₀.1
      · rw [Fin.ext hvw]; exact ⟨by omega, hw_lt⟩
      · rw [ite_eq_right hvw] at hv
        exact hS.reached_bound v hv
  · exact hS

/-- Folding `relaxNode` over a list of valid vertex indices preserves `reached.length` and
`reached = true`. -/
private theorem foldl_relaxNode_reached_mono (res : List (List ℕ)) (u : ℕ) (ws : List ℕ)
    {acc : Search} {v : ℕ} (hv : v < acc.reached.length)
    (h : acc.reached.getD v false = true) :
    (ws.foldl (relaxNode res u) acc).reached.length = acc.reached.length ∧
      (ws.foldl (relaxNode res u) acc).reached.getD v false = true := by
  induction ws generalizing acc with
  | nil => exact ⟨rfl, h⟩
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hlen := length_reached_relaxNode res u acc w
    have h1 := relaxNode_reached_mono res u w hv h
    have hv' : v < (relaxNode res u acc w).reached.length := by rw [hlen]; exact hv
    have ⟨h2, h3⟩ := ih hv' h1
    exact ⟨h2.trans hlen, h3⟩

/-- Folding `relaxNode` over `ws` marks any `w ∈ ws` with positive residual capacity from `u` as
reached. -/
private theorem foldl_relaxNode_reaches (res : List (List ℕ)) (u : ℕ) (ws : List ℕ)
    {acc : Search} {w : ℕ} (hw_mem : w ∈ ws) (hw_lt : w < acc.reached.length)
    (hpos : 0 < entry res u w) :
    (ws.foldl (relaxNode res u) acc).reached.getD w false = true := by
  induction ws generalizing acc with
  | nil => exact absurd hw_mem (List.not_mem_nil)
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hlen := length_reached_relaxNode res u acc a
    have hw_lt' : w < (relaxNode res u acc a).reached.length := by rw [hlen]; exact hw_lt
    rcases List.mem_cons.mp hw_mem with rfl | hmem
    · exact (foldl_relaxNode_reached_mono res u rest hw_lt'
        (relaxNode_reaches_self res u hw_lt hpos)).right
    · exact ih hmem hw_lt'

/-- Folding `relaxNode` over a list of indices `< cap.length` preserves `StepInv`. -/
private theorem foldl_relaxNode_stepInv {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    {k : ℕ} {S₀ acc : Search} (hL : LayerInv f k S₀) (hS : StepInv f k S₀ acc)
    {u₀ : Fin cap.length} (hu_dist : f.resDist u₀ = k) (hu_lt : f.resDist u₀ < cap.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < cap.length) :
    StepInv f k S₀ (ws.foldl (relaxNode res u₀.1) acc) := by
  induction ws generalizing acc with
  | nil => exact hS
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hw_lt : w < cap.length := hws w List.mem_cons_self
    have hS' := stepInv_relaxNode hres hL hS hu_dist hu_lt (w₀ := ⟨w, hw_lt⟩)
    exact ih hS' (fun x hx => hws x (List.mem_cons_of_mem w hx))

/-- `relaxLayer` preserves `StepInv` for a distance-`k` vertex `u₀`. -/
private theorem stepInv_relaxLayer (hres_len : res.length = cap.length)
    {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    {k : ℕ} {S₀ acc : Search} (hL : LayerInv f k S₀) (hS : StepInv f k S₀ acc)
    {u₀ : Fin cap.length} (hu_dist : f.resDist u₀ = k) (hu_lt : f.resDist u₀ < cap.length) :
    StepInv f k S₀ (relaxLayer res acc u₀.1) := by
  apply foldl_relaxNode_stepInv hres hL hS hu_dist hu_lt
  intro w hw
  rw [List.mem_range, hres_len] at hw
  exact hw

/-- Folding `relaxLayer` over a list of distance-`k` vertices preserves `StepInv`. -/
private theorem foldl_relaxLayer_stepInv (hres_len : res.length = cap.length)
    {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    {k : ℕ} {S₀ acc : Search} (hL : LayerInv f k S₀) (hS : StepInv f k S₀ acc)
    (us : List ℕ)
    (hus : ∀ u ∈ us, ∃ u₀ : Fin cap.length, u₀.1 = u ∧ f.resDist u₀ = k ∧
      f.resDist u₀ < cap.length) :
    StepInv f k S₀ (us.foldl (relaxLayer res) acc) := by
  induction us generalizing acc with
  | nil => exact hS
  | cons u rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨u₀, rfl, hud, hult⟩ := hus u List.mem_cons_self
    have hS' := stepInv_relaxLayer hres_len hres hL hS hud hult
    exact ih hS' (fun x hx => hus x (List.mem_cons_of_mem u₀.1 hx))

/-- Folding `relaxLayer` preserves `reached = true`. -/
private theorem foldl_relaxLayer_reached_mono (res : List (List ℕ)) (us : List ℕ)
    {acc : Search} {v : ℕ} (hv : v < acc.reached.length)
    (h : acc.reached.getD v false = true) :
    (us.foldl (relaxLayer res) acc).reached.length = acc.reached.length ∧
      (us.foldl (relaxLayer res) acc).reached.getD v false = true := by
  induction us generalizing acc with
  | nil => exact ⟨rfl, h⟩
  | cons u rest ih =>
    simp only [List.foldl_cons]
    have ⟨hlen, h1⟩ := foldl_relaxNode_reached_mono res u (List.range res.length) hv h
    have hv' : v < (relaxLayer res acc u).reached.length := by
      dsimp only [relaxLayer]; rw [hlen]; exact hv
    have ⟨h2, h3⟩ := ih hv' h1
    exact ⟨h2.trans hlen, h3⟩

/-- Folding `relaxLayer` over `us` reaches every neighbor `w < res.length` of every `u ∈ us` with
positive residual capacity. -/
private theorem foldl_relaxLayer_reaches (res : List (List ℕ)) (us : List ℕ)
    {acc : Search} {u w : ℕ} (hu : u ∈ us) (hw_res : w < res.length)
    (hw_acc : w < acc.reached.length) (hpos : 0 < entry res u w) :
    (us.foldl (relaxLayer res) acc).reached.getD w false = true := by
  induction us generalizing acc with
  | nil => exact absurd hu List.not_mem_nil
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hlen : (relaxLayer res acc a).reached.length = acc.reached.length := by
      have hlen_go : ∀ ws : List ℕ, ∀ s : Search,
          (ws.foldl (relaxNode res a) s).reached.length = s.reached.length := by
        intro ws
        induction ws with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro s
          simp only [List.foldl_cons, ihx, length_reached_relaxNode]
      exact hlen_go (List.range res.length) acc
    have hw_acc' : w < (relaxLayer res acc a).reached.length := by rw [hlen]; exact hw_acc
    rcases List.mem_cons.mp hu with rfl | hmem
    · have h1 : (relaxLayer res acc u).reached.getD w false = true :=
        foldl_relaxNode_reaches res u (List.range res.length)
          (List.mem_range.mpr hw_res) hw_acc hpos
      exact (foldl_relaxLayer_reached_mono res rest hw_acc' h1).right
    · exact ih hmem hw_acc'

/-- Initial `StepInv` holds for `{ S₀ with layer := [] }`. -/
private theorem stepInv_init {f : (network cap s t).Flow} {k : ℕ} {S₀ : Search}
    (hL : LayerInv f k S₀) : StepInv f k S₀ { S₀ with layer := [] } where
  len_reached := hL.len_reached
  len_parent := hL.len_parent
  mono_reached _ h := h
  mono_parent _ _ := rfl
  reached_bound v hv := by
    obtain ⟨hle, hlt⟩ := (hL.reached_iff v).mp hv
    exact ⟨Nat.le_succ_of_le hle, hlt⟩
  layer_iff x := by
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨v, _, hvd, _, hvr⟩
    obtain ⟨hle, _⟩ := (hL.reached_iff v).mp hvr
    omega
  parent_spec v hv hvpos := by
    obtain ⟨hle, hlt⟩ := (hL.reached_iff v).mp hv
    exact hL.parent_spec v hvpos hle hlt

/-- The initial search state `Search.start cap.length s.1` satisfies `LayerInv f 0`. -/
private theorem layerInv_start (f : (network cap s t).Flow) :
    LayerInv f 0 (Search.start cap.length s.1) where
  len_reached := by simp only [Search.start, List.length_map, List.length_range]
  len_parent := by simp only [Search.start, List.length_replicate]
  reached_iff v := by
    have hv_lt : v.1 < ((List.range cap.length).map (· == s.1)).length := by
      simp only [List.length_map, List.length_range]; exact v.2
    simp only [Search.start, getD_eq_getElem_of_lt _ _ hv_lt, List.getElem_map,
      List.getElem_range, beq_iff_eq]
    constructor
    · intro hvs
      have : v = s := Fin.ext hvs
      have h0 : f.resDist s = 0 := f.resDist_source
      rw [this, h0]
      exact ⟨Nat.le_refl 0, by omega⟩
    · rintro ⟨hle, _⟩
      have h0 : f.resDist v = 0 := Nat.eq_zero_of_le_zero hle
      exact congrArg Fin.val (f.eq_source_of_resDist_eq_zero h0)
  layer_iff x := by
    simp only [Search.start, List.mem_singleton]
    constructor
    · rintro rfl
      have h0 : f.resDist s = 0 := f.resDist_source
      exact ⟨s, rfl, h0, by rw [h0]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt⟩
    · rintro ⟨v, rfl, h0, _⟩
      exact congrArg Fin.val (f.eq_source_of_resDist_eq_zero h0)
  parent_spec _ hpos hle _ := absurd hpos (by omega)

/-- One call to `Search.next` advances `LayerInv` from layer `k` to layer `k + 1`. -/
private theorem layerInv_next (hres_len : res.length = cap.length)
    {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    {k : ℕ} {S : Search} (hL : LayerInv f k S) :
    LayerInv f (k + 1) (Search.next res S) := by
  have hS : StepInv f k S (Search.next res S) := by
    rw [searchNext_eq_foldl]
    exact foldl_relaxLayer_stepInv hres_len hres hL (stepInv_init hL) S.layer
      (fun u hu => (hL.layer_iff u).mp hu)
  have hreached : ∀ v : Fin cap.length,
      (Search.next res S).reached.getD v.1 false = true ↔
        f.resDist v ≤ k + 1 ∧ f.resDist v < cap.length := by
    intro v
    constructor
    · exact hS.reached_bound v
    · rintro ⟨hle, hlt⟩
      by_cases hk : f.resDist v ≤ k
      · exact hS.mono_reached v ((hL.reached_iff v).mpr ⟨hk, hlt⟩)
      · have hdist : f.resDist v = k + 1 := by omega
        have hklt : k + 1 < Fintype.card (Fin cap.length) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨u₀, hu_dist, hpos⟩ := f.exists_pred_of_resDist_eq_succ hklt hdist
        have hu_mem : u₀.1 ∈ S.layer :=
          (hL.layer_iff u₀.1).mpr ⟨u₀, rfl, hu_dist, by omega⟩
        rw [searchNext_eq_foldl]
        exact foldl_relaxLayer_reaches res S.layer hu_mem
          (by rw [hres_len]; exact v.2) (by rw [hL.len_reached]; exact v.2)
          (by rw [hres u₀ v]; exact hpos)
  refine ⟨hS.len_reached, hS.len_parent, hreached, ?_, ?_⟩
  · intro x
    rw [hS.layer_iff x]
    constructor
    · rintro ⟨v, rfl, hvd, hvlt, _⟩
      exact ⟨v, rfl, hvd, hvlt⟩
    · rintro ⟨v, rfl, hvd, hvlt⟩
      exact ⟨v, rfl, hvd, hvlt, (hreached v).mpr ⟨by omega, hvlt⟩⟩
  · intro v hpos hle hlt
    exact hS.parent_spec v ((hreached v).mpr ⟨hle, hlt⟩) hpos

/-- After `cap.length` layers, `search res s.1` satisfies `LayerInv f cap.length`. -/
private theorem layerInv_search (hres_len : res.length = cap.length)
    {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w) :
    LayerInv f cap.length (search res s.1) := by
  unfold search
  rw [hres_len]
  have hgo : ∀ k : ℕ, LayerInv f k ((Search.next res)^[k] (Search.start cap.length s.1)) := by
    intro k
    induction k with
    | zero => exact layerInv_start f
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact layerInv_next hres_len hres ih
  exact hgo cap.length

end BFSInvariant

section PathReconstruction

variable {cap res : List (List ℕ)} {s t : Fin cap.length}

/-- One parent-following step inside `Search.pathTo`. -/
private def pathStep (S : Search) (s : ℕ) (path : List ℕ) : List ℕ :=
  match path with
  | u :: _ => if u = s then path else S.parent.getD u s :: path
  | [] => path

/-- Loop invariant for `m` iterations of `pathStep` starting from `[t.1]`. -/
private structure PathInv (f : (network cap s t).Flow) (S : Search) (m : ℕ)
    (p : List (Fin cap.length)) : Prop where
  map_eq : p.map Fin.val = (pathStep S s.1)^[m] [t.1]
  head_exists : ∃ h : Fin cap.length, p.head? = some h ∧ f.resDist h = f.resDist t - m
  last_eq : p.getLast? = some t
  len_arcs : (pathArcs p).length = min m (f.resDist t)
  arcs_spec : ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 ∧ f.resDist e.2 = f.resDist e.1 + 1

/-- Base case `m = 0` for parent-following path reconstruction. -/
private theorem pathInv_zero (f : (network cap s t).Flow) (S : Search) :
    PathInv f S 0 [t] where
  map_eq := rfl
  head_exists := ⟨t, rfl, by omega⟩
  last_eq := rfl
  len_arcs := by simp only [pathArcs_singleton, List.length_nil, Nat.zero_min]
  arcs_spec _ he := absurd he List.not_mem_nil

/-- Inductive step for parent-following path reconstruction. -/
private theorem pathInv_succ {f : (network cap s t).Flow} {S : Search}
    (hL : LayerInv f cap.length S) (ht_lt : f.resDist t < cap.length)
    {m : ℕ} {p : List (Fin cap.length)} (hp : PathInv f S m p) :
    ∃ p' : List (Fin cap.length), PathInv f S (m + 1) p' := by
  obtain ⟨h, hh_head, hh_dist⟩ := hp.head_exists
  cases hp_eq : p with
  | nil => rw [hp_eq] at hh_head; exact absurd hh_head (by simp)
  | cons x rest =>
    rw [hp_eq] at hh_head
    have hxh : x = h := Option.some.inj hh_head
    subst hxh
    by_cases hxs : x = s
    · have hzero : f.resDist x = 0 := by rw [hxs]; exact f.resDist_source
      refine ⟨x :: rest, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ← hp.map_eq, hp_eq, List.map_cons, pathStep,
          ite_eq_left (congrArg Fin.val hxs)]
      · exact ⟨x, rfl, by omega⟩
      · rw [← hp_eq]; exact hp.last_eq
      · rw [← hp_eq, hp.len_arcs]; omega
      · rw [← hp_eq]; exact hp.arcs_spec
    · have hxpos : 0 < f.resDist x := by
        cases h0 : f.resDist x with
        | zero => exact absurd (f.eq_source_of_resDist_eq_zero h0) hxs
        | succ _ => exact Nat.succ_pos _
      have hxlt : f.resDist x < cap.length := by omega
      obtain ⟨u, hu_par, hu_dist, hu_pos⟩ :=
        hL.parent_spec x hxpos (Nat.le_of_lt hxlt) hxlt
      refine ⟨u :: x :: rest, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ← hp.map_eq, hp_eq, List.map_cons, List.map_cons,
          pathStep, ite_eq_right (fun heq => hxs (Fin.ext heq)), hu_par]
      · exact ⟨u, rfl, by omega⟩
      · rw [List.getLast?_cons_cons, ← hp_eq]; exact hp.last_eq
      · rw [pathArcs_cons_cons, List.length_cons, ← hp_eq, hp.len_arcs]
        omega
      · intro e he
        rw [pathArcs_cons_cons] at he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨hu_pos, hu_dist⟩
        · rw [← hp_eq] at hmem; exact hp.arcs_spec e hmem

/-- A list along which `f.resDist` strictly increases has no duplicate vertices. -/
private theorem nodup_of_resDist_step {f : (network cap s t).Flow} {p : List (Fin cap.length)}
    (hstep : ∀ e ∈ pathArcs p, f.resDist e.2 = f.resDist e.1 + 1) : p.Nodup := by
  have hchain : p.IsChain (fun u v => f.resDist u < f.resDist v) := by
    rw [← forall_mem_pathArcs_iff_isChain]
    intro e he
    have := hstep e he
    omega
  have hpair : p.Pairwise (fun u v => f.resDist u < f.resDist v) :=
    hchain.pairwise
  exact hpair.imp (fun hlt heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt)

/-- If `Search.pathTo` after `search res s.1` returns `none`, then `f` admits no augmenting path. -/
theorem not_exists_augmentingPath_of_search_pathTo_eq_none (hres_len : res.length = cap.length)
    {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w)
    (hnone : (search res s.1).pathTo res.length s.1 t.1 = none) :
    ¬ ∃ p, f.IsAugmentingPath p := by
  have hL := layerInv_search hres_len hres
  unfold Search.pathTo at hnone
  split_ifs at hnone with hreach
  intro hex
  have hrt : f.ResReachable s t := (f.exists_augmentingPath_iff_resReachable).mp hex
  have hdt : f.resDist t < cap.length := by
    have hcard := (f.resDist_lt_card_iff_resReachable t).mpr hrt
    rwa [Fintype.card_fin] at hcard
  have htrue : (search res s.1).reached.getD t.1 false = true :=
    (hL.reached_iff t).mpr ⟨Nat.le_of_lt hdt, hdt⟩
  exact hreach htrue

/-- If `Search.pathTo` after `search res s.1` returns `some path`, then `path` is the `Fin.val`
image of a shortest augmenting path for `f`. -/
theorem exists_isShortestAugmentingPath_of_search_pathTo_eq_some
    (hres_len : res.length = cap.length) {f : (network cap s t).Flow}
    (hres : ∀ u w : Fin cap.length, entry res u.1 w.1 = f.resCap u w) {path : List ℕ}
    (hsome : (search res s.1).pathTo res.length s.1 t.1 = some path) :
    ∃ p : List (Fin cap.length), p.map Fin.val = path ∧ f.IsShortestAugmentingPath p := by
  have hL := layerInv_search hres_len hres
  unfold Search.pathTo at hsome
  split_ifs at hsome with hreach
  have hpath_eq : (pathStep (search res s.1) s.1)^[cap.length] [t.1] = path := by
    have hinj := Option.some.inj hsome
    rw [foldl_const_eq_iterate, List.length_range, hres_len] at hinj
    exact hinj
  have ht_lt : f.resDist t < cap.length := ((hL.reached_iff t).mp hreach).right
  have hex : ∀ m : ℕ, ∃ p : List (Fin cap.length), PathInv f (search res s.1) m p := by
    intro m
    induction m with
    | zero => exact ⟨[t], pathInv_zero f (search res s.1)⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      exact pathInv_succ hL ht_lt hp
  obtain ⟨p, hp⟩ := hex cap.length
  obtain ⟨h, hh_head, hh_dist⟩ := hp.head_exists
  have hhs : h = s := f.eq_source_of_resDist_eq_zero (by omega)
  refine ⟨p, hp.map_eq.trans hpath_eq, ⟨?_, ?_, hp.last_eq, ?_⟩, ?_⟩
  · exact nodup_of_resDist_step (fun e he => (hp.arcs_spec e he).right)
  · rwa [hhs] at hh_head
  · exact fun e he => (hp.arcs_spec e he).left
  · dsimp only [network]
    rw [hp.len_arcs, Nat.min_eq_right (Nat.le_of_lt ht_lt)]
    rfl

end PathReconstruction

end Papers.arxiv_2608_30945.MaxFlow

end
