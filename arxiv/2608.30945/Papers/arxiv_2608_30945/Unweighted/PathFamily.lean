/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Defs
import Mathlib.Data.List.Chain
import Papers.arxiv_2608_30945.Cuts.Basic

/-!
# Disjoint families of terminal paths

Helper lemmas on `IsTerminalPath`, `IsDisjointTerminalPaths`, and `removeVertex` used by the
contraction and Hall-deficiency arguments of Section 4.2 (Lemmas 4.3, 4.4, and 4.7):

* Decomposing a non-trivial terminal path into its prefix `p.dropLast` and final edge `(u, t)`.
* Rerouting the last edge `(u, t)` of a terminal path to another terminal `w ∈ T` with `(u, w) ∈ E`.
* Identifying terminal paths (and families thereof) in `removeVertex G t` with those in `G` whose
  endpoints avoid `t`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- A list whose `getLast?` is `some x` is nonempty. -/
theorem ne_nil_of_getLast?_eq_some {l : List V} {x : V} (h : l.getLast? = some x) : l ≠ [] := by
  intro hnil
  rw [hnil, List.getLast?_nil] at h
  cases h

/-- A list whose `head?` is `some x` is nonempty. -/
theorem ne_nil_of_head?_eq_some {l : List V} {x : V} (h : l.head? = some x) : l ≠ [] := by
  intro hnil
  rw [hnil, List.head?_nil] at h
  cases h

/-- Every vertex of a terminal path `p` to `t` either lies in `p.dropLast` or equals `t`. -/
theorem IsTerminalPath.mem_dropLast_or_eq {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) {x : V} (hx : x ∈ p) :
    x ∈ p.dropLast ∨ x = t := by
  have hlast := hp.getLast?_eq
  have hne : p ≠ [] := ne_nil_of_getLast?_eq_some hlast
  have hsplit : p.dropLast ++ [t] = p := by
    rw [← (List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast]
    exact List.dropLast_append_getLast hne
  rw [← hsplit, List.mem_append, List.mem_singleton] at hx
  exact hx

/-- A terminal path starting at a non-terminal `v ∉ T` has nonempty `dropLast`. -/
theorem IsTerminalPath.dropLast_ne_nil {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) (hv : v ∉ T) :
    p.dropLast ≠ [] := by
  have ht := hp.mem_terminals
  have hhead := hp.head?_eq
  have hlast := hp.getLast?_eq
  intro hdl
  have hne : p ≠ [] := ne_nil_of_head?_eq_some hhead
  have hsplit := List.dropLast_append_getLast hne
  rw [hdl, List.nil_append] at hsplit
  have hvt : v = t := by
    have h1 : ([p.getLast hne]).head? = some v := by rw [hsplit]; exact hhead
    have h2 : p.getLast hne = t := (List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast
    simp only [List.head?_cons, Option.some.injEq] at h1
    exact h1.symm.trans h2
  exact hv (hvt ▸ ht)

/-- The penultimate vertex of a terminal path starting at a non-terminal `v ∉ T` is a
non-terminal. -/
theorem IsTerminalPath.penultimate_not_mem {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) (hv : v ∉ T) :
    p.dropLast.getLast (hp.dropLast_ne_nil hv) ∉ T :=
  hp.not_mem_terminals_dropLast _ (List.getLast_mem (hp.dropLast_ne_nil hv))

/-- The penultimate vertex of a terminal path starting at a non-terminal `v ∉ T` has an outgoing
edge to the terminal endpoint `t`. -/
theorem IsTerminalPath.penultimate_adj {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) (hv : v ∉ T) :
    G.Adj (p.dropLast.getLast (hp.dropLast_ne_nil hv)) t := by
  have hne : p.dropLast ≠ [] := hp.dropLast_ne_nil hv
  have hlast := hp.getLast?_eq
  have hpne : p ≠ [] := ne_nil_of_getLast?_eq_some hlast
  have hadj : G.Adj (p.dropLast.getLast hne) (p.getLast hpne) :=
    hp.isChain.rel_getLast_dropLast hne
  have hlast_eq : p.getLast hpne = t := (List.getLast_eq_iff_getLast?_eq_some hpne).mpr hlast
  exact hlast_eq ▸ hadj

/-- Replacing the last vertex of a terminal path `p` (from a non-terminal `v ∉ T`) by another
terminal `w ∈ T` adjacent from the penultimate vertex yields a terminal path from `v` to `w`. -/
theorem IsTerminalPath.rerouteLast {G : Digraph V} {T : Finset V} {v t w : V} {p : List V}
    (hp : IsTerminalPath G T v t p) (hv : v ∉ T) (hw : w ∈ T)
    (hadj : G.Adj (p.dropLast.getLast (hp.dropLast_ne_nil hv)) w) :
    IsTerminalPath G T v w (p.dropLast ++ [w]) := by
  have hne : p.dropLast ≠ [] := hp.dropLast_ne_nil hv
  obtain ⟨_, ⟨hnodup, hhead, _, hchain⟩, havoid⟩ := hp
  refine ⟨hw, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnodup.sublist (List.dropLast_sublist p), List.nodup_singleton w, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy; subst hxy
    exact havoid x hx hw
  · rw [List.head?_append_of_ne_nil _ hne]
    obtain ⟨l, hl⟩ := List.dropLast_prefix p
    rw [← hl, List.head?_append_of_ne_nil _ hne] at hhead
    exact hhead
  · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w []), List.getLast?_singleton]
  · refine List.IsChain.append hchain.dropLast (List.isChain_singleton w) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hadj
  · rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil w [])]
    simp only [List.dropLast_singleton, List.append_nil]
    exact havoid

/-- A single-edge path `[v, t]` from a non-terminal `v ∉ T` to a terminal `t ∈ T` is a terminal
path. -/
theorem isTerminalPath_pair {G : Digraph V} {T : Finset V} {v t : V}
    (hv : v ∉ T) (ht : t ∈ T) (hadj : G.Adj v t) :
    IsTerminalPath G T v t [v, t] := by
  refine ⟨ht, ⟨?_, rfl, rfl, List.isChain_pair.mpr hadj⟩, ?_⟩
  · rw [List.nodup_cons, List.mem_singleton]
    exact ⟨fun h => hv (h ▸ ht), List.nodup_singleton t⟩
  · intro x hx
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil t []), List.dropLast_singleton,
      List.mem_singleton] at hx
    exact hx ▸ hv

/-- Every vertex in `p.dropLast` of a chain in `removeVertex G t'` is distinct from `t'`. -/
private theorem ne_of_mem_dropLast_removeVertex {G : Digraph V} {t' : V} {p : List V}
    (hchain : p.IsChain (removeVertex G t').Adj) {x : V} (hx : x ∈ p.dropLast) :
    x ≠ t' := by
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hx
  have hne : p ≠ [] := by
    intro hnil
    rw [hnil, List.dropLast_nil] at hx
    exact List.not_mem_nil hx
  have hp : l₁ ++ x :: (l₂ ++ [p.getLast hne]) = p := by
    have h1 := List.dropLast_append_getLast hne
    rw [hsplit, List.append_assoc, List.cons_append] at h1
    exact h1
  rw [← hp] at hchain
  have hsuf : (x :: (l₂ ++ [p.getLast hne])).IsChain (removeVertex G t').Adj :=
    hchain.right_of_append
  cases l₂ with
  | nil =>
    rw [List.nil_append, List.isChain_pair] at hsuf
    obtain ⟨_, hxt, _⟩ := hsuf
    exact hxt
  | cons y ys =>
    rw [List.cons_append, List.isChain_cons_cons] at hsuf
    obtain ⟨⟨_, hxt, _⟩, _⟩ := hsuf
    exact hxt

/-- For a terminal `t' ∈ T`, terminal paths in `removeVertex G t'` to `T.erase t'` are precisely
the terminal paths in `G` to `T` whose endpoint is not `t'`. -/
theorem isTerminalPath_removeVertex_iff [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v t' u : V} {p : List V} (ht' : t' ∈ T) :
    IsTerminalPath (removeVertex G t') (T.erase t') v u p ↔
      IsTerminalPath G T v u p ∧ u ≠ t' := by
  constructor
  · intro ⟨hu_er, ⟨hnodup, hhead, hlast, hchain⟩, havoid⟩
    obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu_er
    refine ⟨⟨hu_mem, ⟨hnodup, hhead, hlast, ?_⟩, ?_⟩, hu_ne⟩
    · exact hchain.imp fun _ _ h => h.left
    · intro x hx hxT
      have hne : x ≠ t' := ne_of_mem_dropLast_removeVertex hchain hx
      exact havoid x hx (Finset.mem_erase.mpr ⟨hne, hxT⟩)
  · intro ⟨hp, hu_ne⟩
    have hmem := fun {x} (hx : x ∈ p) => hp.mem_dropLast_or_eq hx
    obtain ⟨hu_mem, ⟨hnodup, hhead, hlast, hchain⟩, havoid⟩ := hp
    refine ⟨Finset.mem_erase.mpr ⟨hu_ne, hu_mem⟩, ⟨hnodup, hhead, hlast, ?_⟩, ?_⟩
    · refine hchain.imp_of_mem_imp ?_
      intro a b ha hb hadj
      refine ⟨hadj, ?_, ?_⟩
      · rintro rfl
        rcases hmem ha with hdl | rfl
        · exact havoid _ hdl ht'
        · exact hu_ne rfl
      · rintro rfl
        rcases hmem hb with hdl | rfl
        · exact havoid _ hdl ht'
        · exact hu_ne rfl
    · intro x hx hx_er
      exact havoid x hx (Finset.mem_of_mem_erase hx_er)

/-- For `t' ∈ T`, disjoint families of terminal paths in `removeVertex G t'` to `T.erase t'` are
precisely the disjoint families of terminal paths in `G` to `T` avoiding endpoint `t'`. -/
theorem isDisjointTerminalPaths_removeVertex_iff [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v t' : V} {r : ℕ} {P : Fin r → List V} (ht' : t' ∈ T) :
    IsDisjointTerminalPaths (removeVertex G t') (T.erase t') v P ↔
      IsDisjointTerminalPaths G T v P ∧ ∀ i, (P i).getLast? ≠ some t' := by
  constructor
  · intro hP
    refine ⟨⟨?_, hP.ends_ne, hP.eq_of_mem⟩, ?_⟩
    · intro i
      obtain ⟨u, hu⟩ := hP.isTerminalPath i
      exact ⟨u, ((isTerminalPath_removeVertex_iff ht').mp hu).left⟩
    · intro i hlast
      obtain ⟨u, hu⟩ := hP.isTerminalPath i
      obtain ⟨huG, hu_ne⟩ := (isTerminalPath_removeVertex_iff ht').mp hu
      rw [huG.getLast?_eq, Option.some.injEq] at hlast
      exact hu_ne hlast
  · intro ⟨hP, havoid⟩
    refine ⟨?_, hP.ends_ne, hP.eq_of_mem⟩
    intro i
    obtain ⟨u, hu⟩ := hP.isTerminalPath i
    have hu_ne : u ≠ t' := by
      intro heq
      subst heq
      exact havoid i hu.getLast?_eq
    exact ⟨u, (isTerminalPath_removeVertex_iff ht').mpr ⟨hu, hu_ne⟩⟩

end Papers.arxiv_2608_30945

end
