/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain

/-!
# Directed path and connectivity helpers for Appendix B

Elementary lemmas about simple directed paths (`Digraph.IsDipath`) and induced connectivity
(`IsConnectedTo`) used throughout the configuration and cascade proof of Theorems 7 and 8
(Appendix B): singleton and two-vertex paths, splitting a path at an internal vertex into prefix
and suffix dipaths, shortcutting paths, extracting a crossing edge into a target set, and deleting
a leaf from a finite subgraph connected to a root.
-/

public section

namespace Papers.arxiv_2608_30945.LocalConnectivity

open Finset

variable {V : Type*}

/-- A single vertex forms a trivial simple directed path from itself to itself. -/
theorem isDipath_singleton (G : Digraph V) (v : V) : G.IsDipath v v [v] :=
  ⟨List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩

/-- A directed edge between distinct vertices forms a two-vertex simple directed path. -/
theorem isDipath_pair (G : Digraph V) {u v : V} (h : G.Adj u v) (hne : u ≠ v) :
    G.IsDipath u v [u, v] := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, and_true]
    exact hne
  · exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton v⟩

/-- The starting vertex of a dipath belongs to the path. -/
theorem isDipath_head_mem {G : Digraph V} {s t : V} {p : List V} (hp : G.IsDipath s t p) :
    s ∈ p := by
  obtain ⟨_, hhead, _, _⟩ := hp
  exact List.mem_of_head? hhead

/-- The ending vertex of a dipath belongs to the path. -/
theorem isDipath_last_mem {G : Digraph V} {s t : V} {p : List V} (hp : G.IsDipath s t p) :
    t ∈ p := by
  obtain ⟨_, _, hlast, _⟩ := hp
  exact List.mem_of_getLast? hlast

/-- Prepending a fresh vertex with an edge to the start of a dipath yields a dipath. -/
theorem isDipath_cons {G : Digraph V} {u v t : V} {p : List V}
    (huv : G.Adj u v) (hp : G.IsDipath v t p) (hu : u ∉ p) :
    G.IsDipath u t (u :: p) := by
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hp
  cases p with
  | nil => cases hhead
  | cons a rest =>
    have ha : a = v := Option.some.inj hhead
    subst ha
    refine ⟨List.nodup_cons.mpr ⟨hu, hnodup⟩, rfl, ?_, List.isChain_cons_cons.mpr ⟨huv, hchain⟩⟩
    rw [List.getLast?_cons_cons]
    exact hlast

/-- The tail of a dipath of length at least two is a dipath starting at its second vertex. -/
theorem isDipath_tail {G : Digraph V} {s u t : V} {p : List V}
    (hp : G.IsDipath s t (s :: u :: p)) :
    G.Adj s u ∧ G.IsDipath u t (u :: p) ∧ s ∉ u :: p := by
  obtain ⟨hnodup, _, hlast, hchain⟩ := hp
  rw [List.nodup_cons] at hnodup
  rw [List.isChain_cons_cons] at hchain
  rw [List.getLast?_cons_cons] at hlast
  exact ⟨hchain.left, ⟨hnodup.right, rfl, hlast, hchain.right⟩, hnodup.left⟩

/-- A `List.IsChain` splits across list concatenation. -/
private theorem isChain_split {r : V → V → Prop} {l₁ l₂ : List V} {x : V}
    (h : (l₁ ++ x :: l₂).IsChain r) :
    (l₁ ++ [x]).IsChain r ∧ (x :: l₂).IsChain r := by
  induction l₁ with
  | nil => exact ⟨List.isChain_singleton x, h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [List.singleton_append, List.isChain_cons_cons] at h
      exact ⟨List.isChain_cons_cons.mpr ⟨h.left, List.isChain_singleton x⟩, h.right⟩
    | cons b rest' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      have hsub := ih h.right
      exact ⟨List.isChain_cons_cons.mpr ⟨h.left, hsub.left⟩, hsub.right⟩

/-- Splitting a dipath `p` at a vertex `x ∈ p` decomposes it into a prefix dipath from `s` to `x`
and a suffix dipath from `x` to `t` that intersect only at `x`. -/
theorem isDipath_split {G : Digraph V} {s t x : V} {p : List V}
    (hp : G.IsDipath s t p) (hx : x ∈ p) :
    ∃ p₁ p₂, p = p₁ ++ x :: p₂ ∧
      G.IsDipath s x (p₁ ++ [x]) ∧ G.IsDipath x t (x :: p₂) ∧
      (∀ y ∈ p₁, y ∉ x :: p₂) := by
  obtain ⟨p₁, p₂, hpeq⟩ := List.append_of_mem hx
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hp
  subst hpeq
  have hchains := isChain_split hchain
  obtain ⟨hnodup₁, hnodup₂, hdisj⟩ := List.nodup_append.mp hnodup
  have hpref_nodup : (p₁ ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup₁, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact hdisj a ha x List.mem_cons_self
  have hpref_head : (p₁ ++ [x]).head? = some s := by
    cases p₁ with
    | nil => exact hhead
    | cons a rest => exact hhead
  have hpref_last : (p₁ ++ [x]).getLast? = some x := by
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  have hsuff_last : (x :: p₂).getLast? = some t := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    exact hlast
  refine ⟨p₁, p₂, rfl, ⟨hpref_nodup, hpref_head, hpref_last, hchains.left⟩,
    ⟨hnodup₂, rfl, hsuff_last, hchains.right⟩, ?_⟩
  intro y hy hy'
  exact hdisj y hy y hy' rfl

/-- Taking the suffix of a dipath from a vertex `x ∈ p` yields a dipath from `x` to `t` whose
vertices lie in `p`; if `x ≠ s`, it avoids `s` and is strictly shorter than `p`. -/
theorem isDipath_suffix {G : Digraph V} {s t x : V} {p : List V}
    (hp : G.IsDipath s t p) (hx : x ∈ p) :
    ∃ q, G.IsDipath x t q ∧ (∀ y ∈ q, y ∈ p) ∧
      (x ≠ s → s ∉ q) ∧ q.length ≤ p.length ∧ (x ≠ s → q.length < p.length) := by
  obtain ⟨p₁, p₂, rfl, _, hq, hdisj⟩ := isDipath_split hp hx
  obtain ⟨_, hhead, _, _⟩ := hp
  refine ⟨x :: p₂, hq, fun y hy => List.mem_append_right p₁ hy, ?_, ?_, ?_⟩
  · intro hne hs
    cases p₁ with
    | nil =>
      rw [List.nil_append] at hhead
      exact hne (Option.some.inj hhead)
    | cons a rest =>
      have ha : a = s := Option.some.inj hhead
      subst ha
      exact hdisj a List.mem_cons_self hs
  · simp only [List.length_append]
    exact Nat.le_add_left _ _
  · intro hne
    cases p₁ with
    | nil =>
      rw [List.nil_append] at hhead
      exact absurd (Option.some.inj hhead) hne
    | cons a rest =>
      simp only [List.length_append, List.length_cons]
      omega

/-- Taking the prefix of a dipath up to a vertex `x ∈ p` yields a dipath from `s` to `x` whose
vertices lie in `p`. -/
theorem isDipath_prefix {G : Digraph V} {s t x : V} {p : List V}
    (hp : G.IsDipath s t p) (hx : x ∈ p) :
    ∃ q, G.IsDipath s x q ∧ ∀ y ∈ q, y ∈ p := by
  obtain ⟨p₁, p₂, rfl, hq, _, _⟩ := isDipath_split hp hx
  refine ⟨p₁ ++ [x], hq, fun y hy => ?_⟩
  rcases List.mem_append.mp hy with h1 | h2
  · exact List.mem_append_left _ h1
  · rw [List.mem_singleton.mp h2]
    exact List.mem_append_right _ List.mem_cons_self

/-- If `x ∈ p` is not the last vertex `t` of a dipath `p`, then `p` contains an edge `(x, y)`
followed by a dipath from `y` to `t` that avoids `x` and lies inside `p`. -/
theorem isDipath_step_after {G : Digraph V} {s t x : V} {p : List V}
    (hp : G.IsDipath s t p) (hx : x ∈ p) (hne : x ≠ t) :
    ∃ y q, G.Adj x y ∧ G.IsDipath y t q ∧ x ∉ q ∧ ∀ z ∈ q, z ∈ p := by
  obtain ⟨p₁, p₂, rfl, _, hsuff, _⟩ := isDipath_split hp hx
  cases p₂ with
  | nil =>
    obtain ⟨_, _, hlast, _⟩ := hsuff
    exact absurd (Option.some.inj hlast) hne
  | cons y rest =>
    obtain ⟨hxy, hq, hxnot⟩ := isDipath_tail hsuff
    refine ⟨y, y :: rest, hxy, hq, hxnot, fun z hz => ?_⟩
    exact List.mem_append_right p₁ (List.mem_cons_of_mem x hz)

/-- Prepending an edge `(u, v)` to a dipath from `v` to `t` inside `S` yields a dipath from `u` to
`t` inside `S` (shortcutting if `u` already lies on the path). -/
theorem exists_dipath_cons {G : Digraph V} {S : Set V} {u v t : V} {p : List V}
    (hu : u ∈ S) (huv : G.Adj u v) (hp : G.IsDipath v t p) (hpS : ∀ x ∈ p, x ∈ S) :
    ∃ q, G.IsDipath u t q ∧ ∀ x ∈ q, x ∈ S := by
  by_cases hmem : u ∈ p
  · obtain ⟨q, hq, hqsub, _, _, _⟩ := isDipath_suffix hp hmem
    exact ⟨q, hq, fun x hx => hpS x (hqsub x hx)⟩
  · refine ⟨u :: p, isDipath_cons huv hp hmem, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · exact hpS x hx'

/-- Concatenating two dipaths inside `S` (and shortcutting repeated vertices) yields a dipath
inside `S`. -/
theorem exists_dipath_trans {G : Digraph V} {S : Set V} {a b c : V} {p q : List V}
    (hp : G.IsDipath a b p) (hpS : ∀ x ∈ p, x ∈ S)
    (hq : G.IsDipath b c q) (hqS : ∀ x ∈ q, x ∈ S) :
    ∃ r, G.IsDipath a c r ∧ ∀ x ∈ r, x ∈ S := by
  induction p generalizing a with
  | nil =>
    obtain ⟨_, hhead, _, _⟩ := hp
    cases hhead
  | cons u rest ih =>
    have ⟨_, hhead, hlast, _⟩ := hp
    have hu : u = a := Option.some.inj hhead
    subst hu
    cases rest with
    | nil =>
      have hab : u = b := Option.some.inj hlast
      subst hab
      exact ⟨q, hq, hqS⟩
    | cons v rest' =>
      obtain ⟨huv, htail, _⟩ := isDipath_tail hp
      have htailS : ∀ x ∈ v :: rest', x ∈ S := fun x hx => hpS x (List.mem_cons_of_mem u hx)
      obtain ⟨r', hr', hr'S⟩ := ih htail htailS
      exact exists_dipath_cons (hpS u List.mem_cons_self) huv hr' hr'S

/-- A dipath starting outside `Y` and ending inside `Y` contains an edge `(a, b)` with `a ∉ Y`,
`b ∈ Y`, `a ∈ p.dropLast`, and `b ∈ p`. -/
theorem isDipath_exists_crossing_edge {G : Digraph V} {s t : V} {p : List V} {Y : Set V}
    (hp : G.IsDipath s t p) (hs : s ∉ Y) (ht : t ∈ Y) :
    ∃ a b, a ∈ p.dropLast ∧ b ∈ p ∧ a ∉ Y ∧ b ∈ Y ∧ G.Adj a b := by
  induction p generalizing s with
  | nil =>
    obtain ⟨_, hhead, _, _⟩ := hp
    cases hhead
  | cons u rest ih =>
    have ⟨_, hhead, hlast, _⟩ := hp
    have hu : u = s := Option.some.inj hhead
    subst hu
    cases rest with
    | nil =>
      have hut : u = t := Option.some.inj hlast
      subst hut
      exact absurd ht hs
    | cons v rest' =>
      obtain ⟨huv, htail, _⟩ := isDipath_tail hp
      by_cases hv : v ∈ Y
      · refine ⟨u, v, ?_, List.mem_cons_of_mem u List.mem_cons_self, hs, hv, huv⟩
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest'), List.mem_cons,
          true_or]
      · obtain ⟨a, b, ha, hb, haY, hbY, hab⟩ := ih htail hv
        refine ⟨a, b, ?_, List.mem_cons_of_mem u hb, haY, hbY, hab⟩
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest')]
        exact List.mem_cons_of_mem u ha

/-- A singleton set `{t}` is connected to `t`. -/
theorem isConnectedTo_singleton (G : Digraph V) (t : V) :
    IsConnectedTo G ({t} : Set V) t := by
  intro u hu
  rw [Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨[u], isDipath_singleton G u, fun x hx => List.mem_singleton.mp hx⟩

/-- Adding a vertex `v` with an edge into a set `A` connected to `r` keeps the set connected to
`r`. -/
theorem isConnectedTo_insert [DecidableEq V] {G : Digraph V} {A : Finset V} {r v u : V}
    (hconn : IsConnectedTo G (A : Set V) r) (hu : u ∈ A) (hvu : G.Adj v u) :
    IsConnectedTo G ((insert v A : Finset V) : Set V) r := by
  intro x hx
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx
  rcases hx with hxv | hxA
  · subst hxv
    obtain ⟨p, hp, hpA⟩ := hconn u hu
    have hpS : ∀ y ∈ p, y ∈ ((insert x A : Finset V) : Set V) :=
      fun y hy => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hpA y hy))
    exact exists_dipath_cons (Finset.mem_coe.mpr (Finset.mem_insert_self x A)) hvu hp hpS
  · obtain ⟨p, hp, hpA⟩ := hconn x hxA
    exact ⟨p, hp, fun y hy => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hpA y hy))⟩

/-- A dipath between two distinct vertices has length at least `2`. -/
private theorem two_le_length_of_isDipath_ne {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) (hne : u ≠ v) : 2 ≤ p.length := by
  cases p with
  | nil =>
    obtain ⟨_, hhead, _, _⟩ := hp
    cases hhead
  | cons a rest =>
    cases rest with
    | nil =>
      obtain ⟨_, hhead, hlast, _⟩ := hp
      have ha : a = u := Option.some.inj hhead
      have hb : a = v := Option.some.inj hlast
      exact absurd (ha.symm.trans hb) hne
    | cons b rest' =>
      simp only [List.length_cons]
      omega

/-- In a finite subgraph `G[A]` connected to `r ∈ A`, if `A \ {r}` is nonempty then some vertex
`x ∈ A \ {r}` can be removed while keeping `G[A \ {x}]` connected to `r` (a leaf of a shortest-path
in-arborescence rooted at `r`). -/
theorem exists_leaf_connectedTo [DecidableEq V] {G : Digraph V} {A : Finset V} {r : V}
    (hr : r ∈ A) (hconn : IsConnectedTo G (A : Set V) r) (hne : (A.erase r).Nonempty) :
    ∃ x ∈ A.erase r, IsConnectedTo G ((A.erase x : Finset V) : Set V) r := by
  classical
  let hasLen (u : V) (l : ℕ) : Prop :=
    ∃ p, G.IsDipath u r p ∧ (∀ y ∈ p, y ∈ A) ∧ p.length = l
  let dist (u : V) : ℕ :=
    if h : ∃ l, hasLen u l then Nat.find h else 0
  have hdist_ex : ∀ u ∈ A, ∃ l, hasLen u l := by
    intro u hu
    obtain ⟨p, hp, hpA⟩ := hconn u hu
    exact ⟨p.length, p, hp, hpA, rfl⟩
  have hdist_spec : ∀ u ∈ A, hasLen u (dist u) := by
    intro u hu
    simp only [dist, dite_eq_left (hdist_ex u hu)]
    exact Nat.find_spec (hdist_ex u hu)
  have hdist_le : ∀ {u l}, u ∈ A → hasLen u l → dist u ≤ l := by
    intro u l hu hl
    simp only [dist, dite_eq_left (hdist_ex u hu)]
    exact Nat.find_min' (hdist_ex u hu) hl
  obtain ⟨x, hxA, hxmax⟩ := Finset.exists_max_image A dist ⟨r, hr⟩
  have hxne : x ≠ r := by
    obtain ⟨y, hy⟩ := hne
    have hyA : y ∈ A := Finset.mem_of_mem_erase hy
    have hyne : y ≠ r := Finset.ne_of_mem_erase hy
    obtain ⟨py, hpy, _, hpylen⟩ := hdist_spec y hyA
    have h2 : 2 ≤ dist y := hpylen ▸ two_le_length_of_isDipath_ne hpy hyne
    have hr1 : dist r ≤ 1 := hdist_le hr ⟨[r], isDipath_singleton G r,
      fun z hz => (List.mem_singleton.mp hz) ▸ hr, rfl⟩
    intro heq
    subst heq
    have := hxmax y hyA
    omega
  refine ⟨x, Finset.mem_erase.mpr ⟨hxne, hxA⟩, ?_⟩
  intro z hz
  have hzA : z ∈ A := Finset.mem_of_mem_erase hz
  have hzne : z ≠ x := Finset.ne_of_mem_erase hz
  obtain ⟨p, hp, hpA, hplen⟩ := hdist_spec z hzA
  refine ⟨p, hp, fun y hy => Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, hpA y hy⟩)⟩
  intro hyx
  obtain ⟨q, hq, hqsub, _, _, hqlt⟩ := isDipath_suffix hp (hyx ▸ hy)
  have hqx : dist x ≤ q.length :=
    hdist_le hxA ⟨q, hq, fun w hw => hpA w (hqsub w hw), rfl⟩
  have hlt : q.length < dist z := hplen ▸ hqlt hzne.symm
  have hle : dist z ≤ dist x := hxmax z hzA
  omega

end Papers.arxiv_2608_30945.LocalConnectivity

end
