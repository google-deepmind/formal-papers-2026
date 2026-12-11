module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Systems: one path and disjoint cycles

Shared definitions for the formalization of Brukhman's proof of Thomassé's directed path
conjecture (`arXiv:2612.09406v1`, Section 1, "A system consists of one nonempty path ... and
zero or more cycles, all vertex-disjoint").

* `nxt L x`: the successor of `x` on the vertex list `L` (`none` at the end or off `L`).
* `IsArcPerm G τ`: every non-fixed point of the permutation `τ` sends an arc to its image; the
  nontrivial cycles of such a `τ` are vertex-disjoint directed cycles of `G`.
* `LongCycles a τ`: every cycle of `τ` has order greater than `a` ("long cycles"; a system is
  *legal* when its cycle permutation satisfies `LongCycles a`).
* `Sys`: a system, given by its path (a vertex list) and the permutation `cyc` whose nontrivial
  cycles are the spare cycles; `Sys.Valid G s` says these are vertex-disjoint path/cycles of `G`.
* `Sys.supp`, `Sys.asg`: the support of a system and its successor assignment (`none` is the
  paper's blank).
* Moves on systems: `Sys.ofCycle` (open a cycle), `Sys.appendCycle` (open a cycle and append it
  after the path end), `Sys.detach` (cut a suffix off as a cycle), `Sys.extend` (append a fresh
  vertex), and `Sys.closePerm` (close the path into a cycle).

## Source correspondence

Section 1 (definitions of systems, support, order, long cycles, legal systems) and Section 2
(the successor assignment of a configuration).
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [DecidableEq V]

/-! ### Successors on a list -/

/-- The successor of `v` on the list `L`, or `none` if `v` is the last entry or not on `L`. -/
@[expose] def nxt : List V → V → Option V
  | x :: y :: l, v => if v = x then some y else nxt (y :: l) v
  | _, _ => none

theorem nxt_eq_some_iff {L : List V} (hL : L.Nodup) {x y : V} :
    nxt L x = some y ↔ [x, y] <:+: L := by
  induction L with
  | nil => simp [nxt]
  | cons a L ih =>
    cases L with
    | nil => simp [nxt, List.infix_singleton_iff]
    | cons b l =>
      have hL' := hL
      simp only [List.nodup_cons] at hL'
      have htail : (b :: l).Nodup := List.nodup_cons.mpr hL'.2
      have hab : a ≠ b := by
        intro hab
        apply hL'.1
        simp [hab]
      by_cases h : x = a
      · subst x
        have hpair : [a, y] <:+: a :: b :: l ↔ b = y := by
          constructor
          · intro hpair
            rcases List.infix_cons_iff.mp hpair with hpre | hinf
            · rcases hpre with ⟨t, ht⟩
              cases t with
              | nil =>
                  have ht' : y = b ∧ l = [] := by simpa using ht
                  exact ht'.1.symm
              | cons c t =>
                  have ht' : y = b ∧ c :: t = l := by simpa using ht
                  exact ht'.1.symm
            · exact (hL'.1 (hinf.sublist.mem (by simp))).elim
          · intro hby
            subst y
            exact List.infix_cons_iff.mpr
              (Or.inl (List.cons_prefix_cons.mpr (by simp)))
        simpa [nxt] using hpair.symm
      · have hprefix_first {u v : V} {t : List V} :
            [u, v] <+: a :: t → u = a := by
          intro hpre
          rcases hpre with ⟨r, hr⟩
          cases r with
          | nil =>
              have hr' : u = a ∧ [v] = t := by simpa using hr
              exact hr'.1
          | cons c r =>
              have hr' : u = a ∧ v :: c :: r = t := by simpa using hr
              exact hr'.1
        rw [nxt, ite_eq_right h, ih htail]
        constructor
        · intro hxy
          exact List.infix_cons_iff.mpr (Or.inr hxy)
        · intro hxy
          rcases List.infix_cons_iff.mp hxy with hpre | htail'
          · exact (h (hprefix_first hpre)).elim
          · exact htail'

theorem nxt_eq_none_iff {L : List V} (hL : L.Nodup) {x : V} :
    nxt L x = none ↔ (x ∉ L ∨ L.getLast? = some x) := by
  induction L with
  | nil => simp [nxt]
  | cons a L ih =>
    cases L with
    | nil =>
      by_cases h : x = a <;> simp [nxt, h, eq_comm]
    | cons b l =>
      have hL' := hL
      simp only [List.nodup_cons] at hL'
      by_cases h : x = a
      · subst x
        simp only [nxt, ite_true]
        constructor
        · intro hnone
          cases hnone
        · intro hright
          rcases hright with ha | hlast
          · exact (ha (by simp)).elim
          · have ha_mem : a ∈ b :: l := by
              rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hlast
              rw [← Option.some.inj hlast]
              exact List.getLast_mem _
            exact (hL'.1 ha_mem).elim
      · rw [nxt, ite_eq_right h, ih (List.nodup_cons.mpr hL'.2)]
        simp [List.getLast?_cons_cons, h]

/-! ### Paths, arc permutations and long cycles -/

omit [DecidableEq V] in
/-- Concatenation of directed paths. -/
theorem isDirectedPath_append {G : Digraph V} {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) :
    G.IsDirectedPath (P ++ Q) ↔ G.IsDirectedPath P ∧ G.IsDirectedPath Q ∧ P.Disjoint Q ∧
      G.Adj (P.getLast hP) (Q.head hQ) := by
  constructor
  · intro h
    rw [Digraph.isDirectedPath_iff] at h ⊢
    have hnd := List.nodup_append'.mp h.2.1
    have hch := List.isChain_append.mp h.2.2
    have hlast : P.getLast? = some (P.getLast hP) :=
      List.getLast?_eq_getLast_of_ne_nil hP
    have hhead : Q.head? = some (Q.head hQ) := List.head?_eq_some_head hQ
    refine ⟨⟨hP, hnd.1, hch.1⟩, ⟨hQ, hnd.2.1, hch.2.1⟩, hnd.2.2, ?_⟩
    exact hch.2.2 _ (by simp [hlast]) _ (by simp [hhead])
  · rintro ⟨hP', hQ', hd, hadj⟩
    rw [Digraph.isDirectedPath_iff] at hP' hQ' ⊢
    refine ⟨by simp [hP, hQ], List.nodup_append'.mpr ⟨hP'.2.1, hQ'.2.1, hd⟩,
      List.isChain_append.mpr ⟨hP'.2.2, hQ'.2.2, ?_⟩⟩
    intro x hx y hy
    rw [List.getLast?_eq_getLast_of_ne_nil hP] at hx
    rw [List.head?_eq_some_head hQ] at hy
    have hx' : x = P.getLast hP := by simpa using hx.symm
    have hy' : y = Q.head hQ := by simpa using hy.symm
    simpa [hx', hy'] using hadj

/-- Every non-fixed point of `τ` sends an arc of `G` to its image under `τ`. -/
@[expose] def IsArcPerm (G : Digraph V) (τ : Perm V) : Prop :=
  ∀ x, τ x ≠ x → G.Adj x (τ x)

variable [Fintype V]

/-- Every nontrivial cycle of `τ` has order greater than `a`. -/
@[expose] def LongCycles (a : ℕ) (τ : Perm V) : Prop :=
  ∀ x, τ x ≠ x → a < #(τ.cycleOf x).support

omit [DecidableEq V] [Fintype V] in
theorem IsArcPerm.mul {G : Digraph V} {σ τ : Perm V} (hστ : σ.Disjoint τ) (hσ : IsArcPerm G σ)
    (hτ : IsArcPerm G τ) : IsArcPerm G (σ * τ) := by
  intro x hx
  rcases hστ x with hσx | hτx
  · have hτx' : τ x ≠ x := by
      intro htx
      apply hx
      rw [hστ.commute.eq]
      simp [Equiv.Perm.mul_apply, hσx, htx]
    rw [hστ.commute.eq]
    simpa [Equiv.Perm.mul_apply, hσx] using hτ x hτx'
  · have hσx' : σ x ≠ x := by
      intro hsx
      apply hx
      simp [Equiv.Perm.mul_apply, hτx, hsx]
    simpa [Equiv.Perm.mul_apply, hτx] using hσ x hσx'

theorem LongCycles.mul {a : ℕ} {σ τ : Perm V} (hστ : σ.Disjoint τ) (hσ : LongCycles a σ)
    (hτ : LongCycles a τ) : LongCycles a (σ * τ) := by
  classical
  intro x hx
  rcases hστ x with hσx | hτx
  · have hcycle : (σ * τ).cycleOf x = τ.cycleOf x := by
      rw [hστ.commute.eq]
      exact Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hστ.commute.symm x hσx
    rw [hcycle]
    apply hτ x
    intro htx
    apply hx
    rw [hστ.commute.eq]
    simp [Equiv.Perm.mul_apply, hσx, htx]
  · have hcycle : (σ * τ).cycleOf x = σ.cycleOf x :=
      Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hστ.commute x hτx
    rw [hcycle]
    apply hσ x
    simpa [Equiv.Perm.mul_apply, hτx] using hx

/-- An arc permutation of an oriented graph moves no point to a neighbour in two steps:
its nontrivial cycles have at least three vertices. -/
theorem IsArcPerm.three_le {G : Digraph V} (hG : G.IsOriented) {τ : Perm V}
    (hτ : IsArcPerm G τ) {x : V} (hx : τ x ≠ x) : 3 ≤ #(τ.cycleOf x).support := by
  have h2 : 2 ≤ #(τ.cycleOf x).support :=
    (Equiv.Perm.isCycle_cycleOf τ hx).two_le_card_support
  by_contra h3
  have hc : #(τ.cycleOf x).support = 2 := by omega
  obtain ⟨u, v, huv, hswap⟩ := Equiv.Perm.card_support_eq_two.mp hc
  have hsame : τ.SameCycle x (τ x) := ⟨1, rfl⟩
  have hcy : (τ.cycleOf x) (τ x) = τ (τ x) := hsame.cycleOf_apply
  have hrev : τ (τ x) = x := by
    rw [← hcy, ← Equiv.Perm.cycleOf_apply_self τ x, hswap]
    simp
  have htx : τ (τ x) ≠ τ x := by
    rw [hrev]
    exact Ne.symm hx
  exact (hG (hτ x hx)) (by simpa [hrev] using hτ (τ x) htx)

/-! ### Systems -/

variable (V) in
/-- A system: a path (vertex list) together with a permutation whose nontrivial cycles are the
spare cycles. -/
structure Sys where
  /-- The path of the system, listed from its start to its end. -/
  path : List V
  /-- The permutation whose nontrivial cycles are the spare cycles. -/
  cyc : Perm V

/-- A system is valid in `G` if its path is a directed path of `G`, its cycles are directed
cycles of `G`, and the path is disjoint from the cycles. -/
structure Sys.Valid (G : Digraph V) (s : Sys V) : Prop where
  isPath : G.IsDirectedPath s.path
  arc : IsArcPerm G s.cyc
  fix : ∀ x ∈ s.path, s.cyc x = x

/-- The support of a system: the vertices of its path and of its cycles. -/
@[expose] def Sys.supp (s : Sys V) : Finset V := s.path.toFinset ∪ s.cyc.support

/-- The successor assignment of a system: the successor on its cycle or path, with a blank
(`none`) at the path end and off the support. -/
@[expose] def Sys.asg (s : Sys V) (x : V) : Option V :=
  if s.cyc x = x then nxt s.path x else some (s.cyc x)

namespace Sys

variable {G : Digraph V} {s : Sys V}

theorem Valid.card_supp (hs : s.Valid G) : #s.supp = s.path.length + #s.cyc.support := by
  rw [Sys.supp, Finset.card_union_of_disjoint]
  · rw [List.toFinset_card_of_nodup hs.isPath.nodup]
  · rw [Finset.disjoint_left]
    intro x hxpath hxcyc
    exact (Equiv.Perm.mem_support.mp hxcyc) (hs.fix x (by simpa using hxpath))

omit [Fintype V] in
theorem Valid.asg_eq_some_iff (hs : s.Valid G) {x y : V} :
    s.asg x = some y ↔ (s.cyc x ≠ x ∧ s.cyc x = y) ∨ [x, y] <:+: s.path := by
  by_cases hcx : s.cyc x = x
  · simp [Sys.asg, hcx, nxt_eq_some_iff hs.isPath.nodup]
  · rw [Sys.asg, ite_eq_right hcx]
    constructor
    · intro h
      left
      exact ⟨hcx, Option.some.inj h⟩
    · rintro (⟨_, hxy⟩ | hinf)
      · exact hxy ▸ rfl
      · exact (hcx (hs.fix x (hinf.sublist.mem (by simp)))).elim

theorem Valid.asg_eq_none_iff (hs : s.Valid G) {x : V} :
    s.asg x = none ↔ (x ∉ s.supp ∨ s.path.getLast? = some x) := by
  by_cases hcx : s.cyc x = x
  · have hsupp : x ∉ s.supp ↔ x ∉ s.path := by
      simp [Sys.supp, hcx]
    rw [Sys.asg, ite_eq_left hcx, nxt_eq_none_iff hs.isPath.nodup, hsupp]
  · have hxcyc : x ∈ s.cyc.support := Equiv.Perm.mem_support.mpr hcx
    have hlast : s.path.getLast? ≠ some x := by
      intro h
      have hxmem : x ∈ s.path.getLast? := by simp [h]
      obtain ⟨hp, hxlast⟩ := List.mem_getLast?_eq_getLast hxmem
      have hxpath : x ∈ s.path := by
        rw [hxlast]
        exact List.getLast_mem _
      exact hcx (hs.fix x hxpath)
    rw [Sys.asg, ite_eq_right hcx]
    constructor
    · intro h
      cases h
    · rintro (hout | hlast')
      · exact (hout (by simp [Sys.supp, hxcyc])).elim
      · exact (hlast hlast').elim

private theorem pair_infix_left_unique {α : Type*} {L : List α} (hL : L.Nodup)
    {x x' y : α} (hxy : [x, y] <:+: L) (hx'y : [x', y] <:+: L) : x = x' := by
  obtain ⟨i, hi, hi'⟩ := List.infix_iff_getElem?.mp hxy
  obtain ⟨j, hj, hj'⟩ := List.infix_iff_getElem?.mp hx'y
  simp at hi hj
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hj0 : j < L.length := by omega
  have hj1 : j + 1 < L.length := by omega
  have hxi : L[i] = x := by
    have h := hi' 0 (by simp)
    have h' : L[i]? = some x := by simpa using h
    exact Option.some.inj ((List.getElem?_eq_getElem hi0).symm.trans h')
  have hyi : L[i + 1] = y := by
    have h := hi' 1 (by simp)
    have h' : L[i + 1]? = some y := by simpa [Nat.add_comm] using h
    exact Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans h')
  have hxj : L[j] = x' := by
    have h := hj' 0 (by simp)
    have h' : L[j]? = some x' := by simpa using h
    exact Option.some.inj ((List.getElem?_eq_getElem hj0).symm.trans h')
  have hyj : L[j + 1] = y := by
    have h := hj' 1 (by simp)
    have h' : L[j + 1]? = some y := by simpa [Nat.add_comm] using h
    exact Option.some.inj ((List.getElem?_eq_getElem hj1).symm.trans h')
  have hij1 : i + 1 = j + 1 :=
    (hL.getElem_inj_iff).mp (hyi.trans hyj.symm)
  have hij : i = j := by omega
  calc
    x = L[i] := hxi.symm
    _ = L[j] := by cases hij; rfl
    _ = x' := hxj

private theorem pair_infix_head_ne {α : Type*} {L : List α} (hL : L.Nodup)
    {x y : α} (hxy : [x, y] <:+: L) : L.head? ≠ some y := by
  intro hh
  have hne : L ≠ [] := by
    intro hnil
    simp [hnil] at hxy
  have hhead : L.head hne = y := by
    apply Option.some.inj
    rw [← hh, List.head?_eq_some_head]
  have hpre : [x, y] <+: L :=
    hL.prefix_of_head_mem_of_infix (hne := hne) hxy (by simp [hhead])
  obtain ⟨t, ht⟩ := hpre
  have hheadx : L.head? = some x := by
    rw [← ht]
    simp
  have hxy_ne : x ≠ y := by simpa using hxy.nodup hL
  exact hxy_ne (Option.some.inj (hheadx.symm.trans hh))

omit [Fintype V] in
theorem Valid.asg_inj (hs : s.Valid G) {x x' y : V} (hx : s.asg x = some y)
    (hx' : s.asg x' = some y) : x = x' := by
  rcases hs.asg_eq_some_iff.mp hx with hxcyc | hxpath
  · rcases hs.asg_eq_some_iff.mp hx' with hx'cyc | hx'path
    · exact s.cyc.injective (hxcyc.2.trans hx'cyc.2.symm)
    · have hy : y ∈ s.path := hx'path.sublist.mem (by simp)
      have hxy : s.cyc x = s.cyc y := hxcyc.2.trans (hs.fix y hy).symm
      have hxy' : x = y := s.cyc.injective hxy
      exact (hxcyc.1 (hxy' ▸ hs.fix y hy)).elim
  · rcases hs.asg_eq_some_iff.mp hx' with hx'cyc | hx'path
    · have hy : y ∈ s.path := hxpath.sublist.mem (by simp)
      have hxy : s.cyc x' = s.cyc y := hx'cyc.2.trans (hs.fix y hy).symm
      have hxy' : x' = y := s.cyc.injective hxy
      exact (hx'cyc.1 (hxy' ▸ hs.fix y hy)).elim
    · exact pair_infix_left_unique hs.isPath.nodup hxpath hx'path

theorem Valid.exists_asg_eq_some_iff (hs : s.Valid G) {y : V} :
    (∃ x, s.asg x = some y) ↔ (y ∈ s.supp ∧ s.path.head? ≠ some y) := by
  constructor
  · rintro ⟨x, hx⟩
    rcases hs.asg_eq_some_iff.mp hx with ⟨hcx, hxy⟩ | hpath
    · have hyx : s.cyc y ≠ y := by
        intro hcy
        apply hcx
        have hxy' : x = y := s.cyc.injective (hxy.trans hcy.symm)
        calc
          s.cyc x = s.cyc y := hxy.trans hcy.symm
          _ = y := hcy
          _ = x := hxy'.symm
      refine ⟨by simp [Sys.supp, Equiv.Perm.mem_support.mpr hyx], ?_⟩
      intro hhead
      have hy : y ∈ s.path := by
        apply List.mem_of_mem_head?
        simp [hhead]
      have hcy : s.cyc y = y := hs.fix y hy
      have hxy' : x = y := s.cyc.injective (hxy.trans hcy.symm)
      exact hcx (by
        calc
          s.cyc x = s.cyc y := hxy.trans hcy.symm
          _ = y := hcy
          _ = x := hxy'.symm)
    · have hy : y ∈ s.path := hpath.sublist.mem (by simp)
      refine ⟨by simp [Sys.supp, hy], pair_infix_head_ne hs.isPath.nodup hpath⟩
  · rintro ⟨hy, hhead⟩
    rcases Finset.mem_union.mp hy with hypath | hycyc
    · have hne : s.path ≠ [] := hs.isPath.ne_nil
      have hymem : y ∈ s.path := by simpa using hypath
      have hhead' : y ≠ s.path.head (List.ne_nil_of_mem hymem) := by
        intro h
        apply hhead
        rw [List.head?_eq_some_head hne, h.symm]
      let x := s.path.prev y hymem
      have hpair : [x, y] <:+: s.path :=
        List.prev_infix_of_mem_tail hymem hhead'
      exact ⟨x, hs.asg_eq_some_iff.mpr (Or.inr hpair)⟩
    · let x := s.cyc⁻¹ y
      have hxy : s.cyc x = y := by simp [x]
      have hcx : s.cyc x ≠ x := by
        intro hfix
        have hxy' : x = y := hfix.symm.trans hxy
        exact (Equiv.Perm.mem_support.mp hycyc) (by
          rw [← hxy']
          exact hfix)
      exact ⟨x, hs.asg_eq_some_iff.mpr (Or.inl ⟨hcx, hxy⟩)⟩

omit [Fintype V] in
theorem Valid.adj_of_asg (hs : s.Valid G) {x y : V} (h : s.asg x = some y) : G.Adj x y := by
  rcases hs.asg_eq_some_iff.mp h with ⟨hcx, hxy⟩ | hpath
  · simpa [hxy] using hs.arc x hcx
  · obtain ⟨i, hi, hi'⟩ := List.infix_iff_getElem?.mp hpath
    simp at hi
    have hi0 : i < s.path.length := by omega
    have hi1 : i + 1 < s.path.length := by omega
    have hxi : s.path[i] = x := by
      have h := hi' 0 (by simp)
      have h' : s.path[i]? = some x := by simpa using h
      exact Option.some.inj ((List.getElem?_eq_getElem hi0).symm.trans h')
    have hyi : s.path[i + 1] = y := by
      have h := hi' 1 (by simp)
      have h' : s.path[i + 1]? = some y := by simpa [Nat.add_comm] using h
      exact Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans h')
    have hchain := hs.isPath.isChain
    rw [List.isChain_iff_getElem] at hchain
    simpa [hxi, hyi] using hchain i hi1

/-! ### Moves -/

/-- Open the cycle of `τ` through `y` at `y`: the path follows the cycle from `y` to its
predecessor `τ⁻¹ y`, and the other cycles of `τ` are kept. -/
@[expose] def ofCycle (τ : Perm V) (y : V) : Sys V :=
  ⟨τ.toList y, τ * (τ.cycleOf y)⁻¹⟩

/-- Append the cycle through `y`, opened at `y`, after the end of the path. -/
@[expose] def appendCycle (s : Sys V) (y : V) : Sys V :=
  ⟨s.path ++ s.cyc.toList y, s.cyc * (s.cyc.cycleOf y)⁻¹⟩

/-- Detach the suffix of the path starting at (0-indexed) position `j` as a new cycle. -/
@[expose] def detach (s : Sys V) (j : ℕ) : Sys V :=
  ⟨s.path.take j, s.cyc * (s.path.drop j).formPerm⟩

/-- Append a fresh vertex `u` after the end of the path. -/
@[expose] def extend (s : Sys V) (u : V) : Sys V := ⟨s.path ++ [u], s.cyc⟩

/-- Close the path into a cycle; the result is a permutation covering the whole support. -/
@[expose] def closePerm (s : Sys V) : Perm V := s.cyc * s.path.formPerm

private theorem ofCycle_formula (τ : Perm V) (y x : V) :
    (τ * (τ.cycleOf y)⁻¹) x = if τ.SameCycle y x then x else τ x := by
  by_cases h : τ.SameCycle y x
  · have hsc : τ.SameCycle y (τ⁻¹ x) := by
      simpa using
        (Equiv.Perm.sameCycle_symm_apply_right (f := τ) (x := y) (y := x)).2 h
    have hinv : (τ.cycleOf y)⁻¹ x = τ⁻¹ x := by
      apply (τ.cycleOf y).injective
      change (τ.cycleOf y) ((τ.cycleOf y).symm x) =
        (τ.cycleOf y) (τ.symm x)
      rw [Equiv.apply_symm_apply]
      have hc := hsc.cycleOf_apply
      simpa using hc.symm
    simp [h, Equiv.Perm.mul_apply, hinv]
  · have hc : τ.cycleOf y x = x := Equiv.Perm.cycleOf_apply_of_not_sameCycle h
    have hinv : (τ.cycleOf y)⁻¹ x = x := by
      apply (τ.cycleOf y).injective
      simp [hc]
    simp [h, Equiv.Perm.mul_apply, hinv]

private theorem cycle_inv_formula (τ : Perm V) (y x : V) :
    (τ.cycleOf y)⁻¹ x = if τ.SameCycle y x then τ⁻¹ x else x := by
  by_cases h : τ.SameCycle y x
  · have hsc : τ.SameCycle y (τ⁻¹ x) := by
      simpa using
        (Equiv.Perm.sameCycle_symm_apply_right (f := τ) (x := y) (y := x)).2 h
    have hinv : (τ.cycleOf y)⁻¹ x = τ⁻¹ x := by
      apply (τ.cycleOf y).injective
      change (τ.cycleOf y) ((τ.cycleOf y).symm x) =
        (τ.cycleOf y) (τ.symm x)
      rw [Equiv.apply_symm_apply]
      have hc := hsc.cycleOf_apply
      simpa using hc.symm
    simp [h, hinv]
  · have hc : τ.cycleOf y x = x := Equiv.Perm.cycleOf_apply_of_not_sameCycle h
    have hinv : (τ.cycleOf y)⁻¹ x = x := by
      apply (τ.cycleOf y).injective
      simp [hc]
    simp [h, hinv]

private theorem cycle_commute (τ : Perm V) (y : V) :
    Commute τ (τ.cycleOf y)⁻¹ := by
  change τ * (τ.cycleOf y)⁻¹ = (τ.cycleOf y)⁻¹ * τ
  ext x
  by_cases h : τ.SameCycle y x
  · have hτ : τ.SameCycle y (τ x) := (Equiv.Perm.sameCycle_apply_right).2 h
    simp only [Equiv.Perm.mul_apply, cycle_inv_formula, h, hτ]
    simp
  · have hτ : ¬τ.SameCycle y (τ x) := by
      intro h'
      exact h ((Equiv.Perm.sameCycle_apply_right).mp h')
    simp only [Equiv.Perm.mul_apply, cycle_inv_formula, h, hτ]
    simp

section ofCycle

variable {τ : Perm V} {y : V}

private theorem cycle_toList_path {G : Digraph V} (τ : Perm V) (y : V)
    (hτ : IsArcPerm G τ) (hy : τ y ≠ y) : G.IsDirectedPath (τ.toList y) := by
  have hyS : y ∈ τ.support := Equiv.Perm.mem_support.mpr hy
  refine ⟨?_, τ.nodup_toList y, ?_⟩
  · intro hnil
    exact (Equiv.Perm.toList_eq_nil_iff.mp hnil hyS).elim
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi0 : i < (τ.toList y).length := by omega
    have hmem : (τ ^ i) y ∈ τ.toList y := by
      rw [τ.pow_apply_mem_toList_iff_mem_support]
      exact hyS
    have hsc : τ.SameCycle y ((τ ^ i) y) := ⟨i, rfl⟩
    have hne : τ ((τ ^ i) y) ≠ (τ ^ i) y := by
      intro hfix
      exact hy (hsc.apply_eq_self_iff.mpr hfix)
    rw [τ.getElem_toList y i hi0, τ.getElem_toList y (i + 1) (by omega)]
    simpa [pow_succ', Equiv.Perm.mul_apply] using hτ ((τ ^ i) y) hne

theorem ofCycle_valid (hτ : IsArcPerm G τ) (hy : τ y ≠ y) : (ofCycle τ y).Valid G := by
  have hpath : G.IsDirectedPath (τ.toList y) := cycle_toList_path τ y hτ hy
  refine ⟨hpath, ?_, ?_⟩
  · intro x hcx
    change (τ * (τ.cycleOf y)⁻¹) x ≠ x at hcx
    change G.Adj x ((τ * (τ.cycleOf y)⁻¹) x)
    rw [ofCycle_formula]
    split_ifs with h
    · exact (hcx (by simp [ofCycle_formula, h])).elim
    · apply hτ x
      intro hfix
      apply hcx
      rw [ofCycle_formula]
      simp [h, hfix]
  · intro x hx
    change x ∈ τ.toList y at hx
    change (τ * (τ.cycleOf y)⁻¹) x = x
    rw [ofCycle_formula]
    split_ifs with h
    · rfl
    · exact (h (Equiv.Perm.mem_toList_iff.mp hx).1).elim

theorem ofCycle_supp (hy : τ y ≠ y) : (ofCycle τ y).supp = τ.support := by
  ext x
  simp only [Sys.supp, Sys.ofCycle, Finset.mem_union, List.mem_toFinset]
  by_cases h : τ.SameCycle y x
  · have hpath : x ∈ τ.toList y := by
      rw [Equiv.Perm.mem_toList_iff]
      exact ⟨h, Equiv.Perm.mem_support.mpr hy⟩
    have hcyc : (τ * (τ.cycleOf y)⁻¹) x = x := by
      simp [ofCycle_formula, h]
    have hne : τ x ≠ x := by
      intro hx
      exact hy (h.apply_eq_self_iff.mpr hx)
    simp [hpath, hcyc, hne]
  · have hpath : x ∉ τ.toList y := by
      intro hx
      exact h (Equiv.Perm.mem_toList_iff.mp hx).1
    simp [hpath, Equiv.Perm.mem_support, ofCycle_formula, h]

theorem ofCycle_head (hy : τ y ≠ y) : (ofCycle τ y).path.head? = some y := by
  have hmem : y ∈ τ.toList y := by
    rw [Equiv.Perm.mem_toList_iff]
    exact ⟨Equiv.Perm.SameCycle.rfl, Equiv.Perm.mem_support.mpr hy⟩
  have hpos : 0 < (τ.toList y).length :=
    Equiv.Perm.length_toList_pos_of_mem_support _ _ (Equiv.Perm.mem_support.mpr hy)
  have hzero : (τ.toList y)[0]'hpos = y := by
    exact Equiv.Perm.toList_getElem_zero _ _ (Equiv.Perm.mem_support.mpr hy)
  change (τ.toList y).head? = some y
  have hne : τ.toList y ≠ [] := by
    intro hnil
    simp [hnil] at hpos
  rw [List.head?_eq_some_head hne]
  rw [List.head_eq_getElem_zero hne]
  exact congrArg some hzero

theorem ofCycle_getLast (hy : τ y ≠ y) : (ofCycle τ y).path.getLast? = some (τ⁻¹ y) := by
  have hS : y ∈ τ.support := Equiv.Perm.mem_support.mpr hy
  have hne : τ.toList y ≠ [] := by
    intro hnil
    exact (Equiv.Perm.toList_eq_nil_iff.mp hnil hS).elim
  change (τ.toList y).getLast? = some (τ⁻¹ y)
  rw [List.getLast?_eq_getLast_of_ne_nil hne]
  congr 1
  rw [List.getLast_eq_getElem]
  have hlen : 0 < (τ.toList y).length := List.length_pos_iff.mpr hne
  rw [τ.getElem_toList y ((τ.toList y).length - 1) (by omega)]
  let c := τ.cycleOf y
  have hc : c.IsCycle := Equiv.Perm.isCycle_cycleOf τ hy
  have hcard : c.support.card = orderOf c := hc.orderOf.symm
  have hcardpos : 1 ≤ c.support.card := by
    have htwo : 2 ≤ #(τ.cycleOf y).support :=
      Equiv.Perm.two_le_card_support_cycleOf_iff.mpr hy
    simpa [c] using (show 1 ≤ #(τ.cycleOf y).support by omega)
  have hpow : c ^ (c.support.card - 1) * c = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hcardpos, ← hc.orderOf]
    exact pow_orderOf_eq_one c
  have hcinv : c ^ (c.support.card - 1) = c⁻¹ :=
    eq_inv_of_mul_eq_one_left hpow
  have hcycinv : c⁻¹ y = τ⁻¹ y := by
    rw [show c⁻¹ = τ⁻¹.cycleOf y by
      exact Equiv.Perm.cycleOf_inv τ y]
    exact Equiv.Perm.cycleOf_apply_self _ _
  calc
    (τ ^ ((τ.toList y).length - 1)) y =
        (c ^ (c.support.card - 1)) y := by
      rw [Equiv.Perm.length_toList]
      change (τ ^ (#(τ.cycleOf y).support - 1)) y =
        ((τ.cycleOf y) ^ (#(τ.cycleOf y).support - 1)) y
      exact (Equiv.Perm.cycleOf_pow_apply_self τ y _).symm
    _ = c⁻¹ y := by rw [hcinv]
    _ = τ⁻¹ y := hcycinv

theorem ofCycle_length : (ofCycle τ y).path.length = #(τ.cycleOf y).support := by
  change (τ.toList y).length = _
  exact Equiv.Perm.length_toList τ y

theorem ofCycle_path_toFinset : (ofCycle τ y).path.toFinset = (τ.cycleOf y).support := by
  change (τ.toList y).toFinset = _
  ext x
  simp only [List.mem_toFinset]
  by_cases hy : τ y = y
  · have hyS : y ∉ τ.support := Equiv.Perm.notMem_support.mpr hy
    rw [Equiv.Perm.mem_toList_iff, Equiv.Perm.mem_support_cycleOf_iff]
  · have hyS : y ∈ τ.support := Equiv.Perm.mem_support.mpr hy
    rw [Equiv.Perm.mem_toList_iff, Equiv.Perm.mem_support_cycleOf_iff]

theorem ofCycle_cyc_apply (x : V) :
    (ofCycle τ y).cyc x = if τ.SameCycle y x then x else τ x := by
  change (τ * (τ.cycleOf y)⁻¹) x = _
  exact ofCycle_formula τ y x

private theorem ofCycle_cycleOf_aux (τ : Perm V) (y : V) {x : V}
    (hx : (ofCycle τ y).cyc x ≠ x) :
    (ofCycle τ y).cyc.cycleOf x = τ.cycleOf x := by
  classical
  have hnot : ¬τ.SameCycle y x := by
    intro hxy
    apply hx
    change (τ * (τ.cycleOf y)⁻¹) x = x
    rw [ofCycle_formula]
    simp [hxy]
  change (τ * (τ.cycleOf y)⁻¹).cycleOf x = τ.cycleOf x
  apply Equiv.Perm.cycleOf_mul_of_apply_right_eq_self (f := τ)
    (g := (τ.cycleOf y)⁻¹) (cycle_commute τ y) x
  simp [cycle_inv_formula, hnot]

theorem ofCycle_cycleOf {x : V} (hx : (ofCycle τ y).cyc x ≠ x) :
    (ofCycle τ y).cyc.cycleOf x = τ.cycleOf x := by
  exact ofCycle_cycleOf_aux τ y hx

private theorem ofCycle_longCycles_aux (τ : Perm V) (y : V) {a : ℕ}
    (h : LongCycles a τ) :
    LongCycles a (ofCycle τ y).cyc := by
  intro x hx
  have hτx : τ x ≠ x := by
    intro hfix
    apply hx
    change (τ * (τ.cycleOf y)⁻¹) x = x
    rw [ofCycle_formula]
    by_cases hxy : τ.SameCycle y x
    · simp [hxy]
    · simp [hxy, hfix]
  rw [ofCycle_cycleOf_aux τ y hx]
  exact h x hτx

theorem ofCycle_longCycles {a : ℕ} (h : LongCycles a τ) : LongCycles a (ofCycle τ y).cyc := by
  exact ofCycle_longCycles_aux τ y h

end ofCycle

section appendCycle

variable {w y : V}

private theorem cycle_pair {τ : Perm V} {y x : V}
    (hy : τ y ≠ y) (hsc : τ.SameCycle y x) (hxlast : x ≠ τ⁻¹ y) :
    [x, τ x] <:+: τ.toList y := by
  have hyS : y ∈ τ.support := Equiv.Perm.mem_support.mpr hy
  have hQ : τ.toList y ≠ [] := by
    intro hnil
    exact (Equiv.Perm.toList_eq_nil_iff.mp hnil hyS).elim
  have hmem : x ∈ τ.toList y := by
    rw [Equiv.Perm.mem_toList_iff]
    exact ⟨hsc, hyS⟩
  have hlast : (τ.toList y).getLast hQ = τ⁻¹ y := by
    have hlast' := Sys.ofCycle_getLast (τ := τ) (y := y) hy
    change (τ.toList y).getLast? = some (τ⁻¹ y) at hlast'
    rw [List.getLast?_eq_getLast_of_ne_nil hQ] at hlast'
    exact Option.some.inj hlast'
  have hxlast' : x ≠ (τ.toList y).getLast hQ := by
    intro heq
    apply hxlast
    rw [← hlast]
    exact heq
  have hdrop : x ∈ (τ.toList y).dropLast :=
    List.mem_dropLast_of_mem_of_ne_getLast hmem hxlast'
  have hnext : (τ.toList y).next x hmem = τ x := by
    have hform := List.formPerm_apply_mem_eq_next (τ.nodup_toList y) x hmem
    rw [Equiv.Perm.formPerm_toList, hsc.cycleOf_apply] at hform
    exact hform.symm
  rw [← hnext]
  simpa [List.next] using
    (List.nextOr_infix_of_mem_dropLast hdrop
      ((τ.toList y).get ⟨0, List.length_pos_iff.mpr hQ⟩))

private theorem nxt_append_eq {α : Type*} [DecidableEq α] {P Q : List α} {w x : α}
    (hP : P.Nodup) (hQ : Q.Nodup) (hdis : P.Disjoint Q)
    (hw : P.getLast? = some w) (hxw : x ≠ w) (hxQ : x ∉ Q) :
    nxt (P ++ Q) x = nxt P x := by
  have hnd : (P ++ Q).Nodup := List.nodup_append'.mpr ⟨hP, hQ, hdis⟩
  cases hnp : nxt P x with
  | none =>
      have hxP : x ∉ P := by
        intro hxP
        rcases (nxt_eq_none_iff hP).mp hnp with hout | hlast
        · exact hout hxP
        · apply hxw
          exact Option.some.inj (hlast.symm.trans hw)
      apply (nxt_eq_none_iff hnd).2
      left
      intro hx
      rcases List.mem_append.mp hx with hxP' | hxQ'
      · exact hxP hxP'
      · exact hxQ hxQ'
  | some z =>
      apply (nxt_eq_some_iff hnd).2
      exact (nxt_eq_some_iff hP).mp hnp |>.trans (List.prefix_append P Q).isInfix

theorem appendCycle_valid (hs : s.Valid G) (hw : s.path.getLast? = some w) (hy : s.cyc y ≠ y)
    (hwy : G.Adj w y) : (s.appendCycle y).Valid G := by
  have hP : s.path ≠ [] := hs.isPath.1
  have hyS : y ∈ s.cyc.support := Equiv.Perm.mem_support.mpr hy
  have hQ : s.cyc.toList y ≠ [] := by
    intro hnil
    exact (Equiv.Perm.toList_eq_nil_iff.mp hnil hyS).elim
  have hQpath : G.IsDirectedPath (s.cyc.toList y) :=
    cycle_toList_path s.cyc y hs.arc hy
  have hdis : s.path.Disjoint (s.cyc.toList y) := by
    intro x hxpath hxlist
    have hsc : s.cyc.SameCycle y x :=
      (Equiv.Perm.mem_toList_iff.mp hxlist).1
    have hxne : s.cyc x ≠ x := by
      intro hfix
      exact hy (hsc.apply_eq_self_iff.mpr hfix)
    have hxcyc : x ∈ s.cyc.support := Equiv.Perm.mem_support.mpr hxne
    exact (Equiv.Perm.mem_support.mp hxcyc) (hs.fix x hxpath)
  have hhead : (s.cyc.toList y).head hQ = y := by
    have hpos : 0 < (s.cyc.toList y).length := List.length_pos_iff.mpr hQ
    have hzero : (s.cyc.toList y)[0]'hpos =
        y := Equiv.Perm.toList_getElem_zero _ _ hyS
    rw [List.head_eq_getElem_zero hQ]
    exact hzero
  have hw' : s.path.getLast hP = w := by
    apply Option.some.inj
    rw [← hw, List.getLast?_eq_getLast_of_ne_nil hP]
  refine ⟨?_, ?_, ?_⟩
  · apply (isDirectedPath_append hP hQ).2
    refine ⟨hs.isPath, hQpath, hdis, ?_⟩
    simpa [hhead, hw'] using hwy
  · intro x hx
    change (s.cyc * (s.cyc.cycleOf y)⁻¹) x ≠ x at hx
    change G.Adj x ((s.cyc * (s.cyc.cycleOf y)⁻¹) x)
    rw [ofCycle_formula]
    split_ifs with h
    · exact (hx (by rw [ofCycle_formula]; simp [h])).elim
    · apply hs.arc x
      intro hfix
      apply hx
      rw [ofCycle_formula]
      simp [h, hfix]
  · intro x hx
    change x ∈ s.path ++ s.cyc.toList y at hx
    rcases List.mem_append.mp hx with hxpath | hxlist
    · have hnot : ¬s.cyc.SameCycle y x := by
        intro hsc
        apply hy
        exact hsc.apply_eq_self_iff.mpr (hs.fix x hxpath)
      change (s.cyc * (s.cyc.cycleOf y)⁻¹) x = x
      rw [ofCycle_formula]
      simp [hnot, hs.fix x hxpath]
    · change (s.cyc * (s.cyc.cycleOf y)⁻¹) x = x
      rw [ofCycle_formula]
      simp [(Equiv.Perm.mem_toList_iff.mp hxlist).1]

theorem appendCycle_supp (hs : s.Valid G) (hy : s.cyc y ≠ y) :
    (s.appendCycle y).supp = s.supp := by
  have hvalid : s.Valid G := hs
  clear hvalid hs
  ext x
  simp only [Sys.supp, Sys.appendCycle, Finset.mem_union, List.mem_toFinset]
  have hyS : y ∈ s.cyc.support := Equiv.Perm.mem_support.mpr hy
  constructor
  · intro hx
    rcases hx with hxpath | hxcyc
    · rcases List.mem_append.mp hxpath with hxpath | hxlist
      · exact Or.inl hxpath
      · right
        have hsc : s.cyc.SameCycle y x :=
          (Equiv.Perm.mem_toList_iff.mp hxlist).1
        have hxne : s.cyc x ≠ x := by
          intro hfix
          exact hy (hsc.apply_eq_self_iff.mpr hfix)
        exact Equiv.Perm.mem_support.mpr hxne
    · right
      have hxne : (s.cyc * (s.cyc.cycleOf y)⁻¹) x ≠ x :=
        Equiv.Perm.mem_support.mp hxcyc
      by_cases hsc : s.cyc.SameCycle y x
      · exact (hxne (by rw [ofCycle_formula]; simp [hsc])).elim
      · exact Equiv.Perm.mem_support.mpr (by
          intro hfix
          apply hxne
          rw [ofCycle_formula]
          simp [hsc, hfix])
  · intro hx
    rcases hx with hxpath | hxcyc
    · exact Or.inl (List.mem_append_left _ hxpath)
    · by_cases hsc : s.cyc.SameCycle y x
      · left
        apply List.mem_append_right
        rw [Equiv.Perm.mem_toList_iff]
        exact ⟨hsc, hyS⟩
      · right
        apply Equiv.Perm.mem_support.mpr
        intro hfix
        rw [ofCycle_formula] at hfix
        have hfix' : s.cyc x = x := by
          simpa only [hsc, ↓reduceIte] using hfix
        exact (Equiv.Perm.mem_support.mp hxcyc) hfix'

theorem appendCycle_head (hs : s.Valid G) : (s.appendCycle y).path.head? = s.path.head? := by
  change (s.path ++ s.cyc.toList y).head? = s.path.head?
  rw [List.head?_append_of_ne_nil _ hs.isPath.1]

theorem appendCycle_getLast (hy : s.cyc y ≠ y) :
    (s.appendCycle y).path.getLast? = some (s.cyc⁻¹ y) := by
  have hyS : y ∈ s.cyc.support := Equiv.Perm.mem_support.mpr hy
  have hQ : s.cyc.toList y ≠ [] := by
    intro hnil
    exact (Equiv.Perm.toList_eq_nil_iff.mp hnil hyS).elim
  change (s.path ++ s.cyc.toList y).getLast? = some (s.cyc⁻¹ y)
  rw [List.getLast?_append_of_ne_nil s.path hQ]
  simpa [Sys.ofCycle] using (Sys.ofCycle_getLast (τ := s.cyc) (y := y) hy)

theorem appendCycle_length :
    (s.appendCycle y).path.length = s.path.length + #(s.cyc.cycleOf y).support := by
  change (s.path ++ s.cyc.toList y).length = _
  simp [List.length_append, Equiv.Perm.length_toList]

theorem appendCycle_cyc_apply (x : V) :
    (s.appendCycle y).cyc x = if s.cyc.SameCycle y x then x else s.cyc x := by
  change (s.cyc * (s.cyc.cycleOf y)⁻¹) x = _
  exact ofCycle_formula s.cyc y x

theorem appendCycle_cycleOf {x : V} (hx : (s.appendCycle y).cyc x ≠ x) :
    (s.appendCycle y).cyc.cycleOf x = s.cyc.cycleOf x := by
  exact ofCycle_cycleOf_aux s.cyc y hx

theorem appendCycle_longCycles {a : ℕ} (h : LongCycles a s.cyc) :
    LongCycles a (s.appendCycle y).cyc := by
  exact ofCycle_longCycles_aux s.cyc y h

/-- Appending a cycle changes the assignment only at the old end `w` (which now points to `y`)
and at the predecessor `s.cyc⁻¹ y` of `y` (which becomes the new end). -/
theorem appendCycle_asg (hs : s.Valid G) (hw : s.path.getLast? = some w) (hy : s.cyc y ≠ y)
    (x : V) : (s.appendCycle y).asg x =
      if x = w then some y else if x = s.cyc⁻¹ y then none else s.asg x := by
  classical
  let c := s.cyc
  let L := c.toList y
  have hP : s.path ≠ [] := hs.isPath.1
  have hyS : y ∈ c.support := Equiv.Perm.mem_support.mpr hy
  have hQ : L ≠ [] := by
    intro hnil
    exact (Equiv.Perm.toList_eq_nil_iff.mp hnil hyS).elim
  have hdis : s.path.Disjoint L := by
    intro z hz hzl
    have hsc : c.SameCycle y z := (Equiv.Perm.mem_toList_iff.mp hzl).1
    have hzne : c z ≠ z := by
      intro hfix
      exact hy (hsc.apply_eq_self_iff.mpr hfix)
    exact (Equiv.Perm.mem_support.mp (Equiv.Perm.mem_support.mpr hzne))
      (hs.fix z hz)
  have hnd : (s.path ++ L).Nodup :=
    List.nodup_append'.mpr ⟨hs.isPath.nodup, c.nodup_toList y, hdis⟩
  have hwfix : c w = w := hs.fix w (by
    have hw' : s.path.getLast hP = w := by
      apply Option.some.inj
      rw [← hw, List.getLast?_eq_getLast_of_ne_nil hP]
    rw [← hw']
    exact List.getLast_mem _)
  have hscw : ¬c.SameCycle y w := by
    intro hsc
    exact hy (hsc.apply_eq_self_iff.mpr hwfix)
  have hLhead : L.head hQ = y := by
    have hpos : 0 < L.length := List.length_pos_iff.mpr hQ
    have hzero : L[0]'hpos = y := Equiv.Perm.toList_getElem_zero _ _ hyS
    rw [List.head_eq_getElem_zero hQ]
    exact hzero
  have hwlast : s.path.getLast hP = w := by
    apply Option.some.inj
    rw [← hw, List.getLast?_eq_getLast_of_ne_nil hP]
  have hp_eq : s.path.dropLast ++ [w] = s.path := by
    simpa [hwlast] using (List.dropLast_append_getLast hP)
  have hLcons : L = y :: L.tail := by
    cases hL : L with
    | nil => exact (hQ hL).elim
    | cons z l =>
        have hz : z = y := by simpa [hL] using hLhead
        simp [hz]
  have hpairw : [w, y] <:+: s.path ++ L := by
    rw [← hp_eq, hLcons]
    exact ⟨s.path.dropLast, L.tail, by simp⟩
  have hdw : (c * (c.cycleOf y)⁻¹) w = w := by
    rw [ofCycle_formula]
    simp [hscw, hwfix]
  have hlastL : L.getLast? = some (c⁻¹ y) := by
    have hlast := Sys.ofCycle_getLast (τ := c) (y := y) hy
    change L.getLast? = some (c⁻¹ y) at hlast
    exact hlast
  have hscz : c.SameCycle y (c⁻¹ y) := by
    have hyy : c.SameCycle y y := Equiv.Perm.SameCycle.rfl
    simpa using
      (Equiv.Perm.sameCycle_symm_apply_right (f := c) (x := y) (y := y)).2
        hyy
  have hdz : (c * (c.cycleOf y)⁻¹) (c⁻¹ y) = c⁻¹ y := by
    rw [ofCycle_formula]
    rw [ite_eq_left hscz]
  have hnxtz : nxt (s.path ++ L) (c⁻¹ y) = none :=
    (nxt_eq_none_iff hnd).2 (Or.inr (by
      rw [List.getLast?_append_of_ne_nil s.path hQ]
      exact hlastL))
  have h_nxt {z : V} (hzw : z ≠ w) (hzL : z ∉ L) :
      nxt (s.path ++ L) z = nxt s.path z :=
    nxt_append_eq hs.isPath.nodup (c.nodup_toList y) hdis hw hzw hzL
  change (if (c * (c.cycleOf y)⁻¹) x = x then nxt (s.path ++ L) x
      else some ((c * (c.cycleOf y)⁻¹) x)) =
    if x = w then some y else if x = c⁻¹ y then none else
      if c x = x then nxt s.path x else some (c x)
  by_cases hxw : x = w
  · subst x
    rw [ite_eq_left rfl, ite_eq_left hdw, (nxt_eq_some_iff hnd).2 hpairw]
  · by_cases hxz : x = c⁻¹ y
    · subst x
      rw [ite_eq_right hxw, ite_eq_left hdz, hnxtz]
      simp
    · by_cases hsc : c.SameCycle y x
      · have hxne : c x ≠ x := by
          intro hfix
          exact hy (hsc.apply_eq_self_iff.mpr hfix)
        have hdx : (c * (c.cycleOf y)⁻¹) x = x := by
          rw [ofCycle_formula]
          simp [hsc]
        have hpair : [x, c x] <:+: L :=
          cycle_pair hy hsc hxz
        have hLinf : L <:+: s.path ++ L :=
          ⟨s.path, [], by simp⟩
        rw [ite_eq_right hxw, ite_eq_left hdx, (nxt_eq_some_iff hnd).2
          (hpair.trans hLinf), ite_eq_right hxz, ite_eq_right hxne]
      · by_cases hfix : c x = x
        · have hzL : x ∉ L := by
            intro hxm
            exact hsc (Equiv.Perm.mem_toList_iff.mp hxm).1
          have hdx : (c * (c.cycleOf y)⁻¹) x = x := by
            rw [ofCycle_formula]
            simp [hsc, hfix]
          have hnxt := h_nxt hxw hzL
          rw [ite_eq_right hxw, ite_eq_left hdx, ite_eq_right hxz, ite_eq_left hfix, hnxt]
        · have hdx : (c * (c.cycleOf y)⁻¹) x = c x := by
            simp only [ofCycle_formula, hsc, ↓reduceIte]
          have hdneq : (c * (c.cycleOf y)⁻¹) x ≠ x :=
            fun h => hfix (hdx ▸ h)
          rw [ite_eq_right hdneq, ite_eq_right hxw, ite_eq_right hxz, ite_eq_right hfix, hdx]

end appendCycle

end Sys

end Papers.arxiv_2612_09406
