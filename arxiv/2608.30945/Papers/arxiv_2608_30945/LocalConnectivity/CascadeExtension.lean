/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.LocalConnectivity.Configuration

/-!
# Cascade extension (Algorithm 8 and Lemma B.4)

Formalizes the cascade extension procedure (`cascadeExtension`, Algorithm 8) and Lemma B.4 of
Appendix B: given a valid configuration `C` and an edge `(v, u)` from a vertex `v ∈ V_i \ {t_i}`
that is neither a cascade vertex nor in any reservoir to a vertex `u` in `V_1` or in some
reservoir `R(w)`, truncating cascades appropriately and appending `v` to the cascade of `V_i`
produces a valid configuration `C'` with lexicographically larger rank vector `ρ`.

Note on faithfulness to the paper: Lemma B.4 defines `r ≥ 0` as the minimum over all outgoing
edges of `v` into `V_1` or into a reservoir `R(w)` of rank `r` (whereas Algorithm 8 line 10 states
the minimum for the fixed target `u`, which would fail to give `v` rank `r + 1` if `v` also had an
edge to a lower-rank reservoir or `V_1`). Here we follow Lemma B.4's definition of `r`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Prefix-filtering helper for cascades -/

/-- If `p` is downward-closed along `b :: rest` and `p b = false`, then `p` is `false` on every
element of `b :: rest`. -/
private theorem forall_false_of_isChain {α : Type*} {p : α → Bool} {b : α} {rest : List α}
    (hfb : p b = false) (hchain : (b :: rest).IsChain fun a b => p b = true → p a = true) :
    ∀ x ∈ b :: rest, p x = false := by
  induction rest generalizing b with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hfb
  | cons c rest' ih =>
    rw [List.isChain_cons_cons] at hchain
    have hfc : p c = false := by
      cases hpc : p c with
      | false => rfl
      | true =>
        have := hchain.left hpc
        rw [hfb] at this
        exact absurd this Bool.false_ne_true
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hfb
    · exact ih hfc hchain.right x hx'

/-- Filtering a list by a predicate that is downward-closed along the list produces a prefix. -/
theorem filter_isPrefix_of_isChain {α : Type*} {L : List α} {p : α → Bool}
    (h : L.IsChain fun a b => p b = true → p a = true) :
    L.filter p <+: L := by
  induction L with
  | nil => exact List.prefix_refl []
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases ha : p a = true
      · simp only [List.filter_cons, ha, List.filter_nil]
        exact List.prefix_refl [a]
      · have hfa : p a = false := Bool.eq_false_iff.mpr ha
        simp only [List.filter_cons, hfa, List.filter_nil]
        exact List.nil_prefix
    | cons b rest' =>
      rw [List.isChain_cons_cons] at h
      by_cases ha : p a = true
      · rw [List.filter_cons, ha]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih h.right⟩
      · have hfa : p a = false := Bool.eq_false_iff.mpr ha
        have hfb : p b = false := by
          cases hpb : p b with
          | false => rfl
          | true => exact absurd (h.left hpb) ha
        have hall := forall_false_of_isChain hfb h.right
        have hnil : (b :: rest').filter p = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by
            rw [hall x hx]
            exact Bool.false_ne_true
        rw [List.filter_cons, hfa, hnil]
        exact List.nil_prefix

/-- Any prefix of a chain is a chain. -/
theorem isChain_of_prefix {α : Type*} {r : α → α → Prop} {p L : List α}
    (hpref : p <+: L) (hL : L.IsChain r) : p.IsChain r := by
  obtain ⟨q, rfl⟩ := hpref
  induction p with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b rest' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hL
      exact List.isChain_cons_cons.mpr ⟨hL.left, ih hL.right⟩

/-- Truncating a valid cascade to vertices of rank at most `k` yields a prefix of the cascade. -/
theorem IsValidConfig.filter_rank_prefix [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) {t : V} (ht : t ∈ T.erase t₁)
    (k : ℕ) :
    (open Classical in
      (C.cascade t).filter fun x => decide (HasRankAtMost G T t₁ C k x)) <+: C.cascade t := by
  classical
  refine filter_isPrefix_of_isChain ?_
  have hstrict := hval.ranks_strict t ht
  have hmem := hval.ranks_defined t ht
  revert hstrict hmem
  generalize C.cascade t = L
  intro hstrict hmem
  induction L with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b rest' =>
      rw [List.isChain_cons_cons] at hstrict ⊢
      refine ⟨?_, ih hstrict.right (fun w hw => hmem w (List.mem_cons_of_mem a hw))⟩
      intro hpb
      rw [decide_eq_true_iff] at hpb ⊢
      obtain ⟨ra, hra⟩ := hmem a List.mem_cons_self
      obtain ⟨rb, hrb⟩ := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
      have hlt : ra < rb := hstrict.left ra rb hra hrb
      have hrble : rb ≤ k := by
        by_contra hgt
        exact hrb.not_lt (hasRankAtMost_mono (by omega) hpb)
      exact hasRankAtMost_mono (by omega) hra.le

/-! ### Premise of Lemma B.4 and Algorithm 8 (`CascadeExtension`) -/

/-- The hypothesis of Lemma B.4: `v ∈ V_i \ {t_i}` is neither a cascade vertex nor in any reservoir,
and has a directed edge `(v, u)` to `V_1` or to some reservoir `R(w)`. -/
structure IsCascadeExtensible [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (ti v u : V) : Prop where
  /-- `ti` is a non-distinguished terminal. -/
  ti_mem : ti ∈ T.erase t₁
  /-- `v` is a non-terminal in `V_{ti}`. -/
  v_mem : v ∈ (C.parts ti).erase ti
  /-- `v` is not a cascade vertex. -/
  not_cascade : ¬ IsCascadeVertex T t₁ C v
  /-- `v` does not belong to any reservoir. -/
  not_reservoir : ¬ InSomeReservoir G T t₁ C v
  /-- `(v, u)` is a directed edge of `G`. -/
  adj : G.Adj v u
  /-- `u` lies in `V_1` or in the reservoir of some cascade vertex. -/
  target : u ∈ C.parts t₁ ∨ InSomeReservoir G T t₁ C u

/-- `v` has an outgoing edge to `V_1` (when `r = 0`) or to `R(w)` for some cascade vertex `w` of
rank `r` (when `r ≥ 1`), as in Lemma B.4. -/
@[expose] def HasExtTargetOfRank [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (v : V) (r : ℕ) : Prop :=
  (r = 0 ∧ ∃ u ∈ C.parts t₁, G.Adj v u) ∨
    (1 ≤ r ∧ ∃ tj ∈ T.erase t₁, ∃ w ∈ C.cascade tj, HasRank G T t₁ C w r ∧
      ∃ u ∈ reservoir G (C.parts tj) tj w, G.Adj v u)

open Classical in
/-- **Algorithm 8 (`CascadeExtension`)**: keep the vertices of rank at most `r` in the cascade of
`V_{ti}`, append `v`, and delete every cascade vertex of rank larger than `r + 1` from every
cascade. -/
noncomputable def cascadeExtension [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (ti v : V) (r : ℕ) : Config V where
  parts := C.parts
  cascade t :=
    if t = ti then
      (C.cascade ti).filter (fun x => decide (HasRankAtMost G T t₁ C r x)) ++ [v]
    else
      (C.cascade t).filter (fun x => decide (HasRankAtMost G T t₁ C (r + 1) x))

/-- Under `IsCascadeExtensible`, any cascade vertex `w` whose reservoir receives an edge from `v`
must lie in a different part `t_j ≠ t_i`. -/
private theorem ext_target_ne_ti [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {tj w u' : V} (htj : tj ∈ T.erase t₁) (hw : w ∈ C.cascade tj)
    (hu' : u' ∈ reservoir G (C.parts tj) tj w) (hvu' : G.Adj v u') : tj ≠ ti := by
  intro heq
  subst heq
  have hvw : v ≠ w := fun h => hext.not_cascade ⟨tj, htj, h ▸ hw⟩
  have hv_er : v ∈ (C.parts tj).erase w :=
    Finset.mem_erase.mpr ⟨hvw, Finset.mem_of_mem_erase hext.v_mem⟩
  exact hext.not_reservoir ⟨tj, htj, w, hw, mem_reservoir_of_adj hv_er hu' hvu'⟩

/-- For a valid configuration and `IsCascadeExtensible`, `HasExtTargetOfRank` holds for some `r`. -/
private theorem exists_extTargetOfRank [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u) :
    ∃ r, HasExtTargetOfRank G T t₁ C v r := by
  rcases hext.target with hu1 | ⟨tj, htj, w, hw, huR⟩
  · exact ⟨0, Or.inl ⟨rfl, u, hu1, hext.adj⟩⟩
  · obtain ⟨r, hr⟩ := hval.ranks_defined tj htj w hw
    exact ⟨r, Or.inr ⟨hr.pos, tj, htj, w, hw, hr, u, huR, hext.adj⟩⟩

/-- Membership characterization for `cascadeExtension` at `t ≠ ti`. -/
private theorem mem_cascadeExtension_ne [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v : V} {r : ℕ} {t x : V} (hne : t ≠ ti) :
    x ∈ (cascadeExtension G T t₁ C ti v r).cascade t ↔
      x ∈ C.cascade t ∧ HasRankAtMost G T t₁ C (r + 1) x := by
  classical
  simp only [cascadeExtension, ite_eq_right hne, List.mem_filter, decide_eq_true_eq]

/-- Membership characterization for `cascadeExtension` at `t = ti`. -/
private theorem mem_cascadeExtension_eq [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v : V} {r : ℕ} {x : V} :
    x ∈ (cascadeExtension G T t₁ C ti v r).cascade ti ↔
      (x ∈ C.cascade ti ∧ HasRankAtMost G T t₁ C r x) ∨ x = v := by
  classical
  simp only [cascadeExtension, ↓reduceIte, List.mem_append, List.mem_filter, decide_eq_true_eq,
    List.mem_singleton]

/-- Every cascade vertex of `C` with rank at most `r` is retained in `cascadeExtension`. -/
private theorem mem_cascadeExtension_of_le [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v : V} {r s : ℕ} {t x : V} (hs : s ≤ r)
    (hx : x ∈ C.cascade t) (hrx : HasRankAtMost G T t₁ C s x) :
    x ∈ (cascadeExtension G T t₁ C ti v r).cascade t := by
  by_cases hti : t = ti
  · subst hti
    exact mem_cascadeExtension_eq.mpr (Or.inl ⟨hx, hasRankAtMost_mono hs hrx⟩)
  · exact (mem_cascadeExtension_ne hti).mpr
      ⟨hx, hasRankAtMost_mono (Nat.le_succ_of_le hs) hrx⟩

/-- Any vertex `x ≠ v` in a cascade of `cascadeExtension` was already in that cascade of `C` with
rank at most `r + 1`. -/
private theorem mem_cascade_of_mem_cascadeExtension_ne [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {C : Config V} {ti v : V} {r : ℕ} {t x : V}
    (hx : x ∈ (cascadeExtension G T t₁ C ti v r).cascade t) (hxv : x ≠ v) :
    x ∈ C.cascade t ∧ HasRankAtMost G T t₁ C (r + 1) x := by
  by_cases hti : t = ti
  · subst hti
    rcases mem_cascadeExtension_eq.mp hx with ⟨h1, h2⟩ | rfl
    · exact ⟨h1, hasRankAtMost_mono (Nat.le_succ r) h2⟩
    · exact absurd rfl hxv
  · exact (mem_cascadeExtension_ne hti).mp hx

/-- Base case (`s = 1`) of rank preservation under `cascadeExtension` when `1 ≤ r`. -/
private theorem ext_hasRankAtMost_one_iff [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v : V} {r : ℕ}
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') (hr : 1 ≤ r) (x : V) :
    HasRankAtMost G T t₁ (cascadeExtension G T t₁ C ti v r) 1 x ↔
      HasRankAtMost G T t₁ C 1 x := by
  rw [hasRankAtMost_one, hasRankAtMost_one]
  constructor
  · rintro ⟨⟨t, ht, hx⟩, u', hu', hadj⟩
    by_cases hxv : x = v
    · subst hxv
      exact absurd (Or.inl ⟨rfl, u', hu', hadj⟩) (hmin 0 hr)
    · exact ⟨⟨t, ht, (mem_cascade_of_mem_cascadeExtension_ne hx hxv).left⟩, u', hu', hadj⟩
  · rintro ⟨⟨t, ht, hx⟩, u', hu', hadj⟩
    have hx' := mem_cascadeExtension_of_le (r := r) (ti := ti) (v := v) hr hx
      ((hasRankAtMost_one G T t₁ C x).mpr ⟨⟨t, ht, hx⟩, u', hu', hadj⟩)
    exact ⟨⟨t, ht, hx'⟩, u', hu', hadj⟩

/-- Inductive step (`s = m' + 2`) of rank preservation under `cascadeExtension`. -/
private theorem ext_hasRankAtMost_succ_succ_iff [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {C : Config V} {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r m' : ℕ} (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') (hmr : m' + 2 ≤ r)
    (ih_prev : ∀ y, HasRankAtMost G T t₁ (cascadeExtension G T t₁ C ti v r) (m' + 1) y ↔
      HasRankAtMost G T t₁ C (m' + 1) y) (x : V) :
    HasRankAtMost G T t₁ (cascadeExtension G T t₁ C ti v r) (m' + 2) x ↔
      HasRankAtMost G T t₁ C (m' + 2) x := by
  rw [hasRankAtMost_succ_succ, hasRankAtMost_succ_succ]
  constructor
  · rintro (hprev | ⟨t, ht, hx, t', ht', hne, w', hw', hrw', u', hu', hadj⟩)
    · exact Or.inl ((ih_prev x).mp hprev)
    · have hrw'_C : HasRankAtMost G T t₁ C (m' + 1) w' := (ih_prev w').mp hrw'
      have hw'_ne : w' ≠ v := fun h => hext.not_cascade (h ▸ hasRankAtMost_isCascadeVertex hrw'_C)
      have hw'_C : w' ∈ C.cascade t' := (mem_cascade_of_mem_cascadeExtension_ne hw' hw'_ne).left
      by_cases hxv : x = v
      · subst hxv
        obtain ⟨rw', hrw'_le, hrw'_exact⟩ := exists_hasRank_of_hasRankAtMost hrw'_C
        exact absurd (Or.inr ⟨hrw'_exact.pos, t', ht', w', hw'_C, hrw'_exact, u', hu', hadj⟩)
          (hmin rw' (by omega))
      · have hx_C : x ∈ C.cascade t := (mem_cascade_of_mem_cascadeExtension_ne hx hxv).left
        exact Or.inr ⟨t, ht, hx_C, t', ht', hne, w', hw'_C, hrw'_C, u', hu', hadj⟩
  · intro h
    have hx_C_rank : HasRankAtMost G T t₁ C (m' + 2) x :=
      (hasRankAtMost_succ_succ G T t₁ C m' x).mpr h
    rcases h with hprev | ⟨t, ht, hx, t', ht', hne, w', hw', hrw', u', hu', hadj⟩
    · exact Or.inl ((ih_prev x).mpr hprev)
    · have hw'_ext := mem_cascadeExtension_of_le (ti := ti) (v := v)
        (Nat.le_of_succ_le hmr) hw' hrw'
      exact Or.inr ⟨t, ht, mem_cascadeExtension_of_le hmr hx hx_C_rank, t', ht', hne, w', hw'_ext,
        (ih_prev w').mpr hrw', u', hu', hadj⟩

/-- Ranks up to `r` are unchanged by `cascadeExtension`, and `v` does not have rank `≤ r`. -/
private theorem ext_hasRankAtMost_iff [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    ∀ s ≤ r, ∀ x,
      HasRankAtMost G T t₁ (cascadeExtension G T t₁ C ti v r) s x ↔
        HasRankAtMost G T t₁ C s x := by
  intro s
  induction s with
  | zero =>
    intro _ x
    rw [hasRankAtMost_zero, hasRankAtMost_zero]
  | succ m ih =>
    intro hmr x
    cases m with
    | zero => exact ext_hasRankAtMost_one_iff hmin hmr x
    | succ m' => exact ext_hasRankAtMost_succ_succ_iff hext hmin hmr (ih (Nat.le_of_succ_le hmr)) x

/-- In `cascadeExtension`, the newly appended vertex `v` has exact rank `r + 1`. -/
private theorem ext_hasRank_v [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    HasRank G T t₁ (cascadeExtension G T t₁ C ti v r) v (r + 1) := by
  have hv_mem : v ∈ (cascadeExtension G T t₁ C ti v r).cascade ti :=
    mem_cascadeExtension_eq.mpr (Or.inr rfl)
  have hiff := ext_hasRankAtMost_iff hext hmin r (le_refl r) v
  have hnot : ¬ HasRankAtMost G T t₁ (cascadeExtension G T t₁ C ti v r) r v := by
    intro h
    exact hext.not_cascade (hasRankAtMost_isCascadeVertex (hiff.mp h))
  refine ⟨Nat.succ_pos r, ?_, by simpa only [Nat.add_sub_cancel] using hnot⟩
  rcases htgt with ⟨rfl, u', hu', hadj⟩ | ⟨hr1, tj, htj, w, hw, hrw, u', hu', hadj⟩
  · exact (hasRankAtMost_one ..).mpr ⟨⟨ti, hext.ti_mem, hv_mem⟩, u', hu', hadj⟩
  · obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
    have hne : tj ≠ ti := ext_target_ne_ti hext htj hw hu' hadj
    have hw_ext := mem_cascadeExtension_of_le (ti := ti) (v := v) (le_refl (r₀ + 1)) hw hrw.le
    have hrw_ext := (ext_hasRankAtMost_iff hext hmin (r₀ + 1) (le_refl _) w).mpr hrw.le
    exact (hasRankAtMost_succ_succ ..).mpr
      (Or.inr ⟨ti, hext.ti_mem, hv_mem, tj, htj, hne, w, hw_ext, hrw_ext, u', hu', hadj⟩)

/-- A retained cascade vertex of exact rank `r + 1` in `C` keeps rank `r + 1` in
`cascadeExtension`. -/
private theorem ext_hasRank_retained_top [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r')
    {t x : V} (ht : t ∈ T.erase t₁)
    (hx : x ∈ (cascadeExtension G T t₁ C ti v r).cascade t) (hxC : x ∈ C.cascade t)
    (hrx : HasRank G T t₁ C x (r + 1)) :
    HasRank G T t₁ (cascadeExtension G T t₁ C ti v r) x (r + 1) := by
  have hiff := ext_hasRankAtMost_iff hext hmin
  have hnot : ¬ HasRankAtMost G T t₁ (cascadeExtension G T t₁ C ti v r) r x := fun h =>
    hrx.not_lt (by simpa only [Nat.add_sub_cancel] using (hiff r (le_refl r) x).mp h)
  refine ⟨Nat.succ_pos r, ?_, by simpa only [Nat.add_sub_cancel] using hnot⟩
  cases r with
  | zero =>
    obtain ⟨_, u', hu', hadj⟩ := hasRank_one_iff.mp hrx
    exact (hasRankAtMost_one ..).mpr ⟨⟨t, ht, hx⟩, u', hu', hadj⟩
  | succ r₀ =>
    obtain ⟨t₀, ht₀, hx₀, t', ht', hne, w', hw', hrw', u', hu', hadj⟩ :=
      hasRank_succ_elim (Nat.succ_pos r₀) hrx
    have ht_eq : t₀ = t := hval.cascade_terminal_unique ht₀ ht hx₀ hxC
    subst ht_eq
    have hw'_ext := mem_cascadeExtension_of_le (ti := ti) (v := v) (le_refl (r₀ + 1)) hw' hrw'.le
    have hrw'_ext := (hiff (r₀ + 1) (le_refl _) w').mpr hrw'.le
    exact (hasRankAtMost_succ_succ ..).mpr
      (Or.inr ⟨t₀, ht, hx, t', ht', hne, w', hw'_ext, hrw'_ext, u', hu', hadj⟩)

/-- Every retained cascade vertex `x ≠ v` keeps its original rank in `cascadeExtension`. -/
private theorem ext_hasRank_retained [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r')
    {t x : V} (ht : t ∈ T.erase t₁)
    (hx : x ∈ (cascadeExtension G T t₁ C ti v r).cascade t) (hxv : x ≠ v) :
    ∀ s, HasRank G T t₁ (cascadeExtension G T t₁ C ti v r) x s ↔ HasRank G T t₁ C x s := by
  have hiff := ext_hasRankAtMost_iff hext hmin
  obtain ⟨hxC, hxle⟩ := mem_cascade_of_mem_cascadeExtension_ne hx hxv
  obtain ⟨rx, hrx⟩ := hval.ranks_defined t ht x hxC
  have hrx_le : rx ≤ r + 1 := by
    by_contra hgt
    exact hrx.not_lt (hasRankAtMost_mono (by omega) hxle)
  have hrx_ext : HasRank G T t₁ (cascadeExtension G T t₁ C ti v r) x rx := by
    rcases Nat.lt_or_eq_of_le hrx_le with hlt | rfl
    · have hle : rx ≤ r := Nat.le_of_lt_succ hlt
      exact ⟨hrx.pos, (hiff rx hle x).mpr hrx.le,
        fun h => hrx.not_lt ((hiff (rx - 1) (Nat.le_trans (Nat.sub_le rx 1) hle) x).mp h)⟩
    · exact ext_hasRank_retained_top hval hext hmin ht hx hxC hrx
  intro s
  exact ⟨fun hs => (hs.unique hrx_ext) ▸ hrx, fun hs => (hs.unique hrx) ▸ hrx_ext⟩

/-- Appending `v` to the truncated cascade of `V_{ti}` yields a valid cascade. -/
private theorem ext_ti_isCascade [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u) (r : ℕ) :
    let C' := cascadeExtension G T t₁ C ti v r
    IsCascade G (C'.parts ti) ti (C'.cascade ti) := by
  classical
  dsimp only
  let pref := (C.cascade ti).filter fun x => decide (HasRankAtMost G T t₁ C r x)
  have hpref : pref <+: C.cascade ti := hval.filter_rank_prefix hext.ti_mem r
  have hceq : (cascadeExtension G T t₁ C ti v r).cascade ti = pref ++ [v] := by
    simp only [cascadeExtension, ↓reduceIte, pref]
  have hci := hval.cascades ti hext.ti_mem
  have hvnot : v ∉ pref := fun hv => hext.not_cascade ⟨ti, hext.ti_mem, hpref.subset hv⟩
  rw [hceq]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hci.nodup.sublist hpref.sublist, List.nodup_singleton v, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton.mp hb] at heq
    exact hvnot (heq ▸ ha)
  · intro w hw
    rcases List.mem_append.mp hw with h1 | h2
    · exact hci.mem_erase w (hpref.subset h1)
    · rw [List.mem_singleton.mp h2]
      exact hext.v_mem
  · rw [List.isChain_append]
    refine ⟨isChain_of_prefix hpref hci.step, List.isChain_singleton v, ?_⟩
    intro a ha b hb
    rw [Option.mem_def] at ha hb
    have hb_eq : v = b := Option.some.inj hb
    subst hb_eq
    have ha_mem : a ∈ C.cascade ti := hpref.subset (List.mem_of_getLast? ha)
    exact fun hvR => hext.not_reservoir ⟨ti, hext.ti_mem, a, ha_mem, hvR⟩

/-- Ranks strictly increase along the updated cascade of `V_{ti}`. -/
private theorem ext_ti_ranks_strict [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    let C' := cascadeExtension G T t₁ C ti v r
    (C'.cascade ti).IsChain fun a b =>
      ∀ ra rb, HasRank G T t₁ C' a ra → HasRank G T t₁ C' b rb → ra < rb := by
  classical
  dsimp only
  let C' := cascadeExtension G T t₁ C ti v r
  let pref := (C.cascade ti).filter fun x => decide (HasRankAtMost G T t₁ C r x)
  have hpref : pref <+: C.cascade ti := hval.filter_rank_prefix hext.ti_mem r
  have hceq : C'.cascade ti = pref ++ [v] := by
    simp only [C', cascadeExtension, ↓reduceIte, pref]
  have hvnot : v ∉ pref := fun hv => hext.not_cascade ⟨ti, hext.ti_mem, hpref.subset hv⟩
  rw [show (cascadeExtension G T t₁ C ti v r).cascade ti = pref ++ [v] from hceq,
    List.isChain_append]
  refine ⟨?_, List.isChain_singleton v, ?_⟩
  · have horig := isChain_of_prefix hpref (hval.ranks_strict ti hext.ti_mem)
    refine List.isChain_iff_getElem.mpr fun k hk ra rb hra hrb => ?_
    have ha_mem : pref[k] ∈ pref := List.getElem_mem (Nat.lt_of_succ_lt hk)
    have hb_mem : pref[k + 1] ∈ pref := List.getElem_mem hk
    have hane : pref[k] ≠ v := fun h => hvnot (h ▸ ha_mem)
    have hbne : pref[k + 1] ≠ v := fun h => hvnot (h ▸ hb_mem)
    have ha_ext : pref[k] ∈ C'.cascade ti := hceq ▸ List.mem_append_left [v] ha_mem
    have hb_ext : pref[k + 1] ∈ C'.cascade ti := hceq ▸ List.mem_append_left [v] hb_mem
    have hraC := (ext_hasRank_retained hval hext hmin hext.ti_mem ha_ext hane ra).mp hra
    have hrbC := (ext_hasRank_retained hval hext hmin hext.ti_mem hb_ext hbne rb).mp hrb
    exact List.isChain_iff_getElem.mp horig k hk ra rb hraC hrbC
  · intro a ha b hb ra rb hra hrb
    rw [Option.mem_def] at ha hb
    have hb_eq : v = b := Option.some.inj hb
    rw [← hb_eq] at hrb
    have ha_pref : a ∈ pref := List.mem_of_getLast? ha
    have hane : a ≠ v := fun h => hvnot (h ▸ ha_pref)
    have ha_ext : a ∈ C'.cascade ti := hceq ▸ List.mem_append_left [v] ha_pref
    have hraC := (ext_hasRank_retained hval hext hmin hext.ti_mem ha_ext hane ra).mp hra
    have hrb_eq : rb = r + 1 := hrb.unique (ext_hasRank_v hext htgt hmin)
    have ha_le : HasRankAtMost G T t₁ C r a :=
      decide_eq_true_iff.mp (List.mem_filter.mp ha_pref).right
    have hra_le : ra ≤ r := by
      by_contra hgt
      exact hraC.not_lt (hasRankAtMost_mono (by omega) ha_le)
    omega

/-- Ranks strictly increase along the truncated cascade of any terminal `t ≠ ti`. -/
private theorem ext_ne_ti_ranks_strict [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r')
    {t : V} (ht : t ∈ T.erase t₁) (hti : t ≠ ti) :
    let C' := cascadeExtension G T t₁ C ti v r
    (C'.cascade t).IsChain fun a b =>
      ∀ ra rb, HasRank G T t₁ C' a ra → HasRank G T t₁ C' b rb → ra < rb := by
  dsimp only
  let C' := cascadeExtension G T t₁ C ti v r
  have hpref : C'.cascade t <+: C.cascade t := by
    simp only [C', cascadeExtension, ite_eq_right hti]
    exact hval.filter_rank_prefix ht (r + 1)
  have horig := isChain_of_prefix hpref (hval.ranks_strict t ht)
  refine List.isChain_iff_getElem.mpr fun k hk ra rb hra hrb => ?_
  have ha_ext : (C'.cascade t)[k] ∈ C'.cascade t := List.getElem_mem (Nat.lt_of_succ_lt hk)
  have hb_ext : (C'.cascade t)[k + 1] ∈ C'.cascade t := List.getElem_mem hk
  have hane : (C'.cascade t)[k] ≠ v :=
    fun h => hext.not_cascade ⟨t, ht, h ▸ hpref.subset ha_ext⟩
  have hbne : (C'.cascade t)[k + 1] ≠ v :=
    fun h => hext.not_cascade ⟨t, ht, h ▸ hpref.subset hb_ext⟩
  have hraC := (ext_hasRank_retained hval hext hmin ht ha_ext hane ra).mp hra
  have hrbC := (ext_hasRank_retained hval hext hmin ht hb_ext hbne rb).mp hrb
  exact List.isChain_iff_getElem.mp horig k hk ra rb hraC hrbC

/-- `cascadeExtension` produces a valid configuration. -/
theorem cascadeExtension_isValid [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    IsValidConfig G T t₁ n (cascadeExtension G T t₁ C ti v r) := by
  let C' := cascadeExtension G T t₁ C ti v r
  refine ⟨hval.packing, ?_, ?_, ?_⟩
  · intro t ht
    by_cases hti : t = ti
    · subst hti
      exact ext_ti_isCascade hval hext r
    · have hpref : C'.cascade t <+: C.cascade t := by
        simp only [C', cascadeExtension, ite_eq_right hti]
        exact hval.filter_rank_prefix ht (r + 1)
      have hc := hval.cascades t ht
      exact ⟨hc.nodup.sublist hpref.sublist, fun w hw => hc.mem_erase w (hpref.subset hw),
        isChain_of_prefix hpref hc.step⟩
  · intro t ht w hw
    by_cases hwv : w = v
    · subst hwv
      exact ⟨r + 1, ext_hasRank_v hext htgt hmin⟩
    · have hwC : w ∈ C.cascade t := (mem_cascade_of_mem_cascadeExtension_ne hw hwv).left
      obtain ⟨rw, hrw⟩ := hval.ranks_defined t ht w hwC
      exact ⟨rw, (ext_hasRank_retained hval hext hmin ht hw hwv rw).mpr hrw⟩
  · intro t ht
    by_cases hti : t = ti
    · subst hti
      exact ext_ti_ranks_strict hval hext htgt hmin
    · exact ext_ne_ti_ranks_strict hval hext hmin ht hti

/-- For `s ≤ r`, `cascadeExtension` preserves `ρ_s`. -/
private theorem ext_rankReservoirCard_eq [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r')
    {s : ℕ} (hs : s ≤ r) :
    rankReservoirCard G T t₁ (cascadeExtension G T t₁ C ti v r) s =
      rankReservoirCard G T t₁ C s := by
  let C' := cascadeExtension G T t₁ C ti v r
  have hset : rankReservoir G T t₁ C' s = rankReservoir G T t₁ C s := by
    ext z
    simp only [mem_rankReservoir_iff]
    constructor
    · rintro ⟨t, ht, w, hw, hrw, hz⟩
      have hwne : w ≠ v := by
        intro heq
        subst heq
        have := hrw.unique (ext_hasRank_v hext htgt hmin)
        omega
      have hrwC := (ext_hasRank_retained hval hext hmin ht hw hwne s).mp hrw
      exact ⟨t, ht, w, (mem_cascade_of_mem_cascadeExtension_ne hw hwne).left, hrwC, hz⟩
    · rintro ⟨t, ht, w, hw, hrw, hz⟩
      have hw_ext := mem_cascadeExtension_of_le (ti := ti) (v := v) hs hw hrw.le
      have hwne : w ≠ v := fun h => hext.not_cascade ⟨t, ht, h ▸ hw⟩
      have hrw_ext := (ext_hasRank_retained hval hext hmin ht hw_ext hwne s).mpr hrw
      exact ⟨t, ht, w, hw_ext, hrw_ext, hz⟩
  rw [rankReservoirCard_def, rankReservoirCard_def, hset]

/-- After `cascadeExtension`, the rank-`(r + 1)` reservoir in `V_{ti}` equals `R(v)`. -/
private theorem ext_rankReservoirInPart_ti_eq [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    rankReservoirInPart G T t₁ (cascadeExtension G T t₁ C ti v r) ti (r + 1) =
      reservoir G (C.parts ti) ti v := by
  let C' := cascadeExtension G T t₁ C ti v r
  have hv_rank := ext_hasRank_v hext htgt hmin
  have hv_mem : v ∈ C'.cascade ti := mem_cascadeExtension_eq.mpr (Or.inr rfl)
  ext z
  rw [mem_rankReservoirInPart_iff]
  constructor
  · rintro ⟨_, w, hw, hrw, hz⟩
    by_cases hwv : w = v
    · exact hwv ▸ hz
    · have hw_ext : w ∈ C'.cascade ti := hw
      have hrwC := (ext_hasRank_retained hval hext hmin hext.ti_mem hw_ext hwv (r + 1)).mp hrw
      rcases mem_cascadeExtension_eq.mp hw_ext with ⟨_, hle⟩ | rfl
      · exact absurd hle (by simpa only [Nat.add_sub_cancel] using hrwC.not_lt)
      · exact absurd rfl hwv
  · intro hz
    exact ⟨reservoir_subset hz, v, hv_mem, hv_rank, hz⟩

/-- At rank `r + 1`, `cascadeExtension` strictly increases the reservoir contribution of `V_{ti}`.
-/
private theorem ext_part_card_lt [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    (rankReservoirInPart G T t₁ C ti (r + 1)).card <
      (rankReservoirInPart G T t₁ (cascadeExtension G T t₁ C ti v r) ti (r + 1)).card := by
  rw [ext_rankReservoirInPart_ti_eq hval hext htgt hmin]
  by_cases hex : ∃ x ∈ C.cascade ti, HasRank G T t₁ C x (r + 1)
  · obtain ⟨x, hx, hrx⟩ := hex
    have hold_eq : rankReservoirInPart G T t₁ C ti (r + 1) = reservoir G (C.parts ti) ti x := by
      ext z
      rw [mem_rankReservoirInPart_iff]
      exact ⟨fun ⟨_, w, hw, hrw, hz⟩ =>
        (hval.cascade_unique_of_rank hext.ti_mem hw hx hrw hrx) ▸ hz,
        fun hz => ⟨reservoir_subset hz, x, hx, hrx, hz⟩⟩
    rw [hold_eq]
    have hxv : x ≠ v := fun h => hext.not_cascade ⟨ti, hext.ti_mem, h ▸ hx⟩
    have hvnotR : v ∉ reservoir G (C.parts ti) ti x :=
      fun hvR => hext.not_reservoir ⟨ti, hext.ti_mem, x, hx, hvR⟩
    have hsub := lemma_B_3 (hval.packing.connected ti (Finset.mem_of_mem_erase hext.ti_mem))
      ((hval.cascades ti hext.ti_mem).mem_erase x hx) hext.v_mem hxv hvnotR
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem not_mem_reservoir_self] at hcard
    omega
  · have hempty : rankReservoirInPart G T t₁ C ti (r + 1) = ∅ := by
      ext z
      rw [mem_rankReservoirInPart_iff]
      simp only [Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨w, hw, hrw, _⟩
      exact hex ⟨w, hw, hrw⟩
    rw [hempty, Finset.card_empty]
    have hti_mem : ti ∈ reservoir G (C.parts ti) ti v :=
      root_mem_reservoir (hval.packing.self_mem ti (Finset.mem_of_mem_erase hext.ti_mem))
        (Finset.ne_of_mem_erase hext.v_mem)
    exact Finset.card_pos.mpr ⟨ti, hti_mem⟩

/-- At rank `r + 1`, `cascadeExtension` strictly increases `ρ_{r + 1}`. -/
private theorem ext_rankReservoirCard_succ_lt [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u)
    {r : ℕ} (htgt : HasExtTargetOfRank G T t₁ C v r)
    (hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r') :
    rankReservoirCard G T t₁ C (r + 1) <
      rankReservoirCard G T t₁ (cascadeExtension G T t₁ C ti v r) (r + 1) := by
  let C' := cascadeExtension G T t₁ C ti v r
  have hval' := cascadeExtension_isValid hval hext htgt hmin
  rw [hval.rankReservoirCard_eq_sum (r + 1), hval'.rankReservoirCard_eq_sum (r + 1)]
  refine Finset.sum_lt_sum ?_ ⟨ti, hext.ti_mem, ext_part_card_lt hval hext htgt hmin⟩
  intro t ht
  by_cases hti : t = ti
  · subst hti
    exact Nat.le_of_lt (ext_part_card_lt hval hext htgt hmin)
  · have heq :
        rankReservoirInPart G T t₁ C' t (r + 1) = rankReservoirInPart G T t₁ C t (r + 1) := by
      ext z
      rw [mem_rankReservoirInPart_iff, mem_rankReservoirInPart_iff]
      constructor
      · rintro ⟨hz, w, hw, hrw, hzR⟩
        have hwne : w ≠ v := fun h =>
          hext.not_cascade ⟨t, ht, h ▸ ((mem_cascadeExtension_ne hti).mp hw).left⟩
        exact ⟨hz, w, ((mem_cascadeExtension_ne hti).mp hw).left,
          (ext_hasRank_retained hval hext hmin ht hw hwne (r + 1)).mp hrw, hzR⟩
      · rintro ⟨hz, w, hw, hrw, hzR⟩
        have hw_ext := (mem_cascadeExtension_ne (v := v) hti).mpr ⟨hw, hrw.le⟩
        have hwne : w ≠ v := fun h => hext.not_cascade ⟨t, ht, h ▸ hw⟩
        exact ⟨hz, w, hw_ext,
          (ext_hasRank_retained hval hext hmin ht hw_ext hwne (r + 1)).mpr hrw, hzR⟩
    rw [heq]

/-- **Lemma B.4** (Cascade extension). Given a valid configuration `C` and an edge `(v, u)`
satisfying `IsCascadeExtensible`, there exists a valid configuration `C'` with lexicographically
larger rank vector `ρ`. -/
theorem lemma_B_4 [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {ti v u : V} (hext : IsCascadeExtensible G T t₁ C ti v u) :
    ∃ C', IsValidConfig G T t₁ n C' ∧
      RankVecLexLt (rankVec G T t₁ C) (rankVec G T t₁ C') := by
  classical
  have hex := exists_extTargetOfRank hval hext
  let r := Nat.find hex
  have htgt : HasExtTargetOfRank G T t₁ C v r := Nat.find_spec hex
  have hmin : ∀ r' < r, ¬ HasExtTargetOfRank G T t₁ C v r' := fun r' hr' => Nat.find_min hex hr'
  let C' := cascadeExtension G T t₁ C ti v r
  have hval' := cascadeExtension_isValid hval hext htgt hmin
  have hv_rank := ext_hasRank_v hext htgt hmin
  have hr_lt : r < Fintype.card V := hasRank_le_card hv_rank
  refine ⟨C', hval', ⟨⟨r, hr_lt⟩, ?_, ?_⟩⟩
  · intro j hj
    rw [rankVec_apply, rankVec_apply]
    have hle : j.val + 1 ≤ r := hj
    exact (ext_rankReservoirCard_eq hval hext htgt hmin hle).symm
  · rw [rankVec_apply, rankVec_apply]
    exact ext_rankReservoirCard_succ_lt hval hext htgt hmin

end Papers.arxiv_2608_30945

end
