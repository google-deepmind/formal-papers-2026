/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.LocalConnectivity.Configuration
import Papers.arxiv_2608_30945.LocalConnectivity.CascadeExtension
import Papers.arxiv_2608_30945.LocalConnectivity.Paths

/-!
# Bridge shift (Algorithm 9 and Lemma B.5)

Formalizes the bridge shift procedure (Algorithm 9) and Lemma B.5 of Appendix B: given a valid
configuration `C` containing a bridge, either the conclusion of Theorem 8 already holds (an
unallocated vertex can be added to `V_1`), or there exists a valid configuration `C'` with
lexicographically larger rank vector `ρ`.

Both branches of Algorithm 9 replace a vertex `rem ∈ V_i` (either a leaf `x ≠ w` of the subtree
rooted at `w`, or `w` itself when `V_i \ {w} = R(w)`) by the unallocated tail `v` of a
minimum-rank bridge `(v, u)` and truncate all cascades to ranks at most `r` or `r - 1`. We bundle
this common step in `bridgeReplace` and prove Lemma B.5 by strong induction on the minimum bridge
rank `r`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset LocalConnectivity

variable {V : Type*}

/-! ### Extending `V_1` by an unallocated vertex -/

/-- Adding an unallocated vertex `v ∈ U` with a directed edge into `V_1` extends `V_1` by one
vertex, yielding the conclusion of Theorem 8. -/
theorem packing_insert_unallocated [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hpack : IsConnectedPacking G T C.parts n)
    (ht₁ : t₁ ∈ T) {v u : V} (hvU : v ∈ unallocated T C) (hu : u ∈ C.parts t₁) (hvu : G.Adj v u) :
    IsConnectedPacking G T (Function.update C.parts t₁ (insert v (C.parts t₁)))
      (Function.update n t₁ (n t₁ + 1)) := by
  have hv_not : ∀ t ∈ T, v ∉ C.parts t := by
    intro t ht hvt
    have hmem : v ∈ T.biUnion C.parts := Finset.mem_biUnion.mpr ⟨t, ht, hvt⟩
    exact (Finset.mem_sdiff.mp hvU).right hmem
  have hvt₁ : v ≠ t₁ := fun h => hv_not t₁ ht₁ (h ▸ hpack.self_mem t₁ ht₁)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht t' ht' hne
    by_cases h1 : t = t₁
    · subst h1
      have h2 : t' ≠ t := hne.symm
      rw [Function.update_self, Function.update_of_ne h2, Finset.disjoint_insert_left]
      exact ⟨hv_not t' ht', hpack.disjoint t ht t' ht' hne⟩
    · by_cases h2 : t' = t₁
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self, Finset.disjoint_insert_right]
        exact ⟨hv_not t ht, hpack.disjoint t ht t' ht' hne⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hpack.disjoint t ht t' ht' hne
  · intro t ht
    by_cases h1 : t = t₁
    · subst h1
      rw [Function.update_self]
      exact Finset.mem_insert_of_mem (hpack.self_mem t ht)
    · rw [Function.update_of_ne h1]
      exact hpack.self_mem t ht
  · intro t ht
    by_cases h1 : t = t₁
    · subst h1
      rw [Function.update_self]
      exact isConnectedTo_insert (hpack.connected t ht) hu hvu
    · rw [Function.update_of_ne h1]
      exact hpack.connected t ht
  · intro t ht
    by_cases h1 : t = t₁
    · subst h1
      rw [Function.update_self, Function.update_self, Finset.erase_insert_of_ne hvt₁]
      rw [Finset.card_insert_of_notMem (fun h => hv_not t ht (Finset.mem_of_mem_erase h))]
      rw [hpack.card_erase t ht]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      exact hpack.card_erase t ht

/-! ### Common replacement step of Algorithm 9 (`BridgeShift`) -/

open Classical in
/-- One replacement step of Algorithm 9 (`BridgeShift`): replace `rem ∈ V_{ti}` with an unallocated
vertex `v ∈ U`, and truncate every cascade to vertices of rank at most `keepRank`. -/
noncomputable def bridgeReplace [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (ti rem v : V) (keepRank : ℕ) : Config V where
  parts := Function.update C.parts ti (insert v ((C.parts ti).erase rem))
  cascade t := (C.cascade t).filter fun x => decide (HasRankAtMost G T t₁ C keepRank x)

/-- Membership characterization for cascades after `bridgeReplace`. -/
private theorem mem_bridgeReplace_cascade [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti rem v : V} {keepRank : ℕ} {t x : V} :
    x ∈ (bridgeReplace G T t₁ C ti rem v keepRank).cascade t ↔
      x ∈ C.cascade t ∧ HasRankAtMost G T t₁ C keepRank x := by
  classical
  simp only [bridgeReplace, List.mem_filter, decide_eq_true_eq]

/-- Value of the updated part `V_{ti}` after `bridgeReplace`. -/
private theorem bridgeReplace_parts_eq [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti rem v : V} {keepRank : ℕ} :
    (bridgeReplace G T t₁ C ti rem v keepRank).parts ti = insert v ((C.parts ti).erase rem) := by
  simp only [bridgeReplace, Function.update_self]

/-- Parts `V_t` for `t ≠ ti` are unchanged by `bridgeReplace`. -/
private theorem bridgeReplace_parts_ne [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {ti rem v : V} {keepRank : ℕ} {t : V} (hne : t ≠ ti) :
    (bridgeReplace G T t₁ C ti rem v keepRank).parts t = C.parts t := by
  simp only [bridgeReplace, Function.update_of_ne hne]

/-- Replacing `rem ∈ V_{ti}` by an unallocated vertex `v` keeps all parts pairwise disjoint. -/
private theorem bridgeReplace_parts_disjoint [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hpack : IsConnectedPacking G T C.parts n)
    {ti rem v : V} (hvU : v ∈ unallocated T C) (keepRank : ℕ) :
    ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      Disjoint ((bridgeReplace G T t₁ C ti rem v keepRank).parts t)
        ((bridgeReplace G T t₁ C ti rem v keepRank).parts t') := by
  have hv_not : ∀ t ∈ T, v ∉ C.parts t := fun t ht hvt =>
    (Finset.mem_sdiff.mp hvU).right (Finset.mem_biUnion.mpr ⟨t, ht, hvt⟩)
  intro t ht t' ht' hne
  by_cases h1 : t = ti
  · subst h1
    rw [bridgeReplace_parts_eq, bridgeReplace_parts_ne hne.symm, Finset.disjoint_insert_left]
    exact ⟨hv_not t' ht', (hpack.disjoint t ht t' ht' hne).mono_left (Finset.erase_subset _ _)⟩
  · by_cases h2 : t' = ti
    · subst h2
      rw [bridgeReplace_parts_ne h1, bridgeReplace_parts_eq, Finset.disjoint_insert_right]
      exact ⟨hv_not t ht, (hpack.disjoint t ht t' ht' hne).mono_right (Finset.erase_subset _ _)⟩
    · rw [bridgeReplace_parts_ne h1, bridgeReplace_parts_ne h2]
      exact hpack.disjoint t ht t' ht' hne

/-- Replacing `rem ∈ V_{ti} \ {t_i}` by an unallocated vertex `v` with an edge into
`V_{ti} \ {rem}` preserves `IsConnectedPacking`. -/
private theorem bridgeReplace_packing [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hpack : IsConnectedPacking G T C.parts n)
    {ti rem v u : V} (hti : ti ∈ T.erase t₁) (hrem : rem ∈ (C.parts ti).erase ti)
    (hconn_rem : IsConnectedTo G (((C.parts ti).erase rem : Finset V) : Set V) ti)
    (hvU : v ∈ unallocated T C) (hu : u ∈ (C.parts ti).erase rem) (hvu : G.Adj v u)
    (keepRank : ℕ) :
    IsConnectedPacking G T (bridgeReplace G T t₁ C ti rem v keepRank).parts n := by
  have hv_not : ∀ t ∈ T, v ∉ C.parts t := fun t ht hvt =>
    (Finset.mem_sdiff.mp hvU).right (Finset.mem_biUnion.mpr ⟨t, ht, hvt⟩)
  have htiT : ti ∈ T := Finset.mem_of_mem_erase hti
  have hvti : v ≠ ti := fun h => hv_not ti htiT (h ▸ hpack.self_mem ti htiT)
  have hti_rem : ti ∈ (C.parts ti).erase rem :=
    Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hrem).symm, hpack.self_mem ti htiT⟩
  refine ⟨bridgeReplace_parts_disjoint hpack hvU keepRank, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t = ti
    · subst h1
      rw [bridgeReplace_parts_eq]
      exact Finset.mem_insert_of_mem hti_rem
    · rw [bridgeReplace_parts_ne h1]
      exact hpack.self_mem t ht
  · intro t ht
    by_cases h1 : t = ti
    · subst h1
      rw [bridgeReplace_parts_eq]
      exact isConnectedTo_insert hconn_rem hu hvu
    · rw [bridgeReplace_parts_ne h1]
      exact hpack.connected t ht
  · intro t ht
    by_cases h1 : t = ti
    · subst h1
      rw [bridgeReplace_parts_eq, Finset.erase_insert_of_ne hvti]
      have hv_not' : v ∉ ((C.parts t).erase rem).erase t :=
        fun h => hv_not t ht (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hv_not', Finset.erase_right_comm,
        Finset.card_erase_of_mem hrem, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨rem, hrem⟩)]
      exact hpack.card_erase t ht
    · rw [bridgeReplace_parts_ne h1]
      exact hpack.card_erase t ht

/-- Forward inclusion of lower-rank reservoir preservation under `bridgeReplace`: no path to `t_i`
in `V'_{ti} \ {y}` can use the newly added vertex `v`, by minimality of the bridge rank `r`. -/
private theorem bridgeReplace_reservoir_subset_of_rank_lt [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V}
    (hval : IsValidConfig G T t₁ n C) {r : ℕ} {ti rem v : V} (hti : ti ∈ T.erase t₁)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    (keepRank : ℕ) {y : V} (hy : y ∈ C.cascade ti) {ry : ℕ} (hry : HasRank G T t₁ C y ry)
    (hry_lt : ry < r) :
    reservoir G ((bridgeReplace G T t₁ C ti rem v keepRank).parts ti) ti y ⊆
      reservoir G (C.parts ti) ti y := by
  have htiT : ti ∈ T := Finset.mem_of_mem_erase hti
  have hv_not : v ∉ C.parts ti :=
    fun h => (Finset.mem_sdiff.mp hvU).right (Finset.mem_biUnion.mpr ⟨ti, htiT, h⟩)
  have hv_ne_ti : v ≠ ti := fun h => hv_not (h ▸ hval.packing.self_mem ti htiT)
  intro z hz
  rw [mem_reservoir_iff, bridgeReplace_parts_eq] at hz
  obtain ⟨_, p, hp, hpS⟩ := hz
  have hv_not_p : v ∉ p := by
    intro hvp
    obtain ⟨u', q, hvu', hq, hvnotq, hqsub⟩ := isDipath_step_after hp hvp hv_ne_ti
    have hqA : ∀ a ∈ q, a ∈ (C.parts ti).erase y := by
      intro a ha
      have haS := hpS a (hqsub a ha)
      have hane_v : a ≠ v := fun h => hvnotq (h ▸ ha)
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase haS) with rfl | ha_er
      · exact absurd rfl hane_v
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase haS, Finset.mem_of_mem_erase ha_er⟩
    have hu'R : u' ∈ reservoir G (C.parts ti) ti y :=
      mem_reservoir_iff.mpr ⟨Finset.mem_of_mem_erase (hqA u' (isDipath_head_mem hq)), q, hq, hqA⟩
    exact hmin ry hry_lt v u' ⟨hvU, hvu', ti, hti, y, hy, hry, hu'R⟩
  have hpA : ∀ a ∈ p, a ∈ (C.parts ti).erase y := by
    intro a ha
    have haS := hpS a ha
    have hane_v : a ≠ v := fun h => hv_not_p (h ▸ ha)
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase haS) with rfl | ha_er
    · exact absurd rfl hane_v
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase haS, Finset.mem_of_mem_erase ha_er⟩
  exact mem_reservoir_iff.mpr ⟨Finset.mem_of_mem_erase (hpA z (isDipath_head_mem hp)), p, hp, hpA⟩

/-- Backward inclusion of lower-rank reservoir preservation under `bridgeReplace`: since
`rem ∉ R(w)` and `R(y) ⊆ R(w)`, every path in `V_{ti} \ {y}` witnessing `z ∈ R(y)` avoids `rem`. -/
private theorem reservoir_subset_bridgeReplace_of_rank_lt [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (keepRank : ℕ) {y : V} (hy : y ∈ C.cascade ti) {ry : ℕ} (hry : HasRank G T t₁ C y ry)
    (hry_lt : ry < r) :
    reservoir G (C.parts ti) ti y ⊆
      reservoir G ((bridgeReplace G T t₁ C ti rem v keepRank).parts ti) ti y := by
  have hsub_w : insert y (reservoir G (C.parts ti) ti y) ⊆ reservoir G (C.parts ti) ti w :=
    hval.reservoir_mono_of_rank_lt hti hy hw hry hrw hry_lt
  intro z hz
  obtain ⟨hzA, p, hp, hpA⟩ := mem_reservoir_iff.mp hz
  have hp_no_rem : ∀ a ∈ p, a ≠ rem := fun a ha heq =>
    hrem_notR (heq ▸ hsub_w (Finset.mem_insert_of_mem (mem_reservoir_of_dipath hp hpA ha)))
  have hz_ne_rem : z ≠ rem := hp_no_rem z (isDipath_head_mem hp)
  rw [mem_reservoir_iff, bridgeReplace_parts_eq]
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz_ne_rem, hzA⟩), p, hp, fun a ha => ?_⟩
  have haA := hpA a ha
  exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase haA,
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp_no_rem a ha, Finset.mem_of_mem_erase haA⟩)⟩

/-- Replacing a vertex outside `R(w)` by the tail `v` of a minimum-rank bridge of rank `r`
preserves the reservoir `R(y)` of every lower-rank cascade vertex `y ∈ V_{ti}` (`rank(y) < r`). -/
private theorem bridgeReplace_reservoir_eq_of_rank_lt [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    (keepRank : ℕ) {y : V} (hy : y ∈ C.cascade ti) {ry : ℕ} (hry : HasRank G T t₁ C y ry)
    (hry_lt : ry < r) :
    reservoir G ((bridgeReplace G T t₁ C ti rem v keepRank).parts ti) ti y =
      reservoir G (C.parts ti) ti y :=
  Finset.Subset.antisymm
    (bridgeReplace_reservoir_subset_of_rank_lt hval hti hvU hmin keepRank hy hry hry_lt)
    (reservoir_subset_bridgeReplace_of_rank_lt hval hti hw hrw hrem_notR keepRank hy hry hry_lt)

/-- Base case (`s = 1`) of rank preservation under `bridgeReplace`. -/
private theorem bridgeReplace_hasRankAtMost_one_iff [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {C : Config V} {ti rem v : V} (hti : ti ∈ T.erase t₁)
    {keepRank : ℕ} (h1k : 1 ≤ keepRank) (x : V) :
    HasRankAtMost G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) 1 x ↔
      HasRankAtMost G T t₁ C 1 x := by
  have hparts_t₁ : (bridgeReplace G T t₁ C ti rem v keepRank).parts t₁ = C.parts t₁ :=
    bridgeReplace_parts_ne (Finset.ne_of_mem_erase hti).symm
  rw [hasRankAtMost_one, hasRankAtMost_one, hparts_t₁]
  constructor
  · rintro ⟨⟨t, ht, hx⟩, u', hu', hadj⟩
    exact ⟨⟨t, ht, (mem_bridgeReplace_cascade.mp hx).left⟩, u', hu', hadj⟩
  · rintro ⟨⟨t, ht, hx⟩, u', hu', hadj⟩
    have h1 : HasRankAtMost G T t₁ C 1 x :=
      (hasRankAtMost_one ..).mpr ⟨⟨t, ht, hx⟩, u', hu', hadj⟩
    exact ⟨⟨t, ht, mem_bridgeReplace_cascade.mpr ⟨hx, hasRankAtMost_mono h1k h1⟩⟩, u', hu', hadj⟩

/-- Inductive step (`s = m' + 2`) of rank preservation under `bridgeReplace`. -/
private theorem bridgeReplace_hasRankAtMost_step [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank m' : ℕ} (hkeep : keepRank ≤ r) (hmk : m' + 2 ≤ keepRank)
    (ih_prev : ∀ y, HasRankAtMost G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) (m' + 1) y ↔
      HasRankAtMost G T t₁ C (m' + 1) y) (x : V) :
    HasRankAtMost G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) (m' + 2) x ↔
      HasRankAtMost G T t₁ C (m' + 2) x := by
  let C' := bridgeReplace G T t₁ C ti rem v keepRank
  have hres_eq : ∀ t' ∈ T.erase t₁, ∀ w' ∈ C.cascade t', HasRankAtMost G T t₁ C (m' + 1) w' →
      reservoir G (C'.parts t') t' w' = reservoir G (C.parts t') t' w' := by
    intro t' ht' w' hw' hrw'
    by_cases ht'i : t' = ti
    · subst ht'i
      obtain ⟨rw', hrw'_le, hrw'_ex⟩ := exists_hasRank_of_hasRankAtMost hrw'
      exact bridgeReplace_reservoir_eq_of_rank_lt hval hti hw hrw hrem_notR hvU hmin keepRank
        hw' hrw'_ex (by omega)
    · exact congrArg (fun A => reservoir G A t' w') (bridgeReplace_parts_ne ht'i)
  rw [hasRankAtMost_succ_succ, hasRankAtMost_succ_succ]
  constructor
  · rintro (hprev | ⟨t, ht, hx, t', ht', hne, w', hw', hrw', u', hu', hadj⟩)
    · exact Or.inl ((ih_prev x).mp hprev)
    · have hw'C := (mem_bridgeReplace_cascade.mp hw').left
      have hrw'C := (ih_prev w').mp hrw'
      rw [hres_eq t' ht' w' hw'C hrw'C] at hu'
      exact Or.inr ⟨t, ht, (mem_bridgeReplace_cascade.mp hx).left,
        t', ht', hne, w', hw'C, hrw'C, u', hu', hadj⟩
  · intro h
    have hx_le : HasRankAtMost G T t₁ C (m' + 2) x := (hasRankAtMost_succ_succ ..).mpr h
    rcases h with hprev | ⟨t, ht, hx, t', ht', hne, w', hw', hrw', u', hu', hadj⟩
    · exact Or.inl ((ih_prev x).mpr hprev)
    · have hx' : x ∈ C'.cascade t :=
        mem_bridgeReplace_cascade.mpr ⟨hx, hasRankAtMost_mono hmk hx_le⟩
      have hw'_new : w' ∈ C'.cascade t' :=
        mem_bridgeReplace_cascade.mpr ⟨hw', hasRankAtMost_mono (Nat.le_of_succ_le hmk) hrw'⟩
      rw [← hres_eq t' ht' w' hw' hrw'] at hu'
      exact Or.inr ⟨t, ht, hx', t', ht', hne, w', hw'_new, (ih_prev w').mpr hrw', u', hu', hadj⟩

/-- In `bridgeReplace` with `keepRank ≤ r`, ranks up to `keepRank` are completely preserved. -/
private theorem bridgeReplace_hasRankAtMost_iff [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank : ℕ} (hkeep : keepRank ≤ r) :
    ∀ s ≤ keepRank, ∀ x,
      HasRankAtMost G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) s x ↔
        HasRankAtMost G T t₁ C s x := by
  intro s
  induction s with
  | zero =>
    intro _ x
    rw [hasRankAtMost_zero, hasRankAtMost_zero]
  | succ m ih =>
    intro hmk x
    cases m with
    | zero => exact bridgeReplace_hasRankAtMost_one_iff hti hmk x
    | succ m' =>
      exact bridgeReplace_hasRankAtMost_step hval hti hw hrw hrem_notR hvU hmin hkeep hmk
        (ih (Nat.le_of_succ_le hmk)) x

/-- Every retained cascade vertex in `bridgeReplace` keeps its exact rank. -/
private theorem bridgeReplace_hasRank_iff [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank : ℕ} (hkeep : keepRank ≤ r) {t x : V} (ht : t ∈ T.erase t₁)
    (hx : x ∈ (bridgeReplace G T t₁ C ti rem v keepRank).cascade t) :
    ∀ s, HasRank G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) x s ↔ HasRank G T t₁ C x s := by
  have hiff := bridgeReplace_hasRankAtMost_iff hval hti hw hrw hrem_notR hvU hmin hkeep
  obtain ⟨hxC, hxle⟩ := mem_bridgeReplace_cascade.mp hx
  obtain ⟨rx, hrx⟩ := hval.ranks_defined t ht x hxC
  have hrx_le : rx ≤ keepRank := by
    by_contra hgt
    exact hrx.not_lt (hasRankAtMost_mono (by omega) hxle)
  have hrx' : HasRank G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) x rx :=
    ⟨hrx.pos, (hiff rx hrx_le x).mpr hrx.le,
      fun h => hrx.not_lt ((hiff (rx - 1) (Nat.le_trans (Nat.sub_le rx 1) hrx_le) x).mp h)⟩
  intro s
  constructor
  · intro hs
    exact (hs.unique hrx') ▸ hrx
  · intro hs
    exact (hs.unique hrx) ▸ hrx'

/-- Each truncated cascade in `bridgeReplace` remains a valid cascade. -/
private theorem bridgeReplace_isCascade [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank : ℕ} (hkeep : keepRank ≤ r)
    (hrem_not_kept : rem ∉ (bridgeReplace G T t₁ C ti rem v keepRank).cascade ti)
    {t : V} (ht : t ∈ T.erase t₁) :
    let C' := bridgeReplace G T t₁ C ti rem v keepRank
    IsCascade G (C'.parts t) t (C'.cascade t) := by
  dsimp only
  let C' := bridgeReplace G T t₁ C ti rem v keepRank
  have hpref : C'.cascade t <+: C.cascade t := hval.filter_rank_prefix ht keepRank
  have hc := hval.cascades t ht
  refine ⟨hc.nodup.sublist hpref.sublist, ?_, ?_⟩
  · intro x hx
    have hx_er := hc.mem_erase x (hpref.subset hx)
    by_cases hti' : t = ti
    · subst hti'
      have hxne : x ≠ rem := fun h => hrem_not_kept (h ▸ hx)
      rw [bridgeReplace_parts_eq]
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx_er,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne, Finset.mem_of_mem_erase hx_er⟩)⟩
    · rw [bridgeReplace_parts_ne hti']
      exact hx_er
  · have hchain := isChain_of_prefix hpref hc.step
    have hstrict := isChain_of_prefix hpref (hval.ranks_strict t ht)
    refine List.isChain_iff_getElem.mpr fun k hk => ?_
    have hnot := List.isChain_iff_getElem.mp hchain k hk
    by_cases hti' : t = ti
    · subst hti'
      obtain ⟨haC, _⟩ := mem_bridgeReplace_cascade.mp (List.getElem_mem (Nat.lt_of_succ_lt hk))
      obtain ⟨hbC, hble⟩ := mem_bridgeReplace_cascade.mp (List.getElem_mem hk)
      obtain ⟨ra, hra⟩ := hval.ranks_defined t ht _ haC
      obtain ⟨rb, hrb⟩ := hval.ranks_defined t ht _ hbC
      have hlt := List.isChain_iff_getElem.mp hstrict k hk ra rb hra hrb
      have hrble : rb ≤ keepRank := by
        by_contra hgt
        exact hrb.not_lt (hasRankAtMost_mono (by omega) hble)
      rw [bridgeReplace_reservoir_eq_of_rank_lt hval hti hw hrw hrem_notR hvU hmin keepRank
        haC hra (by omega)]
      exact hnot
    · rw [bridgeReplace_parts_ne hti']
      exact hnot

/-- Ranks strictly increase along each truncated cascade in `bridgeReplace`. -/
private theorem bridgeReplace_ranks_strict [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank : ℕ} (hkeep : keepRank ≤ r) {t : V} (ht : t ∈ T.erase t₁) :
    let C' := bridgeReplace G T t₁ C ti rem v keepRank
    (C'.cascade t).IsChain fun a b =>
      ∀ ra rb, HasRank G T t₁ C' a ra → HasRank G T t₁ C' b rb → ra < rb := by
  dsimp only
  let C' := bridgeReplace G T t₁ C ti rem v keepRank
  have hpref : C'.cascade t <+: C.cascade t := hval.filter_rank_prefix ht keepRank
  have hstrict := isChain_of_prefix hpref (hval.ranks_strict t ht)
  refine List.isChain_iff_getElem.mpr fun k hk ra rb hra hrb => ?_
  have ha_mem : (C'.cascade t)[k] ∈ C'.cascade t := List.getElem_mem (Nat.lt_of_succ_lt hk)
  have hb_mem : (C'.cascade t)[k + 1] ∈ C'.cascade t := List.getElem_mem hk
  have hraC :=
    (bridgeReplace_hasRank_iff hval hti hw hrw hrem_notR hvU hmin hkeep ht ha_mem ra).mp hra
  have hrbC :=
    (bridgeReplace_hasRank_iff hval hti hw hrw hrem_notR hvU hmin hkeep ht hb_mem rb).mp hrb
  exact List.isChain_iff_getElem.mp hstrict k hk ra rb hraC hrbC

/-- `bridgeReplace` yields a valid configuration when `keepRank ≤ r` and `rem` is not retained in
`V_{ti}`'s truncated cascade. -/
private theorem bridgeReplace_isValid [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v u : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem : rem ∈ (C.parts ti).erase ti)
    (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hconn_rem : IsConnectedTo G (((C.parts ti).erase rem : Finset V) : Set V) ti)
    (hvU : v ∈ unallocated T C) (hu : u ∈ (C.parts ti).erase rem) (hvu : G.Adj v u)
    (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank : ℕ} (hkeep : keepRank ≤ r)
    (hrem_not_kept : rem ∉ (bridgeReplace G T t₁ C ti rem v keepRank).cascade ti) :
    IsValidConfig G T t₁ n (bridgeReplace G T t₁ C ti rem v keepRank) :=
  ⟨bridgeReplace_packing hval.packing hti hrem hconn_rem hvU hu hvu keepRank,
    fun _ ht => bridgeReplace_isCascade hval hti hw hrw hrem_notR hvU hmin hkeep hrem_not_kept ht,
    fun t ht x hx =>
      let ⟨rx, hrx⟩ := hval.ranks_defined t ht x (mem_bridgeReplace_cascade.mp hx).left
      ⟨rx, (bridgeReplace_hasRank_iff hval hti hw hrw hrem_notR hvU hmin hkeep ht hx rx).mpr hrx⟩,
    fun _ ht => bridgeReplace_ranks_strict hval hti hw hrw hrem_notR hvU hmin hkeep ht⟩

/-- `bridgeReplace` preserves `ρ_s` for every rank `s` strictly below `r` and at most `keepRank`. -/
private theorem bridgeReplace_rankReservoirCard_eq [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w rem v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hrem_notR : rem ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {keepRank : ℕ} (hkeep : keepRank ≤ r) {s : ℕ} (hs_lt : s < r) (hs_keep : s ≤ keepRank) :
    rankReservoirCard G T t₁ (bridgeReplace G T t₁ C ti rem v keepRank) s =
      rankReservoirCard G T t₁ C s := by
  let C' := bridgeReplace G T t₁ C ti rem v keepRank
  have hres_eq : ∀ t ∈ T.erase t₁, ∀ y ∈ C.cascade t, HasRank G T t₁ C y s →
      reservoir G (C'.parts t) t y = reservoir G (C.parts t) t y := by
    intro t ht y hy hry
    by_cases hti' : t = ti
    · subst hti'
      exact bridgeReplace_reservoir_eq_of_rank_lt hval hti hw hrw hrem_notR hvU hmin keepRank
        hy hry hs_lt
    · simp only [C', bridgeReplace, Function.update_of_ne hti']
  have hset : rankReservoir G T t₁ C' s = rankReservoir G T t₁ C s := by
    ext z
    rw [mem_rankReservoir_iff, mem_rankReservoir_iff]
    constructor
    · rintro ⟨t, ht, y, hy, hry, hz⟩
      have hyC := (mem_bridgeReplace_cascade.mp hy).left
      have hryC :=
        (bridgeReplace_hasRank_iff hval hti hw hrw hrem_notR hvU hmin hkeep ht hy s).mp hry
      rw [hres_eq t ht y hyC hryC] at hz
      exact ⟨t, ht, y, hyC, hryC, hz⟩
    · rintro ⟨t, ht, y, hy, hry, hz⟩
      have hy' : y ∈ C'.cascade t :=
        mem_bridgeReplace_cascade.mpr ⟨hy, hasRankAtMost_mono hs_keep hry.le⟩
      have hry' :=
        (bridgeReplace_hasRank_iff hval hti hw hrw hrem_notR hvU hmin hkeep ht hy' s).mpr hry
      rw [← hres_eq t ht y hy hry] at hz
      exact ⟨t, ht, y, hy', hry', hz⟩
  rw [rankReservoirCard_def, rankReservoirCard_def, hset]

/-! ### Case 1 of Algorithm 9: replacing a leaf `x ∈ V_i \ (R(w) ∪ {w})` -/

/-- Deleting a leaf `x` of `G[V_i \ R(w)]` (rooted at `w`) leaves `G[V_i \ {x}]` connected to
`t_i`. -/
private theorem connectedTo_erase_leaf [DecidableEq V] {G : Digraph V} {A : Finset V} {t w x : V}
    (hconn : IsConnectedTo G (A : Set V) t) (hw : w ∈ A.erase t)
    (hx : x ∈ (A \ reservoir G A t w).erase w)
    (hconn_sub : IsConnectedTo G (((A \ reservoir G A t w).erase x : Finset V) : Set V) w) :
    IsConnectedTo G ((A.erase x : Finset V) : Set V) t := by
  have hxne_w : x ≠ w := Finset.ne_of_mem_erase hx
  have hx_notR : x ∉ reservoir G A t w := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).right
  have hw_path : ∃ pw, G.IsDipath w t pw ∧ ∀ a ∈ pw, a ∈ ((A.erase x : Finset V) : Set V) := by
    obtain ⟨pw, hpw, hpwA⟩ := hconn w (Finset.mem_of_mem_erase hw)
    refine ⟨pw, hpw, fun a ha => Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, hpwA a ha⟩)⟩
    intro hax
    have ha_in := dipath_from_root_subset_insert_reservoir hpw hpwA a ha
    rcases Finset.mem_insert.mp (hax ▸ ha_in) with hxw | hxR
    · exact hxne_w hxw
    · exact hx_notR hxR
  intro z hz
  have hzA : z ∈ A := Finset.mem_of_mem_erase (Finset.mem_coe.mp hz)
  have hzne_x : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_coe.mp hz)
  by_cases hzR : z ∈ reservoir G A t w
  · obtain ⟨p, hp, hpR⟩ := reservoir_isConnectedTo (G := G) (A := A) (t := t) (v := w) z
      (Finset.mem_coe.mpr hzR)
    refine ⟨p, hp, fun a ha => Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_,
      reservoir_subset (Finset.mem_coe.mp (hpR a ha))⟩)⟩
    intro hax
    exact hx_notR (hax ▸ Finset.mem_coe.mp (hpR a ha))
  · have hz_sub : z ∈ (A \ reservoir G A t w).erase x :=
      Finset.mem_erase.mpr ⟨hzne_x, Finset.mem_sdiff.mpr ⟨hzA, hzR⟩⟩
    obtain ⟨p₁, hp₁, hp₁_sub⟩ := hconn_sub z (Finset.mem_coe.mpr hz_sub)
    obtain ⟨pw, hpw, hpw_sub⟩ := hw_path
    have hp₁_er : ∀ a ∈ p₁, a ∈ ((A.erase x : Finset V) : Set V) := by
      intro a ha
      have ha' := Finset.mem_coe.mp (hp₁_sub a ha)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha',
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha')).left⟩)
    exact exists_dipath_trans hp₁ hp₁_er hpw hpw_sub

/-- In a valid configuration, if `w` is the rank-`r` vertex in `C.cascade ti`, then
`rankReservoirInPart` for `ti` at rank `r` equals `R(w)`. -/
private theorem rankReservoirInPart_eq_reservoir [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) {ti w : V} {r : ℕ}
    (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti) (hrw : HasRank G T t₁ C w r) :
    rankReservoirInPart G T t₁ C ti r = reservoir G (C.parts ti) ti w := by
  ext z
  rw [mem_rankReservoirInPart_iff]
  exact ⟨fun ⟨_, y, hy, hry, hz⟩ => (hval.cascade_unique_of_rank hti hy hw hry hrw) ▸ hz,
    fun hz => ⟨reservoir_subset hz, w, hw, hrw, hz⟩⟩

/-- Replacing `x ∉ R(w)` by `v` does not shrink `R(w)`. -/
private theorem bridgeReplace_reservoir_w_subset [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {C : Config V} {ti w x v : V} (hx_notR : x ∉ reservoir G (C.parts ti) ti w)
    (keepRank : ℕ) :
    reservoir G (C.parts ti) ti w ⊆
      reservoir G ((bridgeReplace G T t₁ C ti x v keepRank).parts ti) ti w := by
  intro z hz
  obtain ⟨p, hp, hpR⟩ := reservoir_isConnectedTo (G := G) (A := C.parts ti) (t := ti)
    (v := w) z (Finset.mem_coe.mpr hz)
  refine mem_reservoir_iff.mpr ⟨?_, p, hp, ?_⟩
  · rw [bridgeReplace_parts_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun h => hx_notR (h ▸ hz), reservoir_subset hz⟩)
  · intro a ha
    have haR : a ∈ reservoir G (C.parts ti) ti w := Finset.mem_coe.mp (hpR a ha)
    rw [bridgeReplace_parts_eq]
    exact Finset.mem_erase.mpr ⟨fun h => not_mem_reservoir_self (h ▸ haR),
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hx_notR (h ▸ haR), reservoir_subset haR⟩)⟩

/-- In Case 1 of Lemma B.5, replacing leaf `x` by `v` strictly enlarges the rank-`r` reservoir
contribution of `V_{ti}`. -/
private theorem bridgeShift_case_nonempty_part_lt [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w x v u : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hx_notR : x ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hvu : G.Adj v u)
    (huR : u ∈ reservoir G (C.parts ti) ti w)
    (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    (hval' : IsValidConfig G T t₁ n (bridgeReplace G T t₁ C ti x v r)) :
    (rankReservoirInPart G T t₁ C ti r).card <
      (rankReservoirInPart G T t₁ (bridgeReplace G T t₁ C ti x v r) ti r).card := by
  let C' := bridgeReplace G T t₁ C ti x v r
  have htiT : ti ∈ T := Finset.mem_of_mem_erase hti
  have hw_er : w ∈ (C.parts ti).erase ti := (hval.cascades ti hti).mem_erase w hw
  have hw' : w ∈ C'.cascade ti := mem_bridgeReplace_cascade.mpr ⟨hw, hrw.le⟩
  have hrw' : HasRank G T t₁ C' w r :=
    (bridgeReplace_hasRank_iff hval hti hw hrw hx_notR hvU hmin (le_refl r) hti hw' r).mpr hrw
  rw [rankReservoirInPart_eq_reservoir hval hti hw hrw,
    rankReservoirInPart_eq_reservoir hval' hti hw' hrw']
  have hsub := bridgeReplace_reservoir_w_subset (T := T) (t₁ := t₁) (v := v) hx_notR r
  have hv_not : v ∉ C.parts ti :=
    fun h => (Finset.mem_sdiff.mp hvU).right (Finset.mem_biUnion.mpr ⟨ti, htiT, h⟩)
  have hv_notR : v ∉ reservoir G (C.parts ti) ti w := fun h => hv_not (reservoir_subset h)
  have hv_new : v ∈ reservoir G (C'.parts ti) ti w := by
    have hv_er : v ∈ (C'.parts ti).erase w := by
      rw [bridgeReplace_parts_eq]
      exact Finset.mem_erase.mpr ⟨fun h => hv_not (h ▸ Finset.mem_of_mem_erase hw_er),
        Finset.mem_insert_self v _⟩
    exact mem_reservoir_of_adj hv_er (hsub huR) hvu
  have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hv_new, hsub⟩)
  rw [Finset.card_insert_of_notMem hv_notR] at hcard
  exact Nat.lt_of_succ_le hcard

/-- A vertex `x ≠ w` outside `R(w)` cannot be retained in `V_{ti}`'s cascade truncated at rank
`r`. -/
private theorem bridgeShift_leaf_not_kept [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) {r : ℕ} {ti w x v : V}
    (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti) (hrw : HasRank G T t₁ C w r)
    (hxne_w : x ≠ w) (hx_notR : x ∉ reservoir G (C.parts ti) ti w) :
    x ∉ (bridgeReplace G T t₁ C ti x v r).cascade ti := by
  intro hxkept
  obtain ⟨hxC, hxle⟩ := mem_bridgeReplace_cascade.mp hxkept
  obtain ⟨rx, hrx⟩ := hval.ranks_defined ti hti x hxC
  have hrx_le : rx ≤ r := by
    by_contra hgt
    exact hrx.not_lt (hasRankAtMost_mono (by omega) hxle)
  rcases Nat.lt_or_eq_of_le hrx_le with hlt | heq
  · exact hx_notR (hval.reservoir_mono_of_rank_lt hti hxC hw hrx hrw hlt
      (Finset.mem_insert_self x _))
  · exact hxne_w (hval.cascade_unique_of_rank hti hxC hw (heq ▸ hrx) hrw)

/-- For `t ≠ ti`, `bridgeReplace` with `keepRank = r` preserves the rank-`r` reservoir in `V_t`. -/
private theorem bridgeReplace_rankReservoirInPart_ne_eq [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w x v : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hx_notR : x ∉ reservoir G (C.parts ti) ti w)
    (hvU : v ∈ unallocated T C) (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    {t : V} (ht : t ∈ T.erase t₁) (hti' : t ≠ ti) :
    rankReservoirInPart G T t₁ (bridgeReplace G T t₁ C ti x v r) t r =
      rankReservoirInPart G T t₁ C t r := by
  ext z
  rw [mem_rankReservoirInPart_iff, mem_rankReservoirInPart_iff, bridgeReplace_parts_ne hti']
  constructor
  · rintro ⟨hz, y, hy, hry, hzR⟩
    have hyC := (mem_bridgeReplace_cascade.mp hy).left
    have hryC :=
      (bridgeReplace_hasRank_iff hval hti hw hrw hx_notR hvU hmin (le_refl r) ht hy r).mp hry
    exact ⟨hz, y, hyC, hryC, hzR⟩
  · rintro ⟨hz, y, hy, hry, hzR⟩
    have hy' : y ∈ (bridgeReplace G T t₁ C ti x v r).cascade t :=
      mem_bridgeReplace_cascade.mpr ⟨hy, hry.le⟩
    have hry' :=
      (bridgeReplace_hasRank_iff hval hti hw hrw hx_notR hvU hmin (le_refl r) ht hy' r).mpr hry
    exact ⟨hz, y, hy', hry', hzR⟩

/-- Case 1 of Lemma B.5: when `V_i \ (R(w) ∪ {w})` is nonempty, replacing a leaf `x` by `v` and
truncating above rank `r` yields a valid configuration with `ρ'_j = ρ_j` for `j < r` and
`ρ_r < ρ'_r`. -/
private theorem bridgeShift_case_nonempty [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {r : ℕ} {ti w v u : V} (hti : ti ∈ T.erase t₁) (hw : w ∈ C.cascade ti)
    (hrw : HasRank G T t₁ C w r) (hvU : v ∈ unallocated T C) (hvu : G.Adj v u)
    (huR : u ∈ reservoir G (C.parts ti) ti w)
    (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    (hne : ((C.parts ti \ reservoir G (C.parts ti) ti w).erase w).Nonempty) :
    ∃ C', IsValidConfig G T t₁ n C' ∧
      (∀ j, 1 ≤ j → j < r → rankReservoirCard G T t₁ C' j = rankReservoirCard G T t₁ C j) ∧
      rankReservoirCard G T t₁ C r < rankReservoirCard G T t₁ C' r := by
  have htiT : ti ∈ T := Finset.mem_of_mem_erase hti
  have hw_er : w ∈ (C.parts ti).erase ti := (hval.cascades ti hti).mem_erase w hw
  have hw_sub : w ∈ C.parts ti \ reservoir G (C.parts ti) ti w :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hw_er, not_mem_reservoir_self⟩
  have hconn_sub := complement_reservoir_isConnectedTo (hval.packing.connected ti htiT) hw_er
  obtain ⟨x, hx, hconn_x⟩ := exists_leaf_connectedTo hw_sub hconn_sub hne
  have hx_notR : x ∉ reservoir G (C.parts ti) ti w :=
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).right
  have hx_er : x ∈ (C.parts ti).erase ti :=
    Finset.mem_erase.mpr ⟨fun h => hx_notR (h.symm ▸ root_mem_reservoir
      (hval.packing.self_mem ti htiT) (Finset.ne_of_mem_erase hw_er)),
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).left⟩
  have hconn_rem := connectedTo_erase_leaf (hval.packing.connected ti htiT) hw_er hx hconn_x
  have hu_er : u ∈ (C.parts ti).erase x :=
    Finset.mem_erase.mpr ⟨fun h => hx_notR (h ▸ huR), reservoir_subset huR⟩
  have hx_not_kept :=
    bridgeShift_leaf_not_kept (v := v) hval hti hw hrw (Finset.ne_of_mem_erase hx) hx_notR
  let C' := bridgeReplace G T t₁ C ti x v r
  have hval' := bridgeReplace_isValid hval hti hw hrw hx_er hx_notR hconn_rem hvU hu_er hvu hmin
    (le_refl r) hx_not_kept
  refine ⟨C', hval', fun j _ hj =>
    bridgeReplace_rankReservoirCard_eq hval hti hw hrw hx_notR hvU hmin (le_refl r) hj
      (Nat.le_of_lt hj), ?_⟩
  rw [hval.rankReservoirCard_eq_sum r, hval'.rankReservoirCard_eq_sum r]
  have hpart_lt := bridgeShift_case_nonempty_part_lt hval hti hw hrw hx_notR hvU hvu huR hmin hval'
  refine Finset.sum_lt_sum ?_ ⟨ti, hti, hpart_lt⟩
  intro t ht
  by_cases hti' : t = ti
  · subst hti'
    exact Nat.le_of_lt hpart_lt
  · rw [bridgeReplace_rankReservoirInPart_ne_eq hval hti hw hrw hx_notR hvU hmin ht hti']

/-! ### Strong induction for Algorithm 9 (`BridgeShift`) and Lemma B.5 -/

/-- In Case 2 of Lemma B.5, removing `w` from `V_{ti}` and adding `v` makes `w` unallocated. -/
private theorem bridgeReplace_removed_unallocated [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hpack : IsConnectedPacking G T C.parts n)
    {ti w v : V} (hti : ti ∈ T.erase t₁) (hw_mem : w ∈ C.parts ti) (hvU : v ∈ unallocated T C)
    (keepRank : ℕ) :
    w ∈ unallocated T (bridgeReplace G T t₁ C ti w v keepRank) := by
  have htiT : ti ∈ T := Finset.mem_of_mem_erase hti
  have hv_not_ti : v ∉ C.parts ti :=
    fun h => (Finset.mem_sdiff.mp hvU).right (Finset.mem_biUnion.mpr ⟨ti, htiT, h⟩)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
  rw [Finset.mem_biUnion]
  rintro ⟨t, ht, hwt⟩
  by_cases hti' : t = ti
  · subst hti'
    rw [bridgeReplace_parts_eq] at hwt
    rcases Finset.mem_insert.mp hwt with hwv | hwer
    · exact hv_not_ti (hwv ▸ hw_mem)
    · exact (Finset.ne_of_mem_erase hwer) rfl
  · rw [bridgeReplace_parts_ne hti'] at hwt
    exact Finset.disjoint_left.mp (hpack.disjoint ti htiT t ht (Ne.symm hti')) hw_mem hwt

/-- Recursive step condition for Case 2 of Algorithm 9 (`BridgeShift`): `C₁` is a valid
configuration preserving `ρ_j` for all `j < r` and admitting a minimum-rank bridge of rank
`r₁ < r`. -/
private structure BridgeShiftRecStep [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (t₁ : V) (n : V → ℕ) (C : Config V) (r : ℕ) (C₁ : Config V) (r₁ : ℕ) : Prop where
  /-- Validity of `C₁`. -/
  valid : IsValidConfig G T t₁ n C₁
  /-- The new minimum bridge rank is strictly smaller than `r`. -/
  rank_lt : r₁ < r
  /-- Witness bridge of rank `r₁` in `C₁`. -/
  has_bridge : ∃ v₁ u₁, IsBridgeOfRank G T t₁ C₁ r₁ v₁ u₁
  /-- Minimality of `r₁` in `C₁`. -/
  min_rank : ∀ r' < r₁, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C₁ r' v' u'
  /-- Reservoir counts below `r` are unchanged from `C`. -/
  card_eq : ∀ j < r, rankReservoirCard G T t₁ C₁ j = rankReservoirCard G T t₁ C j

/-- Case 2 setup of Lemma B.5: when `V_i \ (R(w) ∪ {w}) = ∅`, replacing `w` by `v` and truncating
above rank `r - 1` either directly extends `V_1` (when `r = 1`) or produces a valid configuration
with a strictly smaller minimum bridge rank `r₁ < r`. -/
private theorem bridgeShift_case_empty_step [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} (ht₁ : t₁ ∈ T) {n : V → ℕ} {C : Config V}
    (hval : IsValidConfig G T t₁ n C) {r : ℕ} {ti w v u : V} (hti : ti ∈ T.erase t₁)
    (hw : w ∈ C.cascade ti) (hrw : HasRank G T t₁ C w r) (hvU : v ∈ unallocated T C)
    (hvu : G.Adj v u) (huR : u ∈ reservoir G (C.parts ti) ti w)
    (hmin : ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u')
    (hempty : ¬ ((C.parts ti \ reservoir G (C.parts ti) ti w).erase w).Nonempty) :
    (∃ S', IsConnectedPacking G T S' (Function.update n t₁ (n t₁ + 1))) ∨
      ∃ C₁ r₁, BridgeShiftRecStep G T t₁ n C r C₁ r₁ := by
  have hw_er : w ∈ (C.parts ti).erase ti := (hval.cascades ti hti).mem_erase w hw
  have hres_eq : (C.parts ti).erase w = reservoir G (C.parts ti) ti w := by
    refine Finset.Subset.antisymm (fun z hz => ?_) reservoir_subset_erase
    by_contra hzR
    exact hempty ⟨z, Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase hz, Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz, hzR⟩⟩⟩
  have hw_not_kept : w ∉ (bridgeReplace G T t₁ C ti w v (r - 1)).cascade ti :=
    fun hwkept => hrw.not_lt (mem_bridgeReplace_cascade.mp hwkept).right
  let C₁ := bridgeReplace G T t₁ C ti w v (r - 1)
  have hval₁ := bridgeReplace_isValid hval hti hw hrw hw_er not_mem_reservoir_self
    (hres_eq ▸ reservoir_isConnectedTo) hvU (hres_eq.symm ▸ huR) hvu hmin (Nat.sub_le r 1)
    hw_not_kept
  have hw_unalloc := bridgeReplace_removed_unallocated hval.packing hti
    (Finset.mem_of_mem_erase hw_er) hvU (r - 1)
  rcases Nat.eq_or_lt_of_le hrw.pos with rfl | hgt
  · obtain ⟨_, u₁, hu₁, hwu₁⟩ := hasRank_one_iff.mp hrw
    have hu₁' : u₁ ∈ C₁.parts t₁ := by
      rw [bridgeReplace_parts_ne (Finset.ne_of_mem_erase hti).symm]
      exact hu₁
    exact Or.inl ⟨_, packing_insert_unallocated hval₁.packing ht₁ hw_unalloc hu₁' hwu₁⟩
  · obtain ⟨t₀, ht₀, hw₀, tj, htj, hne_j, w', hw', hrw', u', hu', hwu'⟩ :=
      hasRank_succ_elim (by omega : 1 ≤ r - 1) ((by omega : r - 1 + 1 = r) ▸ hrw)
    have ht_eq : t₀ = ti := hval.cascade_terminal_unique ht₀ hti hw₀ hw
    subst ht_eq
    have hw'_C₁ : w' ∈ C₁.cascade tj := mem_bridgeReplace_cascade.mpr ⟨hw', hrw'.le⟩
    have hrw'_C₁ : HasRank G T t₁ C₁ w' (r - 1) :=
      (bridgeReplace_hasRank_iff hval hti hw hrw not_mem_reservoir_self hvU hmin
        (Nat.sub_le r 1) htj hw'_C₁ (r - 1)).mpr hrw'
    have hu'_C₁ : u' ∈ reservoir G (C₁.parts tj) tj w' := by
      rw [bridgeReplace_parts_ne hne_j]
      exact hu'
    obtain ⟨r₁, v₁, u₁, hbr_r₁, hmin₁⟩ := hval₁.exists_min_rank_bridge
      ⟨w, u', hw_unalloc, ⟨tj, htj, w', hw'_C₁, hu'_C₁⟩, hwu'⟩
    have hr₁_lt : r₁ < r := by
      by_contra hge
      exact hmin₁ (r - 1) (by omega) w u' ⟨hw_unalloc, hwu', tj, htj, w', hw'_C₁, hrw'_C₁, hu'_C₁⟩
    exact Or.inr ⟨C₁, r₁, hval₁, hr₁_lt, ⟨v₁, u₁, hbr_r₁⟩, hmin₁, fun j hj =>
      bridgeReplace_rankReservoirCard_eq hval hti hw hrw not_mem_reservoir_self hvU hmin
        (Nat.sub_le r 1) hj (by omega)⟩

/-- Strong-induction form of Algorithm 9 (`BridgeShift`): if a valid configuration `C` has a
minimum-rank bridge of rank `r`, then either the conclusion of Theorem 8 holds, or there exist a
valid configuration `C'` and a coordinate `s` (`1 ≤ s ≤ r`) where `ρ'` agrees with `ρ` below `s`
and strictly exceeds `ρ` at `s`. -/
private theorem bridgeShift_aux [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} (ht₁ : t₁ ∈ T) {n : V → ℕ} :
    ∀ r, ∀ C : Config V, IsValidConfig G T t₁ n C →
      (∃ v u, IsBridgeOfRank G T t₁ C r v u) →
      (∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u') →
      (∃ S', IsConnectedPacking G T S' (Function.update n t₁ (n t₁ + 1))) ∨
        (∃ C', IsValidConfig G T t₁ n C' ∧
          ∃ s, 1 ≤ s ∧ s ≤ r ∧
            (∀ j, 1 ≤ j → j < s → rankReservoirCard G T t₁ C' j = rankReservoirCard G T t₁ C j) ∧
            rankReservoirCard G T t₁ C s < rankReservoirCard G T t₁ C' s) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro C hval ⟨v, u, hvU, hvu, ti, hti, w, hw, hrw, huR⟩ hmin
    by_cases hne : ((C.parts ti \ reservoir G (C.parts ti) ti w).erase w).Nonempty
    · obtain ⟨C', hval', heq, hlt⟩ :=
        bridgeShift_case_nonempty hval hti hw hrw hvU hvu huR hmin hne
      exact Or.inr ⟨C', hval', r, hrw.pos, le_refl r, heq, hlt⟩
    · rcases bridgeShift_case_empty_step ht₁ hval hti hw hrw hvU hvu huR hmin hne with
          hdone | ⟨C₁, r₁, hstep⟩
      · exact Or.inl hdone
      · rcases ih r₁ hstep.rank_lt C₁ hstep.valid hstep.has_bridge hstep.min_rank
            with hdone | ⟨C', hval', s, hs1, hsr₁, heq₁, hlt₁⟩
        · exact Or.inl hdone
        · have hr₁_lt := hstep.rank_lt
          refine Or.inr ⟨C', hval', s, hs1, Nat.le_trans hsr₁ (Nat.le_of_lt hr₁_lt), ?_, ?_⟩
          · intro j hj1 hjs
            rw [heq₁ j hj1 hjs, hstep.card_eq j (by omega)]
          · rw [← hstep.card_eq s (by omega)]
            exact hlt₁

/-- **Lemma B.5** (Bridge shift). Let `C` be a valid configuration containing a bridge. Then either
the conclusion of Theorem 8 already holds, or there exists a valid configuration `C'` with
lexicographically larger rank vector `ρ`. -/
theorem lemma_B_5 [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    (ht₁ : t₁ ∈ T) {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    (hbr : ∃ v u, IsBridge G T t₁ C v u) :
    (∃ S', IsConnectedPacking G T S' (Function.update n t₁ (n t₁ + 1))) ∨
      (∃ C', IsValidConfig G T t₁ n C' ∧
        RankVecLexLt (rankVec G T t₁ C) (rankVec G T t₁ C')) := by
  obtain ⟨r, v, u, hbr_r, hmin⟩ := hval.exists_min_rank_bridge hbr
  rcases bridgeShift_aux ht₁ r C hval ⟨v, u, hbr_r⟩ hmin with
      hdone | ⟨C', hval', s, hs1, hsr, heq, hlt⟩
  · exact Or.inl hdone
  · obtain ⟨_, _, _, _, _, _, hrw, _⟩ := hbr_r
    have hr_le : r ≤ Fintype.card V := hasRank_le_card hrw
    have hs_lt : s - 1 < Fintype.card V := by omega
    refine Or.inr ⟨C', hval', ⟨⟨s - 1, hs_lt⟩, ?_, ?_⟩⟩
    · intro j hj
      rw [rankVec_apply, rankVec_apply]
      have hj_lt : j.val + 1 < s := by
        have : j.val < s - 1 := hj
        omega
      exact (heq (j.val + 1) (Nat.succ_pos j.val) hj_lt).symm
    · rw [rankVec_apply, rankVec_apply]
      have hseq : s - 1 + 1 = s := by omega
      rw [hseq]
      exact hlt

end Papers.arxiv_2608_30945

end
