/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Main
import Papers.arxiv_2608_30945.LocalConnectivity.BridgeShift
import Papers.arxiv_2608_30945.LocalConnectivity.CascadeExtension
import Papers.arxiv_2608_30945.LocalConnectivity.Configuration
import Papers.arxiv_2608_30945.LocalConnectivity.Paths

/-!
# Theorems 8 and 7: The Győri–Lovász theorem under local connectivity (Appendix B)

Completes the proof of Theorem 8 (`LocalConnectivity.theorem_8`, via Algorithm 7 `GLIncremental`
and the
terminal configuration barrier argument) and deduces Theorem 7 (`LocalConnectivity.theorem_7`, the
Győri–Lovász theorem under the local connectivity condition) by starting from `V_t = {t}` and
applying Theorem 8 repeatedly while some part has fewer than `c_t` non-terminals. Both are
re-exported with their full statements in `Theorems.lean`.

Also includes non-vacuity witnesses (`theorem_7_nonvacuous`, `theorem_8_nonvacuous`) showing that
the hypotheses of both theorems are jointly satisfiable on a non-degenerate graph.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset LocalConnectivity

variable {V : Type*}

/-! ### Terminal configuration analysis (Proof of Theorem 8) -/

/-- In a connected packing, any non-root element of `S t` (`t ∈ T`) is a non-terminal. -/
private theorem packing_not_mem_T_of_mem_erase [DecidableEq V] {G : Digraph V} {T : Finset V}
    {S : V → Finset V} {n : V → ℕ} (hpack : IsConnectedPacking G T S n)
    {t z : V} (ht : t ∈ T) (hz : z ∈ (S t).erase t) : z ∉ T := by
  intro hzT
  have hne : z ≠ t := Finset.ne_of_mem_erase hz
  have hdisj := hpack.disjoint t ht z hzT hne.symm
  exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hz) (hpack.self_mem z hzT)

/-- The set `I` of non-distinguished terminals with nonempty cascades. -/
private def activeTerminals [DecidableEq V] (T : Finset V) (t₁ : V) (C : Config V) : Finset V :=
  (T.erase t₁).filter fun t => C.cascade t ≠ []

/-- The last vertex `z_t` of a nonempty cascade in `V_t` (defaulting to `t` if empty). -/
private def lastCascade (C : Config V) (t : V) : V :=
  if h : C.cascade t ≠ [] then (C.cascade t).getLast h else t

/-- The barrier set `Y = V_1 ∪ ⋃_{t ∈ I} (R(z_t) ∪ {z_t})` in the proof of Theorem 8. -/
private noncomputable def barrierSet [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) : Finset V :=
  C.parts t₁ ∪ (activeTerminals T t₁ C).biUnion fun t =>
    insert (lastCascade C t) (reservoir G (C.parts t) t (lastCascade C t))

/-- For an active terminal `t`, `lastCascade C t` belongs to `C.cascade t`. -/
private theorem lastCascade_mem_cascade [DecidableEq V] {T : Finset V} {t₁ : V} {C : Config V}
    {t : V} (htI : t ∈ activeTerminals T t₁ C) : lastCascade C t ∈ C.cascade t := by
  have hne : C.cascade t ≠ [] := (Finset.mem_filter.mp htI).right
  simp only [lastCascade, dite_eq_left hne]
  exact List.getLast_mem hne

/-- For an active terminal `t`, `lastCascade C t` is a non-terminal. -/
private theorem lastCascade_not_mem_T [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {t : V} (htI : t ∈ activeTerminals T t₁ C) : lastCascade C t ∉ T := by
  have ht_er : t ∈ T.erase t₁ := (Finset.mem_filter.mp htI).left
  exact packing_not_mem_T_of_mem_erase hval.packing (Finset.mem_of_mem_erase ht_er)
    ((hval.cascades t ht_er).mem_erase _ (lastCascade_mem_cascade htI))

/-- Every cascade vertex lies in the barrier set `Y`. -/
private theorem barrierSet_covers_cascade [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) {w : V}
    (hw : IsCascadeVertex T t₁ C w) : w ∈ barrierSet G T t₁ C := by
  obtain ⟨t, ht, hwt⟩ := hw
  have hne : C.cascade t ≠ [] := List.ne_nil_of_mem hwt
  have htI : t ∈ activeTerminals T t₁ C := Finset.mem_filter.mpr ⟨ht, hne⟩
  have hcov := cascade_last_covers
    (hval.packing.connected t (Finset.mem_of_mem_erase ht)) (hval.cascades t ht) hne hwt
  have hlast : lastCascade C t = (C.cascade t).getLast hne := by
    simp only [lastCascade, dite_eq_left hne]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htI, ?_⟩)
  rw [hlast]
  exact hcov (Finset.mem_insert_self w _)

/-- Every vertex in a reservoir lies in the barrier set `Y`. -/
private theorem barrierSet_covers_reservoir [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) {u : V}
    (hu : InSomeReservoir G T t₁ C u) : u ∈ barrierSet G T t₁ C := by
  obtain ⟨t, ht, w, hw, huR⟩ := hu
  have hne : C.cascade t ≠ [] := List.ne_nil_of_mem hw
  have htI : t ∈ activeTerminals T t₁ C := Finset.mem_filter.mpr ⟨ht, hne⟩
  have hcov := cascade_reservoir_subset_last
    (hval.packing.connected t (Finset.mem_of_mem_erase ht)) (hval.cascades t ht) hne hw
  have hlast : lastCascade C t = (C.cascade t).getLast hne := by
    simp only [lastCascade, dite_eq_left hne]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htI, ?_⟩)
  rw [hlast]
  exact Finset.mem_insert_of_mem (hcov huR)

/-- Every terminal in `T⋆ = {t₁} ∪ I` lies in the barrier set `Y`. -/
private theorem barrierSet_covers_active [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) (ht₁ : t₁ ∈ T) {t : V}
    (ht : t ∈ insert t₁ (activeTerminals T t₁ C)) : t ∈ barrierSet G T t₁ C := by
  rcases Finset.mem_insert.mp ht with rfl | htI
  · exact Finset.mem_union_left _ (hval.packing.self_mem t ht₁)
  · have ht_er : t ∈ T.erase t₁ := (Finset.mem_filter.mp htI).left
    have hlast_er := (hval.cascades t ht_er).mem_erase _ (lastCascade_mem_cascade htI)
    have htR : t ∈ reservoir G (C.parts t) t (lastCascade C t) :=
      root_mem_reservoir (hval.packing.self_mem t (Finset.mem_of_mem_erase ht_er))
        (Finset.ne_of_mem_erase hlast_er)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htI, Finset.mem_insert_of_mem htR⟩)

/-- In a terminal configuration where neither Lemma B.4, Lemma B.5, nor direct `U → V_1` addition
applies, every directed edge `(a, b)` from a non-terminal `a ∉ Y` into `Y` must land on `z_t` for
some `t ∈ I`. -/
private theorem terminal_config_crossing_is_last [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    (hno_ext : ∀ ti v u, ¬ IsCascadeExtensible G T t₁ C ti v u)
    (hno_br : ∀ v u, ¬ IsBridge G T t₁ C v u)
    (hno_u1 : ∀ v ∈ unallocated T C, ∀ u ∈ C.parts t₁, ¬ G.Adj v u)
    {a b : V} (haT : a ∉ T) (haY : a ∉ barrierSet G T t₁ C) (hbY : b ∈ barrierSet G T t₁ C)
    (hab : G.Adj a b) :
    ∃ t ∈ activeTerminals T t₁ C, b = lastCascade C t := by
  have ha_not_c : ¬ IsCascadeVertex T t₁ C a := fun h => haY (barrierSet_covers_cascade hval h)
  have ha_not_r : ¬ InSomeReservoir G T t₁ C a := fun h => haY (barrierSet_covers_reservoir hval h)
  have ha_part_or_u : a ∈ unallocated T C ∨ ∃ ti ∈ T.erase t₁, a ∈ (C.parts ti).erase ti := by
    by_cases haU : a ∈ unallocated T C
    · exact Or.inl haU
    · have ha_bi : a ∈ T.biUnion C.parts := by
        by_contra hnot
        exact haU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnot⟩)
      obtain ⟨ti, htiT, hati⟩ := Finset.mem_biUnion.mp ha_bi
      have hne1 : ti ≠ t₁ := fun h => haY (Finset.mem_union_left _ (h ▸ hati))
      have hane : a ≠ ti := fun h => haT (h ▸ htiT)
      exact Or.inr ⟨ti, Finset.mem_erase.mpr ⟨hne1, htiT⟩, Finset.mem_erase.mpr ⟨hane, hati⟩⟩
  rcases Finset.mem_union.mp hbY with hb1 | hbI
  · rcases ha_part_or_u with haU | ⟨ti, hti, ha_er⟩
    · exact absurd hab (hno_u1 a haU b hb1)
    · exact absurd ⟨hti, ha_er, ha_not_c, ha_not_r, hab, Or.inl hb1⟩ (hno_ext ti a b)
  · obtain ⟨t, htI, hbt⟩ := Finset.mem_biUnion.mp hbI
    rcases Finset.mem_insert.mp hbt with hbz | hbR
    · exact ⟨t, htI, hbz⟩
    · have hb_inR : InSomeReservoir G T t₁ C b :=
        ⟨t, (Finset.mem_filter.mp htI).left, lastCascade C t, lastCascade_mem_cascade htI, hbR⟩
      rcases ha_part_or_u with haU | ⟨ti, hti, ha_er⟩
      · exact absurd ⟨haU, hb_inR, hab⟩ (hno_br a b)
      · exact absurd ⟨hti, ha_er, ha_not_c, ha_not_r, hab, Or.inr hb_inR⟩ (hno_ext ti a b)

/-- Pigeonhole step in a terminal configuration: a vertex `x ∉ Y` cannot have `|T⋆|` internally
vertex-disjoint terminal paths to `T⋆ = {t₁} ∪ I`, since each path must enter `Y` at a distinct
vertex `lastCascade C t` (`t ∈ I`). -/
private theorem terminal_config_not_mem_barrier_paths_false [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V}
    (hval : IsValidConfig G T t₁ n C) (ht₁ : t₁ ∈ T)
    (hno_ext : ∀ ti v u, ¬ IsCascadeExtensible G T t₁ C ti v u)
    (hno_br : ∀ v u, ¬ IsBridge G T t₁ C v u)
    (hno_u1 : ∀ v ∈ unallocated T C, ∀ u ∈ C.parts t₁, ¬ G.Adj v u)
    {x : V} (hxY : x ∉ barrierSet G T t₁ C)
    (P : Fin (insert t₁ (activeTerminals T t₁ C)).card → List V)
    (hP_paths : ∀ j, ∃ t ∈ insert t₁ (activeTerminals T t₁ C), IsTerminalPath G T x t (P j))
    (hP_disj : ∀ ⦃i j⦄, i ≠ j → ∀ z, z ∈ P i → z ∈ P j → z = x ∨ z ∈ T) : False := by
  let I := activeTerminals T t₁ C
  let Tstar := insert t₁ I
  have hhit : ∀ j : Fin Tstar.card, ∃ t ∈ I, lastCascade C t ∈ P j := by
    intro j
    obtain ⟨t, htTstar, _, hdip, hdrop⟩ := hP_paths j
    obtain ⟨a, b, ha_drop, hb_mem, haY, hbY, hab⟩ :=
      isDipath_exists_crossing_edge hdip hxY (barrierSet_covers_active hval ht₁ htTstar)
    obtain ⟨ti, htiI, hbeq⟩ := terminal_config_crossing_is_last hval hno_ext hno_br hno_u1
      (hdrop a ha_drop) haY hbY hab
    exact ⟨ti, htiI, hbeq ▸ hb_mem⟩
  classical
  let f : Fin Tstar.card → {t // t ∈ I} := fun j =>
    ⟨Classical.choose (hhit j), (Classical.choose_spec (hhit j)).left⟩
  have hf_mem : ∀ j, lastCascade C (f j).val ∈ P j := fun j =>
    (Classical.choose_spec (hhit j)).right
  have hfinj : Function.Injective f := by
    intro j₁ j₂ hfeq
    by_contra hne
    rcases hP_disj hne _ (hf_mem j₁) (hfeq ▸ hf_mem j₂) with hzx | hzT
    · have hzY : lastCascade C (f j₁).val ∈ barrierSet G T t₁ C :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(f j₁).val, (f j₁).property, Finset.mem_insert_self _ _⟩)
      exact hxY (hzx ▸ hzY)
    · exact lastCascade_not_mem_T hval (f j₁).property hzT
  have hcard_le : Tstar.card ≤ I.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hfinj
  have ht₁_notI : t₁ ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).left).left rfl
  have hcard_eq : Tstar.card = I.card + 1 := Finset.card_insert_of_notMem ht₁_notI
  omega

/-- In a terminal configuration, no vertex outside `Y` is locally connected to `T⋆ = {t₁} ∪ I`,
so `𝓛(T⋆) ⊆ Y \ T`. -/
private theorem terminal_config_localSet_subset [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    (ht₁ : t₁ ∈ T)
    (hno_ext : ∀ ti v u, ¬ IsCascadeExtensible G T t₁ C ti v u)
    (hno_br : ∀ v u, ¬ IsBridge G T t₁ C v u)
    (hno_u1 : ∀ v ∈ unallocated T C, ∀ u ∈ C.parts t₁, ¬ G.Adj v u) :
    localSet G T (insert t₁ (activeTerminals T t₁ C)) ⊆ barrierSet G T t₁ C \ T := by
  let Tstar := insert t₁ (activeTerminals T t₁ C)
  intro x hx
  have hx_loc : IsLocallyConnected G T Tstar x := by
    classical
    exact (Finset.mem_filter.mp hx).right
  obtain ⟨hxT, hpre | ⟨P, hP_paths, hP_disj⟩⟩ := hx_loc
  · refine Finset.mem_sdiff.mpr ⟨?_, hxT⟩
    by_contra hxY
    obtain ⟨t, htTstar, hxt⟩ := hpre
    obtain ⟨ti, htiI, hteq⟩ := terminal_config_crossing_is_last hval hno_ext hno_br hno_u1
      hxT hxY (barrierSet_covers_active hval ht₁ htTstar) hxt
    have htT : t ∈ T := by
      rcases Finset.mem_insert.mp htTstar with rfl | htI
      · exact ht₁
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp htI).left
    exact lastCascade_not_mem_T hval htiI (hteq ▸ htT)
  · refine Finset.mem_sdiff.mpr ⟨?_, hxT⟩
    by_contra hxY
    exact terminal_config_not_mem_barrier_paths_false hval ht₁ hno_ext hno_br hno_u1 hxY
      P hP_paths hP_disj

/-- The non-terminal part of the barrier set `Y` has size at most `n t₁ + ∑_{t ∈ I} n t`. -/
private theorem barrierSet_sdiff_T_card_le [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) (ht₁ : t₁ ∈ T) :
    (barrierSet G T t₁ C \ T).card ≤ n t₁ + ∑ t ∈ activeTerminals T t₁ C, n t := by
  let I := activeTerminals T t₁ C
  have hY_sub : barrierSet G T t₁ C \ T ⊆
      (C.parts t₁).erase t₁ ∪ I.biUnion (fun t => (C.parts t).erase t) := by
    intro x hx
    obtain ⟨hxY, hxT⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hxY with hx1 | hxI
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hxT (h ▸ ht₁), hx1⟩)
    · obtain ⟨t, htI, hxt⟩ := Finset.mem_biUnion.mp hxI
      have ht_er : t ∈ T.erase t₁ := (Finset.mem_filter.mp htI).left
      have hx_in : x ∈ C.parts t := by
        rcases Finset.mem_insert.mp hxt with rfl | hxR
        · exact Finset.mem_of_mem_erase
            ((hval.cascades t ht_er).mem_erase _ (lastCascade_mem_cascade htI))
        · exact reservoir_subset hxR
      have hxt_ne : x ≠ t := fun h => hxT (h ▸ Finset.mem_of_mem_erase ht_er)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, htI, Finset.mem_erase.mpr ⟨hxt_ne, hx_in⟩⟩)
  calc (barrierSet G T t₁ C \ T).card
      ≤ ((C.parts t₁).erase t₁ ∪ I.biUnion (fun t => (C.parts t).erase t)).card :=
        Finset.card_le_card hY_sub
    _ ≤ ((C.parts t₁).erase t₁).card + (I.biUnion (fun t => (C.parts t).erase t)).card :=
        Finset.card_union_le _ _
    _ ≤ ((C.parts t₁).erase t₁).card + ∑ t ∈ I, ((C.parts t).erase t).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ = n t₁ + ∑ t ∈ I, n t := by
        rw [hval.packing.card_erase t₁ ht₁]
        congr 1
        exact Finset.sum_congr rfl fun t htI =>
          hval.packing.card_erase t (Finset.mem_of_mem_erase (Finset.mem_filter.mp htI).left)

/-- Counting contradiction: a terminal configuration cannot satisfy the local connectivity
condition when `n t₁ < c t₁` and `n t ≤ c t` for all `t ∈ T`. -/
private theorem terminal_config_false [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    (hloc : SatisfiesLocalConnectivityCondition G T c) (ht₁ : t₁ ∈ T)
    (hle : ∀ t ∈ T, n t ≤ c t) (hlt : n t₁ < c t₁)
    (hno_ext : ∀ ti v u, ¬ IsCascadeExtensible G T t₁ C ti v u)
    (hno_br : ∀ v u, ¬ IsBridge G T t₁ C v u)
    (hno_u1 : ∀ v ∈ unallocated T C, ∀ u ∈ C.parts t₁, ¬ G.Adj v u) : False := by
  let I := activeTerminals T t₁ C
  let Tstar := insert t₁ I
  have hTstar_sub : Tstar ⊆ T := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htI
    · exact ht₁
    · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp htI).left
  have hsub := terminal_config_localSet_subset hval ht₁ hno_ext hno_br hno_u1
  have hcard_loc : ∑ t ∈ Tstar, c t ≤ (localSet G T Tstar).card := hloc.right Tstar hTstar_sub
  have hcard_Y : (barrierSet G T t₁ C \ T).card ≤ n t₁ + ∑ t ∈ I, n t :=
    barrierSet_sdiff_T_card_le hval ht₁
  have ht₁_notI : t₁ ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).left).left rfl
  have hsum_I : ∑ t ∈ I, n t ≤ ∑ t ∈ I, c t :=
    Finset.sum_le_sum fun t htI => hle t (Finset.mem_of_mem_erase (Finset.mem_filter.mp htI).left)
  have hsum_Tstar : ∑ t ∈ Tstar, c t = c t₁ + ∑ t ∈ I, c t := Finset.sum_insert ht₁_notI
  have hloc_le : (localSet G T Tstar).card ≤ (barrierSet G T t₁ C \ T).card :=
    Finset.card_le_card hsub
  omega

/-! ### Algorithm 7 (`GLIncremental`) and Theorem 8 -/

/-- **Algorithm 7 (`GLIncremental`)**: starting from any valid configuration `C`, repeatedly apply
Lemma B.4 (cascade extension) and Lemma B.5 (bridge shift) while increasing the rank vector `ρ`
lexicographically until either a bridge shift finishes or an edge from `U` to `V_1` appears. -/
private theorem glIncremental_from_valid [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {t₁ : V} {n : V → ℕ}
    (hloc : SatisfiesLocalConnectivityCondition G T c) (ht₁ : t₁ ∈ T)
    (hle : ∀ t ∈ T, n t ≤ c t) (hlt : n t₁ < c t₁) :
    ∀ d, ∀ C : Config V, IsValidConfig G T t₁ n C →
      (Fintype.card V + 1) ^ Fintype.card V - rankScore (rankVec G T t₁ C) ≤ d →
      ∃ S' : V → Finset V, IsConnectedPacking G T S' (Function.update n t₁ (n t₁ + 1)) := by
  intro d
  induction d with
  | zero =>
    intro C _ hle0
    have hbound : ∀ i, rankVec G T t₁ C i ≤ Fintype.card V := fun i =>
      (rankVec_apply G T t₁ C i).symm ▸ rankReservoirCard_le_card G T t₁ C (i.val + 1)
    have hscore_lt : rankScore (rankVec G T t₁ C) < (Fintype.card V + 1) ^ Fintype.card V :=
      rankScore_lt hbound
    omega
  | succ m ih =>
    intro C hval hd
    have hbound : ∀ i, rankVec G T t₁ C i ≤ Fintype.card V := fun i =>
      (rankVec_apply G T t₁ C i).symm ▸ rankReservoirCard_le_card G T t₁ C (i.val + 1)
    have hscore_lt : rankScore (rankVec G T t₁ C) < (Fintype.card V + 1) ^ Fintype.card V :=
      rankScore_lt hbound
    by_cases hex_ext : ∃ ti v u, IsCascadeExtensible G T t₁ C ti v u
    · obtain ⟨ti, v, u, hext⟩ := hex_ext
      obtain ⟨C', hval', hlex⟩ := lemma_B_4 hval hext
      have hlt_score : rankScore (rankVec G T t₁ C) < rankScore (rankVec G T t₁ C') :=
        rankScore_lt_of_rankVecLexLt hbound hlex
      exact ih C' hval' (by omega)
    · by_cases hex_br : ∃ v u, IsBridge G T t₁ C v u
      · rcases lemma_B_5 ht₁ hval hex_br with hdone | ⟨C', hval', hlex⟩
        · exact hdone
        · have hlt_score : rankScore (rankVec G T t₁ C) < rankScore (rankVec G T t₁ C') :=
            rankScore_lt_of_rankVecLexLt hbound hlex
          exact ih C' hval' (by omega)
      · by_cases hex_u1 : ∃ v ∈ unallocated T C, ∃ u ∈ C.parts t₁, G.Adj v u
        · obtain ⟨v, hvU, u, hu1, hvu⟩ := hex_u1
          exact ⟨_, packing_insert_unallocated hval.packing ht₁ hvU hu1 hvu⟩
        · push Not at hex_ext hex_br hex_u1
          exact False.elim (terminal_config_false hval hloc ht₁ hle hlt hex_ext hex_br hex_u1)

/-- **Theorem 8** (Incremental Győri–Lovász step under local connectivity, Appendix B). -/
theorem LocalConnectivity.theorem_8 : Theorem8Statement := by
  intro V _ _ G T c t₁ n S hloc ht₁ hle hlt hpack
  exact glIncremental_from_valid hloc ht₁ hle hlt
    ((Fintype.card V + 1) ^ Fintype.card V) ⟨S, fun _ => []⟩ (isValidConfig_init hpack)
    (Nat.sub_le _ _)

/-! ### Theorem 7 from Theorem 8 -/

/-- Starting from `V_t = {t}`, repeated applications of Theorem 8 build a connected packing whose
non-terminal sizes match the prescribed capacities `c`. -/
private theorem exists_full_packing [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} (hloc : SatisfiesLocalConnectivityCondition G T c) :
    ∀ d, ∀ (n : V → ℕ) (S : V → Finset V),
      (∀ t ∈ T, n t ≤ c t) → ∑ t ∈ T, (c t - n t) = d → IsConnectedPacking G T S n →
      ∃ S' : V → Finset V, IsConnectedPacking G T S' c := by
  intro d
  induction d with
  | zero =>
    intro n S hle hsum hpack
    have heq : ∀ t ∈ T, n t = c t := by
      intro t ht
      have h0 : c t - n t = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum) t ht
      have := hle t ht
      omega
    exact ⟨S, hpack.disjoint, hpack.self_mem, hpack.connected,
      fun t ht => (hpack.card_erase t ht).trans (heq t ht)⟩
  | succ m ih =>
    intro n S hle hsum hpack
    have hex : ∃ t₁ ∈ T, n t₁ < c t₁ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ t ∈ T, (c t - n t) = 0 :=
        Finset.sum_eq_zero fun t ht => Nat.sub_eq_zero_of_le (hall t ht)
      omega
    obtain ⟨t₁, ht₁, hlt⟩ := hex
    obtain ⟨S', hpack'⟩ := LocalConnectivity.theorem_8 V G T c t₁ n S hloc ht₁ hle hlt hpack
    have hle' : ∀ t ∈ T, Function.update n t₁ (n t₁ + 1) t ≤ c t := by
      intro t ht
      by_cases h : t = t₁
      · subst h
        rw [Function.update_self]
        exact hlt
      · rw [Function.update_of_ne h]
        exact hle t ht
    have hsum' : ∑ t ∈ T, (c t - Function.update n t₁ (n t₁ + 1) t) = m := by
      have hsplit1 : ∑ t ∈ T, (c t - n t) = (c t₁ - n t₁) + ∑ t ∈ T.erase t₁, (c t - n t) :=
        (Finset.add_sum_erase T _ ht₁).symm
      have hsplit2 : ∑ t ∈ T, (c t - Function.update n t₁ (n t₁ + 1) t) =
          (c t₁ - (n t₁ + 1)) + ∑ t ∈ T.erase t₁, (c t - n t) := by
        rw [← Finset.add_sum_erase T _ ht₁, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      omega
    exact ih (Function.update n t₁ (n t₁ + 1)) S' hle' hsum' hpack'

/-- A connected packing with capacities summing to `|V \ T|` covers the entire vertex set `V`. -/
private theorem packing_biUnion_eq_univ [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {S : V → Finset V} (hcap : ∑ t ∈ T, c t = (Finset.univ \ T).card)
    (hpack : IsConnectedPacking G T S c) : T.biUnion S = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_biUnion (fun t ht t' ht' hne => hpack.disjoint t ht t' ht' hne)]
  have hterm : ∀ t ∈ T, (S t).card = c t + 1 := by
    intro t ht
    have h := Finset.card_erase_add_one (hpack.self_mem t ht)
    rw [hpack.card_erase t ht] at h
    exact h.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, hcap, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
    Finset.card_univ]
  have hle : T.card ≤ Fintype.card V := Finset.card_le_univ T
  omega

/-- Converting a full connected packing covering all of `V` into a connected partition with part
sizes `c`. -/
private theorem isConnectedPartition_of_full_packing [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {c : V → ℕ} {S : V → Finset V} (hpack : IsConnectedPacking G T S c)
    (hunion : T.biUnion S = Finset.univ) :
    ∃ part : V → V, IsConnectedPartition G T part ∧
      ∀ t ∈ T, ((partOf part t).erase t).card = c t := by
  have hcov : ∀ v : V, ∃ t ∈ T, v ∈ S t := fun v =>
    Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ v)
  classical
  let part : V → V := fun v => Classical.choose (hcov v)
  have hpart_T : ∀ v, part v ∈ T := fun v => (Classical.choose_spec (hcov v)).left
  have hpart_S : ∀ v, v ∈ S (part v) := fun v => (Classical.choose_spec (hcov v)).right
  have hpart_iff : ∀ t ∈ T, ∀ v, part v = t ↔ v ∈ S t := fun t ht v =>
    ⟨fun h => h ▸ hpart_S v, fun hv => by
      by_contra hne
      exact Finset.disjoint_left.mp (hpack.disjoint (part v) (hpart_T v) t ht hne) (hpart_S v) hv⟩
  refine ⟨part, ⟨hpart_T, fun t ht => (hpart_iff t ht t).mpr (hpack.self_mem t ht), ?_⟩, ?_⟩
  · intro t ht
    have hset : {v | part v = t} = (S t : Set V) := by
      ext v
      exact hpart_iff t ht v
    rw [hset]
    exact hpack.connected t ht
  · intro t ht
    have hfin : partOf part t = S t := by
      ext v
      simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpart_iff t ht v
    rw [hfin]
    exact hpack.card_erase t ht

/-- **Theorem 7** (The Győri–Lovász theorem under local connectivity, Appendices A and B). -/
theorem LocalConnectivity.theorem_7 : Theorem7Statement := by
  intro V _ _ G T c hcap hloc
  have hpack0 : IsConnectedPacking G T (fun t => {t}) (fun _ => 0) :=
    ⟨fun _ _ _ _ hne => Finset.disjoint_singleton.mpr hne,
      fun t _ => Finset.mem_singleton_self t,
      fun t _ => by simpa only [Finset.coe_singleton] using isConnectedTo_singleton G t,
      fun _ _ => by simp only [Finset.erase_singleton, Finset.card_empty]⟩
  obtain ⟨S, hpack⟩ := exists_full_packing hloc (∑ t ∈ T, c t) (fun _ => 0) (fun t => {t})
    (fun _ _ => Nat.zero_le _) (by simp only [Nat.sub_zero]) hpack0
  exact isConnectedPartition_of_full_packing hpack (packing_biUnion_eq_univ hcap hpack)

/-! ### Non-vacuity witnesses -/

/-- A concrete 4-vertex witness digraph whose non-terminals `2, 3` both have edges to both
terminals `0, 1`, satisfying the local connectivity condition with unit capacities. -/
private def nonvacGraph : Digraph (Fin 4) :=
  ⟨fun u v => (u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1)⟩

/-- `nonvacGraph` satisfies the local connectivity condition for `T = {0, 1}` and `c ≡ 1`. -/
private theorem nonvacGraph_localConn :
    SatisfiesLocalConnectivityCondition nonvacGraph ({0, 1} : Finset (Fin 4)) (fun _ => 1) := by
  refine ⟨by decide, fun T' hT' => ?_⟩
  by_cases hne : T'.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have ht₀_cases : t₀ = 0 ∨ t₀ = 1 := by
      have := hT' ht₀
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hsub : ({2, 3} : Finset (Fin 4)) ⊆ localSet nonvacGraph {0, 1} T' := by
      intro x hx
      classical
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide,
          Or.inl ⟨t₀, ht₀, Or.inl rfl, ht₀_cases⟩⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide,
          Or.inl ⟨t₀, ht₀, Or.inr rfl, ht₀_cases⟩⟩
    have hle_sum : ∑ t ∈ T', (1 : ℕ) ≤ 2 := by
      calc ∑ t ∈ T', (1 : ℕ) ≤ ∑ t ∈ ({0, 1} : Finset (Fin 4)), (1 : ℕ) :=
            Finset.sum_le_sum_of_subset hT'
        _ = 2 := by decide
    have h2_le : 2 ≤ (localSet nonvacGraph {0, 1} T').card :=
      le_trans (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card) (Finset.card_le_card hsub)
    exact le_trans hle_sum h2_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _

/-- Non-vacuity witness for Theorem 7: on a 4-vertex digraph with 2 terminals and 2 non-terminals
each adjacent to both terminals, all hypotheses of Theorem 7 hold. -/
theorem theorem_7_nonvacuous :
    ∃ (G : Digraph (Fin 4)) (T : Finset (Fin 4)) (c : Fin 4 → ℕ),
      T.card = 2 ∧
      ∑ t ∈ T, c t = (Finset.univ \ T).card ∧
      SatisfiesLocalConnectivityCondition G T c :=
  ⟨nonvacGraph, {0, 1}, fun _ => 1, by decide, by decide, nonvacGraph_localConn⟩

/-- Non-vacuity witness for Theorem 8: on the 4-vertex digraph above, starting from a partial
packing with `V_0 = {0}` and `V_1 = {1, 3}`, all hypotheses of Theorem 8 hold. -/
theorem theorem_8_nonvacuous :
    ∃ (G : Digraph (Fin 4)) (T : Finset (Fin 4)) (c : Fin 4 → ℕ)
      (t₁ : Fin 4) (n : Fin 4 → ℕ) (S : Fin 4 → Finset (Fin 4)),
      SatisfiesLocalConnectivityCondition G T c ∧ t₁ ∈ T ∧ (∀ t ∈ T, n t ≤ c t) ∧ n t₁ < c t₁ ∧
      IsConnectedPacking G T S n := by
  let n : Fin 4 → ℕ := fun t => if t = 0 then 0 else 1
  let S : Fin 4 → Finset (Fin 4) := fun t => if t = 0 then {0} else {1, 3}
  refine ⟨nonvacGraph, {0, 1}, fun _ => 1, 0, n, S, nonvacGraph_localConn, by decide, ?_,
    by decide, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · decide
    · rw [Finset.mem_singleton.mp ht']
      decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht t' ht' hne
      rcases Finset.mem_insert.mp ht with rfl | ht1 <;>
        rcases Finset.mem_insert.mp ht' with rfl | ht'1
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp ht'1]
        decide
      · rw [Finset.mem_singleton.mp ht1]
        decide
      · rw [Finset.mem_singleton.mp ht1, Finset.mem_singleton.mp ht'1] at hne
        exact absurd rfl hne
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht1
      · decide
      · rw [Finset.mem_singleton.mp ht1]
        decide
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht1
      · simpa only [S, ↓reduceIte, Finset.coe_singleton] using
          isConnectedTo_singleton nonvacGraph (0 : Fin 4)
      · rw [Finset.mem_singleton.mp ht1]
        have hconn1 : IsConnectedTo nonvacGraph (({1} : Finset (Fin 4)) : Set (Fin 4)) 1 := by
          simpa only [Finset.coe_singleton] using isConnectedTo_singleton nonvacGraph (1 : Fin 4)
        have h31 : nonvacGraph.Adj 3 1 := ⟨Or.inr rfl, Or.inr rfl⟩
        have hS1 : S 1 = insert (3 : Fin 4) {1} := by decide
        rw [hS1]
        exact isConnectedTo_insert hconn1 (Finset.mem_singleton_self 1) h31
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht1
      · decide
      · rw [Finset.mem_singleton.mp ht1]
        decide

end Papers.arxiv_2608_30945

end
