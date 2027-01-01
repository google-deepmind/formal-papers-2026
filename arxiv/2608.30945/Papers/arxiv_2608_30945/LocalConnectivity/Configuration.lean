/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Main
import Papers.arxiv_2608_30945.LocalConnectivity.Paths

/-!
# Reservoirs, cascades, configurations, ranks, and bridges (Appendix B)

Formalizes Definitions B.1 and B.2 and Lemma B.3 of Appendix B ("The Győri–Lovász theorem under
local connectivity"):

* `reservoir` and `IsCascade` (Definition B.1): the reservoir `R(v)` of a non-terminal `v ∈ V_i`
  and cascades `w_1, …, w_m` with `w_{j+1} ∉ R(w_j)`.
* `lemma_B_3` (Lemma B.3, reservoir monotonicity): if `x, y ∈ V_i \ {t_i}` are distinct and
  `y ∉ R(x)`, then `R(x) ∪ {x} ⊆ R(y)`, together with monotonicity along a cascade.
* `Config`, `HasRankAtMost`, `HasRank`, `IsValidConfig`, `rankReservoirCard` (`ρ_r`), `rankVec`
  (`ρ = (ρ_1, …, ρ_n)`), `RankVecLexLt`, `IsBridge`, and `IsBridgeOfRank` (Definition B.2).
* Base-`(|V| + 1)` encoding `rankScore` showing that lexicographically increasing `ρ` terminates.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset LocalConnectivity

variable {V : Type*}

/-! ### Definition B.1: Reservoir and cascade -/

open Classical in
/-- The reservoir `R(v)` of a vertex `v` in a part `A` with terminal `t` (Definition B.1): the set
of vertices in `A` that can reach `t` via a directed path in `G[A \ {v}]`. -/
noncomputable def reservoir [DecidableEq V] (G : Digraph V) (A : Finset V) (t v : V) : Finset V :=
  A.filter fun x => ∃ p, G.IsDipath x t p ∧ ∀ z ∈ p, z ∈ A.erase v

/-- Membership characterization of the reservoir `R(v)`. -/
theorem mem_reservoir_iff [DecidableEq V] {G : Digraph V} {A : Finset V} {t v x : V} :
    x ∈ reservoir G A t v ↔ x ∈ A ∧ ∃ p, G.IsDipath x t p ∧ ∀ z ∈ p, z ∈ A.erase v := by
  classical
  simp only [reservoir, Finset.mem_filter]

/-- The reservoir `R(v)` is contained in `A \ {v}`. -/
theorem reservoir_subset_erase [DecidableEq V] {G : Digraph V} {A : Finset V} {t v : V} :
    reservoir G A t v ⊆ A.erase v := by
  intro x hx
  obtain ⟨_, p, hp, hpA⟩ := mem_reservoir_iff.mp hx
  exact hpA x (isDipath_head_mem hp)

/-- The reservoir `R(v)` is a subset of `A`. -/
theorem reservoir_subset [DecidableEq V] {G : Digraph V} {A : Finset V} {t v : V} :
    reservoir G A t v ⊆ A :=
  reservoir_subset_erase.trans (Finset.erase_subset v A)

/-- A vertex does not belong to its own reservoir. -/
theorem not_mem_reservoir_self [DecidableEq V] {G : Digraph V} {A : Finset V} {t v : V} :
    v ∉ reservoir G A t v :=
  fun hv => (Finset.mem_erase.mp (reservoir_subset_erase hv)).left rfl

/-- The root terminal `t` belongs to `R(v)` whenever `t ∈ A` and `v ≠ t`. -/
theorem root_mem_reservoir [DecidableEq V] {G : Digraph V} {A : Finset V} {t v : V}
    (ht : t ∈ A) (hvt : v ≠ t) : t ∈ reservoir G A t v := by
  refine mem_reservoir_iff.mpr ⟨ht, [t], isDipath_singleton G t, fun z hz => ?_⟩
  rw [List.mem_singleton.mp hz]
  exact Finset.mem_erase.mpr ⟨hvt.symm, ht⟩

/-- Every vertex on a dipath to `t` inside `A \ {v}` belongs to `R(v)`. -/
theorem mem_reservoir_of_dipath [DecidableEq V] {G : Digraph V} {A : Finset V} {t v s z : V}
    {p : List V} (hp : G.IsDipath s t p) (hpA : ∀ y ∈ p, y ∈ A.erase v) (hz : z ∈ p) :
    z ∈ reservoir G A t v := by
  obtain ⟨q, hq, hqsub, _, _, _⟩ := isDipath_suffix hp hz
  exact mem_reservoir_iff.mpr ⟨Finset.mem_of_mem_erase (hpA z hz),
    q, hq, fun y hy => hpA y (hqsub y hy)⟩

/-- The induced subgraph `G[R(v)]` is connected to `t`. -/
theorem reservoir_isConnectedTo [DecidableEq V] {G : Digraph V} {A : Finset V} {t v : V} :
    IsConnectedTo G ((reservoir G A t v : Finset V) : Set V) t := by
  intro x hx
  obtain ⟨_, p, hp, hpA⟩ := mem_reservoir_iff.mp (Finset.mem_coe.mp hx)
  exact ⟨p, hp, fun y hy => Finset.mem_coe.mpr (mem_reservoir_of_dipath hp hpA hy)⟩

/-- Any vertex `x ∈ A \ {v}` with a directed edge into `R(v)` also lies in `R(v)`. -/
theorem mem_reservoir_of_adj [DecidableEq V] {G : Digraph V} {A : Finset V} {t v x u : V}
    (hx : x ∈ A.erase v) (hu : u ∈ reservoir G A t v) (hxu : G.Adj x u) :
    x ∈ reservoir G A t v := by
  obtain ⟨_, p, hp, hpA⟩ := mem_reservoir_iff.mp hu
  have hS : ∀ y ∈ p, y ∈ ((A.erase v : Finset V) : Set V) := fun y hy =>
    Finset.mem_coe.mpr (hpA y hy)
  obtain ⟨q, hq, hqS⟩ := exists_dipath_cons (Finset.mem_coe.mpr hx) hxu hp hS
  exact mem_reservoir_iff.mpr ⟨Finset.mem_of_mem_erase hx, q, hq, fun y hy => hqS y hy⟩

/-- Every dipath in `G[A]` from `v` to `t` lies inside `{v} ∪ R(v)`. -/
theorem dipath_from_root_subset_insert_reservoir [DecidableEq V] {G : Digraph V} {A : Finset V}
    {t v : V} {p : List V} (hp : G.IsDipath v t p) (hpA : ∀ y ∈ p, y ∈ A) :
    ∀ z ∈ p, z ∈ insert v (reservoir G A t v) := by
  intro z hz
  by_cases hzv : z = v
  · rw [hzv]
    exact Finset.mem_insert_self v _
  · refine Finset.mem_insert_of_mem (mem_reservoir_iff.mpr ⟨hpA z hz, ?_⟩)
    obtain ⟨q, hq, hqsub, hno, _, _⟩ := isDipath_suffix hp hz
    refine ⟨q, hq, fun y hy => Finset.mem_erase.mpr ⟨?_, hpA y (hqsub y hy)⟩⟩
    intro hyv
    exact hno hzv (hyv ▸ hy)

/-- If `p₁ ++ [v]` is a dipath inside `A` from `z ∉ R(v)` to `v` with `v ∉ p₁`, then no vertex
`y ∈ p₁` belongs to `R(v)`. -/
private theorem not_mem_reservoir_of_prefix [DecidableEq V] {G : Digraph V} {A : Finset V}
    {t v z y : V} {p₁ : List V} (hzA : z ∈ A) (hzR : z ∉ reservoir G A t v)
    (hpref : G.IsDipath z v (p₁ ++ [v])) (hprefA : ∀ w ∈ p₁ ++ [v], w ∈ A)
    (hvnot : v ∉ p₁) (hy₁ : y ∈ p₁) : y ∉ reservoir G A t v := by
  intro hyR
  obtain ⟨_, q, hq, hqA⟩ := mem_reservoir_iff.mp hyR
  obtain ⟨q₁, q₂, hqeq, hr, hq₂, hqdisj⟩ := isDipath_split hpref (List.mem_append_left _ hy₁)
  have hvq₂ : v ∈ y :: q₂ := isDipath_last_mem hq₂
  have hyne : y ≠ v := fun heq => hvnot (heq ▸ hy₁)
  have hrA : ∀ w ∈ q₁ ++ [y], w ∈ ((A.erase v : Finset V) : Set V) := by
    intro w hw
    have hwne : w ≠ v := by
      rcases List.mem_append.mp hw with hw₁ | hw₂
      · exact fun hweq => hqdisj w hw₁ (hweq ▸ hvq₂)
      · exact (List.mem_singleton.mp hw₂) ▸ hyne
    have hwpref : w ∈ p₁ ++ [v] := by
      rw [hqeq]
      rcases List.mem_append.mp hw with hw₁ | hw₂
      · exact List.mem_append_left _ hw₁
      · rw [List.mem_singleton.mp hw₂]
        exact List.mem_append_right _ List.mem_cons_self
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwne, hprefA w hwpref⟩)
  have hqS : ∀ w ∈ q, w ∈ ((A.erase v : Finset V) : Set V) :=
    fun w hw => Finset.mem_coe.mpr (hqA w hw)
  obtain ⟨s, hs, hsS⟩ := exists_dipath_trans hr hrA hq hqS
  exact hzR (mem_reservoir_iff.mpr ⟨hzA, s, hs, fun w hw => hsS w hw⟩)

/-- If `G[A]` is connected to `t` and `v ∈ A \ {t}`, then `G[A \ R(v)]` is connected to `v`. -/
theorem complement_reservoir_isConnectedTo [DecidableEq V] {G : Digraph V} {A : Finset V}
    {t v : V} (hconn : IsConnectedTo G (A : Set V) t) (hv : v ∈ A.erase t) :
    IsConnectedTo G ((A \ reservoir G A t v : Finset V) : Set V) v := by
  intro z hz
  have hzA : z ∈ A := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).left
  have hzR : z ∉ reservoir G A t v := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).right
  obtain ⟨p, hp, hpA⟩ := hconn z hzA
  have hvmem : v ∈ p := by
    by_contra hvnot
    exact hzR (mem_reservoir_iff.mpr ⟨hzA, p, hp, fun y hy =>
      Finset.mem_erase.mpr ⟨fun hyv => hvnot (hyv ▸ hy), hpA y hy⟩⟩)
  obtain ⟨p₁, p₂, rfl, hpref, _, hdisj⟩ := isDipath_split hp hvmem
  have hprefA : ∀ w ∈ p₁ ++ [v], w ∈ A := fun w hw => by
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · exact hpA w (List.mem_append_left _ hw₁)
    · rw [List.mem_singleton.mp hw₂]
      exact Finset.mem_of_mem_erase hv
  refine ⟨p₁ ++ [v], hpref, fun y hy =>
    Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hprefA y hy, ?_⟩)⟩
  rcases List.mem_append.mp hy with hy₁ | hy₂
  · exact not_mem_reservoir_of_prefix hzA hzR hpref hprefA
      (fun h => hdisj v h List.mem_cons_self) hy₁
  · rw [List.mem_singleton.mp hy₂]
    exact not_mem_reservoir_self

/-- A cascade in `G[A]` with terminal `t` (Definition B.1): a duplicate-free sequence of vertices
in `A \ {t}` such that each vertex lies outside the reservoir of its predecessor. -/
structure IsCascade [DecidableEq V] (G : Digraph V) (A : Finset V) (t : V) (L : List V) : Prop where
  /-- The vertices of the cascade are distinct. -/
  nodup : L.Nodup
  /-- Every cascade vertex lies in `A \ {t}`. -/
  mem_erase : ∀ w ∈ L, w ∈ A.erase t
  /-- Each vertex lies outside the reservoir of the preceding cascade vertex. -/
  step : L.IsChain fun a b => b ∉ reservoir G A t a

/-- The empty list is a valid cascade. -/
theorem isCascade_nil [DecidableEq V] (G : Digraph V) (A : Finset V) (t : V) :
    IsCascade G A t [] :=
  ⟨List.nodup_nil, fun _ h => absurd h (List.not_mem_nil), List.isChain_nil⟩

/-! ### Lemma B.3: Reservoir monotonicity -/

/-- **Lemma B.3** (Reservoir monotonicity). Let `G[A]` be connected to `t` and let `x, y ∈ A \ {t}`
be distinct. If `y ∉ R(x)`, then `R(x) ∪ {x} ⊆ R(y)`. -/
theorem lemma_B_3 [DecidableEq V] {G : Digraph V} {A : Finset V} {t x y : V}
    (hconn : IsConnectedTo G (A : Set V) t)
    (hx : x ∈ A.erase t) (hy : y ∈ A.erase t) (hxy : x ≠ y)
    (hyx : y ∉ reservoir G A t x) :
    insert x (reservoir G A t x) ⊆ reservoir G A t y := by
  intro z hz
  rcases Finset.mem_insert.mp hz with hzx | hzR
  · rw [hzx]
    have hxA : x ∈ A := Finset.mem_of_mem_erase hx
    obtain ⟨p, hp, hpA⟩ := hconn x hxA
    refine mem_reservoir_iff.mpr ⟨hxA, p, hp, fun u hu => Finset.mem_erase.mpr ⟨?_, hpA u hu⟩⟩
    intro huy
    subst huy
    obtain ⟨q, hq, hqsub, hnox, _, _⟩ := isDipath_suffix hp hu
    refine hyx (mem_reservoir_iff.mpr ⟨Finset.mem_of_mem_erase hy, q, hq, fun w hw =>
      Finset.mem_erase.mpr ⟨?_, hpA w (hqsub w hw)⟩⟩)
    intro hwx
    exact hnox hxy.symm (hwx ▸ hw)
  · obtain ⟨hzA, p, hp, hpA⟩ := mem_reservoir_iff.mp hzR
    refine mem_reservoir_iff.mpr ⟨hzA, p, hp, fun u hu => Finset.mem_erase.mpr ⟨?_,
      Finset.mem_of_mem_erase (hpA u hu)⟩⟩
    intro huy
    subst huy
    exact hyx (mem_reservoir_of_dipath hp hpA hu)

/-- Along a cascade, earlier vertices and their reservoirs lie inside later reservoirs. -/
theorem cascade_reservoir_mono [DecidableEq V] {G : Digraph V} {A : Finset V} {t : V}
    {L : List V} (hconn : IsConnectedTo G (A : Set V) t) (hc : IsCascade G A t L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j →
      insert L[i] (reservoir G A t L[i]) ⊆ reservoir G A t L[j] := by
  intro i j hi hj hij
  have hstep : ∀ k (hk : k + 1 < L.length),
      insert L[k] (reservoir G A t L[k]) ⊆ reservoir G A t L[k + 1] := by
    intro k hk
    have hk' : k < L.length := Nat.lt_of_succ_lt hk
    have hne : L[k] ≠ L[k + 1] := by
      intro heq
      have := List.nodup_iff_injective_getElem.mp hc.nodup
        (a₁ := ⟨k, hk'⟩) (a₂ := ⟨k + 1, hk⟩) heq
      simp only [Fin.mk.injEq] at this
      omega
    have hnot : L[k + 1] ∉ reservoir G A t L[k] :=
      List.isChain_iff_getElem.mp hc.step k hk
    exact lemma_B_3 hconn (hc.mem_erase _ (List.getElem_mem hk'))
      (hc.mem_erase _ (List.getElem_mem hk)) hne hnot
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him
      exact hstep i hj
    · have him' : i < m := by omega
      have hm : m < L.length := Nat.lt_of_succ_lt hj
      exact (ih hm him' hstep).trans ((Finset.subset_insert _ _).trans (hstep m hj))

/-- In a nonempty cascade, every cascade vertex and its reservoir lie inside `R(z) ∪ {z}` where `z`
is the last vertex of the cascade. -/
theorem cascade_last_covers [DecidableEq V] {G : Digraph V} {A : Finset V} {t : V}
    {L : List V} (hconn : IsConnectedTo G (A : Set V) t) (hc : IsCascade G A t L)
    (hne : L ≠ []) {w : V} (hw : w ∈ L) :
    insert w (reservoir G A t w) ⊆ insert (L.getLast hne) (reservoir G A t (L.getLast hne)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hlast_idx : L.length - 1 < L.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast_eq : L.getLast hne = L[L.length - 1] := List.getLast_eq_getElem hne
  rw [hlast_eq]
  by_cases heq : i = L.length - 1
  · subst heq
    exact Finset.Subset.rfl
  · have hlt : i < L.length - 1 := by omega
    exact (cascade_reservoir_mono hconn hc hi hlast_idx hlt).trans (Finset.subset_insert _ _)

/-- In a nonempty cascade, the reservoir of every cascade vertex is contained in the reservoir of
the last vertex. -/
theorem cascade_reservoir_subset_last [DecidableEq V] {G : Digraph V} {A : Finset V} {t : V}
    {L : List V} (hconn : IsConnectedTo G (A : Set V) t) (hc : IsCascade G A t L)
    (hne : L ≠ []) {w : V} (hw : w ∈ L) :
    reservoir G A t w ⊆ reservoir G A t (L.getLast hne) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hlast_idx : L.length - 1 < L.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  rw [List.getLast_eq_getElem hne]
  by_cases heq : i = L.length - 1
  · subst heq
    exact Finset.Subset.rfl
  · exact (Finset.subset_insert _ _).trans
      (cascade_reservoir_mono hconn hc hi hlast_idx (by omega))

/-! ### Definition B.2: Configuration, rank, and bridges -/

/-- A configuration (Definition B.2): a choice of vertex sets `V_t` for each terminal `t ∈ T` and a
cascade `cascade t` in each `G[V_t]` (`t ∈ T \ {t₁}`). Validity conditions are kept separately in
`IsValidConfig`. -/
structure Config (V : Type*) where
  /-- The vertex set `V_t` assigned to terminal `t`. -/
  parts : V → Finset V
  /-- The cascade in `G[V_t]` for `t ∈ T \ {t₁}`. -/
  cascade : V → List V

/-- The unallocated vertex set `U = V \ ⋃_{t ∈ T} V_t` of a configuration. -/
@[expose] def unallocated [Fintype V] [DecidableEq V] (T : Finset V) (C : Config V) : Finset V :=
  Finset.univ \ T.biUnion C.parts

/-- `w` is a cascade vertex of `C` (Definition B.2). -/
@[expose] def IsCascadeVertex [DecidableEq V] (T : Finset V) (t₁ : V) (C : Config V)
    (w : V) : Prop :=
  ∃ t ∈ T.erase t₁, w ∈ C.cascade t

/-- `u` belongs to the reservoir `R(w)` of some cascade vertex `w` of `C`. -/
@[expose] def InSomeReservoir [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (u : V) : Prop :=
  ∃ t ∈ T.erase t₁, ∃ w ∈ C.cascade t, u ∈ reservoir G (C.parts t) t w

/-- Recursive predicate expressing that cascade vertex `w` has rank at most `r` in configuration `C`
(Definition B.2): rank `1` means `w` has a directed edge into `V_1`, and rank `≤ r + 2` means
either rank `≤ r + 1` or `w` has a directed edge into `R(w')` for a cascade vertex `w'` in another
part `V_j` (`j ≠ i`) of rank `≤ r + 1`. -/
noncomputable def HasRankAtMost [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) : ℕ → V → Prop
  | 0, _ => False
  | 1, w => (∃ t ∈ T.erase t₁, w ∈ C.cascade t) ∧ ∃ u ∈ C.parts t₁, G.Adj w u
  | r + 2, w => HasRankAtMost G T t₁ C (r + 1) w ∨
      ∃ t ∈ T.erase t₁, w ∈ C.cascade t ∧
        ∃ t' ∈ T.erase t₁, t' ≠ t ∧
          ∃ w' ∈ C.cascade t', HasRankAtMost G T t₁ C (r + 1) w' ∧
            ∃ u ∈ reservoir G (C.parts t') t' w', G.Adj w u

/-- No vertex has rank at most `0`. -/
theorem hasRankAtMost_zero [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (w : V) : HasRankAtMost G T t₁ C 0 w ↔ False := by
  rfl

/-- Unfolding lemma for rank at most `1`. -/
theorem hasRankAtMost_one [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (w : V) :
    HasRankAtMost G T t₁ C 1 w ↔
      (∃ t ∈ T.erase t₁, w ∈ C.cascade t) ∧ ∃ u ∈ C.parts t₁, G.Adj w u := by
  rfl

/-- Unfolding lemma for rank at most `r + 2`. -/
theorem hasRankAtMost_succ_succ [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (r : ℕ) (w : V) :
    HasRankAtMost G T t₁ C (r + 2) w ↔
      HasRankAtMost G T t₁ C (r + 1) w ∨
        ∃ t ∈ T.erase t₁, w ∈ C.cascade t ∧
          ∃ t' ∈ T.erase t₁, t' ≠ t ∧
            ∃ w' ∈ C.cascade t', HasRankAtMost G T t₁ C (r + 1) w' ∧
              ∃ u ∈ reservoir G (C.parts t') t' w', G.Adj w u := by
  rfl

/-- `HasRankAtMost` is monotone in the rank bound. -/
theorem hasRankAtMost_mono [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {r₁ r₂ : ℕ} {w : V} (hle : r₁ ≤ r₂)
    (h : HasRankAtMost G T t₁ C r₁ w) : HasRankAtMost G T t₁ C r₂ w := by
  induction r₂ with
  | zero =>
    have h0 : r₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst h0
    exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h
    · cases m with
      | zero =>
        have h0 : r₁ = 0 := by omega
        subst h0
        exact False.elim h
      | succ m' =>
        exact Or.inl (ih (Nat.le_of_lt_succ hlt))

/-- Any vertex with rank at most `r` is a cascade vertex. -/
theorem hasRankAtMost_isCascadeVertex [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {r : ℕ} {w : V} (h : HasRankAtMost G T t₁ C r w) :
    IsCascadeVertex T t₁ C w := by
  induction r with
  | zero => exact False.elim h
  | succ m ih =>
    cases m with
    | zero => exact h.left
    | succ m' =>
      rcases h with h1 | ⟨t, ht, hw, _⟩
      · exact ih h1
      · exact ⟨t, ht, hw⟩

/-- The cascade vertex `w` has exact rank `r ≥ 1` in configuration `C` (Definition B.2). -/
structure HasRank [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (w : V) (r : ℕ) : Prop where
  /-- Ranks are positive integers. -/
  pos : 0 < r
  /-- `w` has rank at most `r`. -/
  le : HasRankAtMost G T t₁ C r w
  /-- `w` does not have rank at most `r - 1`. -/
  not_lt : ¬ HasRankAtMost G T t₁ C (r - 1) w

/-- The exact rank of a cascade vertex is unique. -/
theorem HasRank.unique [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {w : V} {r₁ r₂ : ℕ}
    (h₁ : HasRank G T t₁ C w r₁) (h₂ : HasRank G T t₁ C w r₂) : r₁ = r₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.not_lt (hasRankAtMost_mono (Nat.le_sub_one_of_lt hlt) h₁.le)
  · exact h₁.not_lt (hasRankAtMost_mono (Nat.le_sub_one_of_lt hgt) h₂.le)

/-- Every vertex with rank at most `r` has an exact rank `r' ≤ r`. -/
theorem exists_hasRank_of_hasRankAtMost [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {r : ℕ} {w : V} (h : HasRankAtMost G T t₁ C r w) :
    ∃ r' ≤ r, HasRank G T t₁ C w r' := by
  classical
  have hex : ∃ s, HasRankAtMost G T t₁ C s w := ⟨r, h⟩
  let r' := Nat.find hex
  have hr' : HasRankAtMost G T t₁ C r' w := Nat.find_spec hex
  have hr'_le : r' ≤ r := Nat.find_min' hex h
  have hr'_pos : 0 < r' := by
    by_contra h0
    have heq : r' = 0 := by omega
    rw [heq] at hr'
    exact hr'
  have hr'_not : ¬ HasRankAtMost G T t₁ C (r' - 1) w :=
    Nat.find_min hex (Nat.sub_lt hr'_pos Nat.one_pos)
  exact ⟨r', hr'_le, ⟨hr'_pos, hr', hr'_not⟩⟩

/-- A vertex has exact rank `1` iff it is a cascade vertex with a directed edge into `V_1`. -/
theorem hasRank_one_iff [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {w : V} :
    HasRank G T t₁ C w 1 ↔
      IsCascadeVertex T t₁ C w ∧ ∃ u ∈ C.parts t₁, G.Adj w u := by
  constructor
  · intro h
    exact h.le
  · intro h
    exact ⟨Nat.one_pos, h, id⟩

/-- A cascade vertex of exact rank `r + 1` (`r ≥ 1`) has an edge into the reservoir of a rank-`r`
cascade vertex in another part. -/
theorem hasRank_succ_elim [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {w : V} {r : ℕ} (hr : 1 ≤ r) (h : HasRank G T t₁ C w (r + 1)) :
    ∃ t ∈ T.erase t₁, w ∈ C.cascade t ∧
      ∃ t' ∈ T.erase t₁, t' ≠ t ∧
        ∃ w' ∈ C.cascade t', HasRank G T t₁ C w' r ∧
          ∃ u ∈ reservoir G (C.parts t') t' w', G.Adj w u := by
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
  have hstep := h.le
  have hnot := h.not_lt
  simp only [Nat.add_sub_cancel] at hnot
  rcases hstep with hprev | ⟨t, ht, hw, t', ht', hne, w', hw', hrw', u, hu, hadj⟩
  · exact absurd hprev hnot
  · refine ⟨t, ht, hw, t', ht', hne, w', hw', ?_, u, hu, hadj⟩
    refine ⟨Nat.succ_pos r₀, hrw', ?_⟩
    intro hlt
    apply hnot
    cases r₀ with
    | zero => exact False.elim hlt
    | succ r₁ => exact Or.inr ⟨t, ht, hw, t', ht', hne, w', hw', hlt, u, hu, hadj⟩

/-- Every well-defined rank `r` of a cascade vertex satisfies `r ≤ |V|`. -/
theorem hasRank_le_card [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {w : V} {r : ℕ} (h : HasRank G T t₁ C w r) :
    r ≤ Fintype.card V := by
  classical
  have hex : ∀ s, 1 ≤ s → s ≤ r → ∃ x : V, HasRank G T t₁ C x s := by
    induction r generalizing w with
    | zero => exact absurd h.pos (Nat.lt_irrefl 0)
    | succ m ih =>
      intro s hs1 hsr
      rcases Nat.eq_or_lt_of_le hsr with rfl | hlt
      · exact ⟨w, h⟩
      · have hm : 1 ≤ m := by omega
        obtain ⟨_, _, _, _, _, _, w', _, hw', _⟩ := hasRank_succ_elim hm h
        exact ih hw' s hs1 (Nat.le_of_lt_succ hlt)
  let f : Fin r → V := fun i =>
    Classical.choose (hex (i.val + 1) (Nat.succ_pos i.val) i.isLt)
  have hf : ∀ i : Fin r, HasRank G T t₁ C (f i) (i.val + 1) := fun i =>
    Classical.choose_spec (hex (i.val + 1) (Nat.succ_pos i.val) i.isLt)
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hf i
    have hj := hf j
    rw [hij] at hi
    have heq := hi.unique hj
    exact Fin.ext (Nat.succ.inj heq)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- A valid configuration (Definition B.2): `parts` is a connected packing of sizes `n`, each
`cascade t` (`t ∈ T \ {t₁}`) is a cascade in `G[V_t]`, and every cascade vertex has a well-defined
rank that strictly increases along its cascade. -/
structure IsValidConfig [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (n : V → ℕ) (C : Config V) : Prop where
  /-- The parts form a connected packing of sizes `n`. -/
  packing : IsConnectedPacking G T C.parts n
  /-- Each non-distinguished terminal carries a valid cascade. -/
  cascades : ∀ t ∈ T.erase t₁, IsCascade G (C.parts t) t (C.cascade t)
  /-- Every cascade vertex has a well-defined rank. -/
  ranks_defined : ∀ t ∈ T.erase t₁, ∀ w ∈ C.cascade t, ∃ r, HasRank G T t₁ C w r
  /-- Ranks strictly increase along each cascade. -/
  ranks_strict : ∀ t ∈ T.erase t₁,
    (C.cascade t).IsChain fun a b =>
      ∀ ra rb, HasRank G T t₁ C a ra → HasRank G T t₁ C b rb → ra < rb

/-- The initial configuration with the given packing and all cascades empty is valid. -/
theorem isValidConfig_init [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {S : V → Finset V} (hpack : IsConnectedPacking G T S n) :
    IsValidConfig G T t₁ n ⟨S, fun _ => []⟩ :=
  ⟨hpack, fun t _ => isCascade_nil G (S t) t, fun _ _ _ hw => absurd hw List.not_mem_nil,
    fun _ _ => List.isChain_nil⟩

/-- In a valid configuration, ranks strictly increase along any pair of indices `i < j` of a
cascade. -/
theorem IsValidConfig.rank_lt_of_idx_lt [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {t : V} (ht : t ∈ T.erase t₁) {i j : ℕ} (hi : i < (C.cascade t).length)
    (hj : j < (C.cascade t).length) (hij : i < j) {ri rj : ℕ}
    (hri : HasRank G T t₁ C (C.cascade t)[i] ri)
    (hrj : HasRank G T t₁ C (C.cascade t)[j] rj) : ri < rj := by
  induction j generalizing rj with
  | zero => omega
  | succ m ih =>
    have hm : m < (C.cascade t).length := Nat.lt_of_succ_lt hj
    obtain ⟨rm, hrm⟩ := hval.ranks_defined t ht _ (List.getElem_mem hm)
    have hstep : rm < rj :=
      List.isChain_iff_getElem.mp (hval.ranks_strict t ht) m hj rm rj hrm hrj
    by_cases him : i = m
    · subst him
      exact (hri.unique hrm) ▸ hstep
    · exact Nat.lt_trans (ih hm (by omega) hrm) hstep

/-- In a valid configuration, if two vertices in the same cascade satisfy `rank(a) < rank(b)`, then
`R(a) ∪ {a} ⊆ R(b)`. -/
theorem IsValidConfig.reservoir_mono_of_rank_lt [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {t a b : V} (ht : t ∈ T.erase t₁) (ha : a ∈ C.cascade t) (hb : b ∈ C.cascade t)
    {ra rb : ℕ} (hra : HasRank G T t₁ C a ra) (hrb : HasRank G T t₁ C b rb) (hlt : ra < rb) :
    insert a (reservoir G (C.parts t) t a) ⊆ reservoir G (C.parts t) t b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i < j := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
    · subst heq
      have := hra.unique hrb
      omega
    · have := hval.rank_lt_of_idx_lt ht hj hi hgt hrb hra
      omega
  exact cascade_reservoir_mono (hval.packing.connected t (Finset.mem_of_mem_erase ht))
    (hval.cascades t ht) hi hj hij

/-- In a valid configuration, a cascade contains at most one vertex of any given rank. -/
theorem IsValidConfig.cascade_unique_of_rank [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {t a b : V} (ht : t ∈ T.erase t₁) (ha : a ∈ C.cascade t) (hb : b ∈ C.cascade t)
    {r : ℕ} (hra : HasRank G T t₁ C a r) (hrb : HasRank G T t₁ C b r) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.lt_irrefl r (hval.rank_lt_of_idx_lt ht hi hj hlt hra hrb)
    · exact Nat.lt_irrefl r (hval.rank_lt_of_idx_lt ht hj hi hgt hrb hra)
  subst hij
  rfl

/-- In a valid configuration, the terminal `t ∈ T \ {t₁}` whose cascade contains `w` is unique. -/
theorem IsValidConfig.cascade_terminal_unique [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    {t t' w : V} (ht : t ∈ T.erase t₁) (ht' : t' ∈ T.erase t₁)
    (hw : w ∈ C.cascade t) (hw' : w ∈ C.cascade t') : t = t' := by
  by_contra hne
  have hdisj := hval.packing.disjoint t (Finset.mem_of_mem_erase ht)
    t' (Finset.mem_of_mem_erase ht') hne
  have h1 : w ∈ C.parts t := Finset.mem_of_mem_erase ((hval.cascades t ht).mem_erase w hw)
  have h2 : w ∈ C.parts t' := Finset.mem_of_mem_erase ((hval.cascades t' ht').mem_erase w hw')
  exact Finset.disjoint_left.mp hdisj h1 h2

/-! ### Rank vector `ρ` and lexicographic order -/

open Classical in
/-- The vertices in `C.parts t` belonging to `R(w)` for a rank-`r` cascade vertex `w` of `t`. -/
noncomputable def rankReservoirInPart [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (t : V) (r : ℕ) : Finset V :=
  (C.parts t).filter fun u =>
    ∃ w ∈ C.cascade t, HasRank G T t₁ C w r ∧ u ∈ reservoir G (C.parts t) t w

/-- Membership characterization of `rankReservoirInPart`. -/
theorem mem_rankReservoirInPart_iff [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {t : V} {r : ℕ} {u : V} :
    u ∈ rankReservoirInPart G T t₁ C t r ↔
      u ∈ C.parts t ∧
        ∃ w ∈ C.cascade t, HasRank G T t₁ C w r ∧ u ∈ reservoir G (C.parts t) t w := by
  classical
  simp only [rankReservoirInPart, Finset.mem_filter]

open Classical in
/-- The set of all vertices belonging to `R(w)` for some cascade vertex `w` of rank `r`
(Definition B.2). -/
noncomputable def rankReservoir [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun u =>
    ∃ t ∈ T.erase t₁, ∃ w ∈ C.cascade t, HasRank G T t₁ C w r ∧ u ∈ reservoir G (C.parts t) t w

/-- Membership characterization of `rankReservoir`. -/
theorem mem_rankReservoir_iff [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {t₁ : V}
    {C : Config V} {r : ℕ} {u : V} :
    u ∈ rankReservoir G T t₁ C r ↔
      ∃ t ∈ T.erase t₁, ∃ w ∈ C.cascade t,
        HasRank G T t₁ C w r ∧ u ∈ reservoir G (C.parts t) t w := by
  classical
  simp only [rankReservoir, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `ρ_r`: the total number of vertices belonging to `R(w)` for some cascade vertex `w` of rank `r`
(Definition B.2). -/
noncomputable def rankReservoirCard [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (t₁ : V) (C : Config V) (r : ℕ) : ℕ :=
  (rankReservoir G T t₁ C r).card

/-- Unfolding lemma for `rankReservoirCard`. -/
theorem rankReservoirCard_def [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (t₁ : V) (C : Config V) (r : ℕ) :
    rankReservoirCard G T t₁ C r = (rankReservoir G T t₁ C r).card := by
  rfl

/-- `ρ_r` is bounded above by `|V|`. -/
theorem rankReservoirCard_le_card [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (t₁ : V) (C : Config V) (r : ℕ) :
    rankReservoirCard G T t₁ C r ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- In a valid configuration, `ρ_r` equals the sum over `t ∈ T \ {t₁}` of the size of the rank-`r`
reservoir in `V_t`. -/
theorem IsValidConfig.rankReservoirCard_eq_sum [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C) (r : ℕ) :
    rankReservoirCard G T t₁ C r =
      ∑ t ∈ T.erase t₁, (rankReservoirInPart G T t₁ C t r).card := by
  classical
  have heq : rankReservoir G T t₁ C r =
      (T.erase t₁).biUnion (fun t => rankReservoirInPart G T t₁ C t r) := by
    ext u
    simp only [rankReservoir, rankReservoirInPart, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, w, hw, hr, hu⟩
      exact ⟨t, ht, reservoir_subset hu, w, hw, hr, hu⟩
    · rintro ⟨t, ht, _, w, hw, hr, hu⟩
      exact ⟨t, ht, w, hw, hr, hu⟩
  rw [rankReservoirCard, heq, Finset.card_biUnion]
  intro t ht t' ht' hne
  exact (hval.packing.disjoint t (Finset.mem_of_mem_erase ht)
    t' (Finset.mem_of_mem_erase ht') hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The rank vector `ρ = (ρ_1, …, ρ_n)` of a configuration, indexed by `Fin |V|` with coordinate
`i` equal to `ρ_{i + 1}` (Appendix B). -/
noncomputable def rankVec [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) : Fin (Fintype.card V) → ℕ :=
  fun i => rankReservoirCard G T t₁ C (i.val + 1)

/-- Unfolding lemma for evaluating `rankVec` at coordinate `i`. -/
theorem rankVec_apply [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (i : Fin (Fintype.card V)) :
    rankVec G T t₁ C i = rankReservoirCard G T t₁ C (i.val + 1) := by
  rfl

/-- Strict lexicographic order on length-`N` natural-number vectors. -/
@[expose] def RankVecLexLt {N : ℕ} (a b : Fin N → ℕ) : Prop :=
  ∃ i : Fin N, (∀ j : Fin N, j < i → a j = b j) ∧ a i < b i

/-- Base-`(N + 1)` numeric encoding of a vector `a : Fin N → ℕ`, used to prove termination of
lexicographic increases of `ρ`. -/
def rankScore {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, a i * (N + 1) ^ (N - 1 - i.val)

/-- Geometric-series bound for a tail of base-`B` digits. -/
private theorem sum_tail_base_lt (B N k : ℕ) (hB : 0 < B) (hk : k ≤ N) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
      (B - 1) * B ^ (N - 1 - i.val) < B ^ (N - k) := by
  induction k' : N - k generalizing k with
  | zero =>
    have hkn : k = N := by omega
    rw [hkn]
    have hempty : Finset.univ.filter (fun j : Fin N => N ≤ j.val) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact j.isLt
    rw [hempty, Finset.sum_empty]
    exact Nat.pow_pos hB
  | succ m ih =>
    have hkn : k < N := by omega
    let kf : Fin N := ⟨k, hkn⟩
    have hsplit : Finset.univ.filter (fun j : Fin N => k ≤ j.val) =
        insert kf (Finset.univ.filter (fun j : Fin N => k + 1 ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, kf]
      omega
    have hnot : kf ∉ Finset.univ.filter (fun j : Fin N => k + 1 ≤ j.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, kf]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    have hrec := ih (k + 1) (by omega) (by omega)
    have hexp : N - 1 - kf.val = m := by
      dsimp only [kf]
      omega
    rw [hexp]
    have hmul : (B - 1) * B ^ m + B ^ m = B ^ (m + 1) := by
      calc (B - 1) * B ^ m + B ^ m = (B - 1 + 1) * B ^ m := by rw [Nat.add_mul, Nat.one_mul]
        _ = B * B ^ m := by rw [Nat.sub_add_cancel hB]
        _ = B ^ (m + 1) := by rw [Nat.pow_succ']
    omega

/-- Every vector with coordinates `≤ N` has `rankScore < (N + 1) ^ N`. -/
theorem rankScore_lt {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i ≤ N) :
    rankScore a < (N + 1) ^ N := by
  have hle : rankScore a ≤
      ∑ i ∈ Finset.univ.filter (fun j : Fin N => 0 ≤ j.val),
        ((N + 1) - 1) * (N + 1) ^ (N - 1 - i.val) := by
    have hall : Finset.univ.filter (fun j : Fin N => 0 ≤ j.val) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, and_self]
    rw [hall, rankScore]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (ha i)
  have hlt := sum_tail_base_lt (N + 1) N 0 (Nat.succ_pos N) (Nat.zero_le N)
  rw [Nat.sub_zero] at hlt
  exact Nat.lt_of_le_of_lt hle hlt

/-- If `a` and `b` have coordinates `≤ N` and `a` is lexicographically smaller than `b`, then
`rankScore a < rankScore b`. -/
theorem rankScore_lt_of_rankVecLexLt {N : ℕ} {a b : Fin N → ℕ}
    (ha : ∀ i, a i ≤ N) (hlex : RankVecLexLt a b) :
    rankScore a < rankScore b := by
  obtain ⟨s, heq, hlt⟩ := hlex
  let B := N + 1
  let lo := Finset.univ.filter (fun j : Fin N => j < s)
  let hi := Finset.univ.filter (fun j : Fin N => s.val + 1 ≤ j.val)
  have hpart : ∀ f : Fin N → ℕ,
      ∑ i : Fin N, f i = (∑ i ∈ lo, f i) + f s + ∑ i ∈ hi, f i := by
    intro f
    have hdisj1 : Disjoint lo {s} := by
      rw [Finset.disjoint_singleton_right]
      simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
    have hdisj2 : Disjoint (lo ∪ {s}) hi := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hj1 hj2
      rcases hj1 with hjlt | rfl
      · have : j.val < s.val := hjlt
        omega
      · omega
    have hunion : (lo ∪ {s}) ∪ hi = Finset.univ := by
      ext j
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true, Fin.lt_def, Fin.ext_iff]
      omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  rw [rankScore, rankScore, hpart, hpart]
  have hlo : ∑ i ∈ lo, a i * B ^ (N - 1 - i.val) = ∑ i ∈ lo, b i * B ^ (N - 1 - i.val) := by
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [heq i (Finset.mem_filter.mp hi').right]
  have htail : ∑ i ∈ hi, a i * B ^ (N - 1 - i.val) < B ^ (N - 1 - s.val) := by
    have hle : ∑ i ∈ hi, a i * B ^ (N - 1 - i.val) ≤
        ∑ i ∈ hi, (B - 1) * B ^ (N - 1 - i.val) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (ha i)
    have hbound := sum_tail_base_lt B N (s.val + 1) (Nat.succ_pos N) s.isLt
    have hexp : N - (s.val + 1) = N - 1 - s.val := by omega
    rw [hexp] at hbound
    exact Nat.lt_of_le_of_lt hle hbound
  have hstep : a s * B ^ (N - 1 - s.val) + B ^ (N - 1 - s.val) ≤ b s * B ^ (N - 1 - s.val) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hlt
  dsimp only [B] at hlo htail hstep
  omega

/-! ### Bridges (Definition B.2) -/

/-- A bridge in configuration `C` (Definition B.2): a directed edge `(v, u)` from an unallocated
vertex `v ∈ U` to a vertex `u` in the reservoir of some cascade vertex. -/
@[expose] def IsBridge [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (v u : V) : Prop :=
  v ∈ unallocated T C ∧ InSomeReservoir G T t₁ C u ∧ G.Adj v u

/-- `(v, u)` is a bridge hitting the reservoir of a rank-`r` cascade vertex in `C`. -/
@[expose] def IsBridgeOfRank [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (t₁ : V)
    (C : Config V) (r : ℕ) (v u : V) : Prop :=
  v ∈ unallocated T C ∧ G.Adj v u ∧
    ∃ t ∈ T.erase t₁, ∃ w ∈ C.cascade t, HasRank G T t₁ C w r ∧ u ∈ reservoir G (C.parts t) t w

/-- Every bridge in a valid configuration has a bridge of minimum rank `r`. -/
theorem IsValidConfig.exists_min_rank_bridge [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {t₁ : V} {n : V → ℕ} {C : Config V} (hval : IsValidConfig G T t₁ n C)
    (hbr : ∃ v u, IsBridge G T t₁ C v u) :
    ∃ r v u, IsBridgeOfRank G T t₁ C r v u ∧
      ∀ r' < r, ∀ v' u', ¬ IsBridgeOfRank G T t₁ C r' v' u' := by
  classical
  have hex : ∃ r, ∃ v u, IsBridgeOfRank G T t₁ C r v u := by
    obtain ⟨v, u, hvU, ⟨t, ht, w, hw, huR⟩, hvu⟩ := hbr
    obtain ⟨r, hr⟩ := hval.ranks_defined t ht w hw
    exact ⟨r, v, u, hvU, hvu, t, ht, w, hw, hr, huR⟩
  let r := Nat.find hex
  obtain ⟨v, u, hbr_r⟩ := Nat.find_spec hex
  refine ⟨r, v, u, hbr_r, fun r' hr' v' u' hbr' => ?_⟩
  exact Nat.find_min hex hr' ⟨v', u', hbr'⟩

end Papers.arxiv_2608_30945

end
