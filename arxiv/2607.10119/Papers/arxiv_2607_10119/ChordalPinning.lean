module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Simplicial
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic

/-!
# Pinned colorings and simplicial deletion

Uniform extensions of a fixed clique coloring retain uniformity under deletion
of an unpinned simplicial vertex.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

variable {V C : Type*} {G : SimpleGraph V}

/-- Proper colorings of the graph that extend the specified coloring of an induced subgraph. -/
abbrev PinnedColoring (K : Set V) (κ : (G.induce K).Coloring C) :=
  {σ : G.Coloring C // ∀ u : K, σ u.val = κ u}

/-- The pinned vertices retained when `v` is removed. -/
abbrev retainedPinSet (v : V) (K : Set V) : Set (retainedVertices v) :=
  {u | u.val ∈ K}

/-- The same pinned colors on the remaining vertices. -/
def retainedPinColoring (v : V) {K : Set V} (κ : (G.induce K).Coloring C) :
    ((G.induce (retainedVertices v)).induce (retainedPinSet v K)).Coloring C :=
  SimpleGraph.Coloring.mk (fun u ↦ κ ⟨u.val.val, u.property⟩)
    (fun hadj ↦ κ.valid hadj)

theorem retainedPinColoring_apply (v : V) {K : Set V} (κ : (G.induce K).Coloring C)
    (u : retainedPinSet v K) : retainedPinColoring v κ u = κ ⟨u.val.val, u.property⟩ := by
  rw [retainedPinColoring]
  rfl

theorem IsClique.retainedPinSet {K : Set V} (hK : G.IsClique K) (v : V) :
    (G.induce (retainedVertices v)).IsClique (retainedPinSet v K) :=
  fun _ hu _ hw hne ↦ hK hu hw (fun he ↦ hne (Subtype.ext he))

/-- Restrict a pinned coloring to the graph after deleting one vertex. -/
def deletePinnedColoring (v : V) {K : Set V} {κ : (G.induce K).Coloring C}
    (σ : PinnedColoring K κ) : PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ) :=
  ⟨deleteVertexColoring v σ.val, fun u ↦ by
    rw [deleteVertexColoring_apply, retainedPinColoring_apply]
    exact σ.property ⟨u.val.val, u.property⟩⟩

theorem deletePinnedColoring_val (v : V) {K : Set V} {κ : (G.induce K).Coloring C}
    (σ : PinnedColoring K κ) :
    (deletePinnedColoring v σ).val = deleteVertexColoring v σ.val := by
  rw [deletePinnedColoring]

theorem deletePinnedColoring_apply (v : V) {K : Set V} {κ : (G.induce K).Coloring C}
    (σ : PinnedColoring K κ) (u : retainedVertices v) :
    (deletePinnedColoring v σ).val u = σ.val u.val := by
  rw [deletePinnedColoring_val, deleteVertexColoring_apply]

private def forgetPinnedDeletionFiber {v : V} {K : Set V} {κ : (G.induce K).Coloring C}
    (hv : v ∉ K) (τ : PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :
    {σ : PinnedColoring K κ // deletePinnedColoring v σ = τ} ≃
      {σ // deleteVertexColoring v σ = τ.val} where
  toFun σ := ⟨σ.val.val, (deletePinnedColoring_val v σ.val).symm.trans
    (congrArg Subtype.val σ.property)⟩
  invFun σ := ⟨⟨σ.val, fun u ↦ by
    have hu : u.val ≠ v := fun h ↦ hv (h ▸ u.property)
    let w : retainedPinSet v K := ⟨⟨u.val, hu⟩, u.property⟩
    have he := congrArg (fun x ↦ x w.val) σ.property
    rw [deleteVertexColoring_apply] at he
    have hp := τ.property w
    rw [retainedPinColoring_apply] at hp
    exact he.trans hp⟩, Subtype.ext ((deletePinnedColoring_val v _).trans σ.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over an unpinned deleted vertex the fiber is exactly its set of available colors. -/
noncomputable def pinnedDeletionFiberEquiv {v : V} {K : Set V} {κ : (G.induce K).Coloring C}
    (hv : v ∉ K) (τ : PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :
    {σ : PinnedColoring K κ // deletePinnedColoring v σ = τ} ≃ AvailableColors v τ.val :=
  (forgetPinnedDeletionFiber hv τ).trans (deleteVertexColoringFiberEquiv v τ.val)

theorem pinnedDeletionFiberEquiv_apply {v : V} {K : Set V} {κ : (G.induce K).Coloring C}
    (hv : v ∉ K) (τ : PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ))
    (σ : {σ : PinnedColoring K κ // deletePinnedColoring v σ = τ}) :
    (pinnedDeletionFiberEquiv hv τ σ).val = σ.val.val v := by
  rw [pinnedDeletionFiberEquiv]
  exact deleteVertexColoringFiberEquiv_apply v τ.val (forgetPinnedDeletionFiber hv τ σ)

theorem natCard_pinnedDeletionFiber [Finite V] [Fintype C] {v : V}
    (hvs : G.IsSimplicial v) {K : Set V} {κ : (G.induce K).Coloring C} (hv : v ∉ K)
    (τ : PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :
    Nat.card {σ : PinnedColoring K κ // deletePinnedColoring v σ = τ} =
      Fintype.card C - Nat.card (G.neighborSet v) :=
  (Nat.card_congr (pinnedDeletionFiberEquiv hv τ)).trans (natCard_availableColors v hvs τ.val)

/-- A finite map with equal-size fibers carries the uniform law to the uniform law. -/
theorem uniformOfFintype_map_of_fiberCard_const {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (r : X → Y) (k : ℕ)
    (hcard : ∀ y, Nat.card {x // r x = y} = k) :
    (uniformOfFintype X).map r = uniformOfFintype Y := by
  classical
  let p := (uniformOfFintype X).map r
  have hmass (x y : Y) : p x = p y := by
    simp only [p, uniformOfFintype_map_apply, hcard]
  have hsum : ∑ x : Y, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  ext x
  change p x = uniformOfFintype Y x
  have hs : (Fintype.card Y : ℝ≥0∞) * p x = 1 := by
    simpa only [hmass _ x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  have hn : (Fintype.card Y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformOfFintype_apply]
  calc
    p x = (Fintype.card Y : ℝ≥0∞)⁻¹ * ((Fintype.card Y : ℝ≥0∞) * p x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
    _ = (Fintype.card Y : ℝ≥0∞)⁻¹ := by rw [hs, mul_one]

open Classical in
/-- The marginal after deleting an unpinned simplicial vertex is uniform on the
smaller pinned coloring space. -/
theorem uniformOfFintype_map_deletePinnedColoring [Fintype V] [Fintype C] {v : V}
    (hvs : G.IsSimplicial v) {K : Set V} {κ : (G.induce K).Coloring C}
    [Nonempty (PinnedColoring K κ)] (hv : v ∉ K) :
    let _ : Nonempty (PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :=
      Nonempty.map (deletePinnedColoring v) inferInstance
    (uniformOfFintype (PinnedColoring K κ)).map (deletePinnedColoring v) =
      uniformOfFintype (PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) := by
  let : Nonempty (PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :=
    Nonempty.map (deletePinnedColoring v) inferInstance
  exact uniformOfFintype_map_of_fiberCard_const (deletePinnedColoring v)
    (Fintype.card C - Nat.card (G.neighborSet v)) (natCard_pinnedDeletionFiber hvs hv)

/-- A proper clique in a finite chordal graph omits a simplicial vertex. -/
theorem exists_simplicial_outside_clique [Finite V] (hG : G.IsChordal) {K : Set V}
    (hK : G.IsClique K) (hproper : K ≠ Set.univ) :
    ∃ v ∉ K, G.IsSimplicial v := by
  classical
  by_cases htop : G = ⊤
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ K := by
      by_contra! h
      exact hproper (Set.eq_univ_iff_forall.mpr h)
    exact ⟨v, hv, htop.symm ▸ SimpleGraph.isSimplicial_top v⟩
  · obtain ⟨u, v, huv, hnadj, hu, hv⟩ := hG.exists_two_not_adj_isSimplicial_of_ne_top htop
    by_cases huK : u ∈ K
    · exact ⟨v, fun hvK ↦ hnadj (hK huK hvK huv), hv⟩
    · exact ⟨u, huK, hu⟩

/-- Membership in the used neighbor colors is determined by the retained color class. -/
theorem usedNeighborColors_mem_congr {v : V}
    {τ ρ : (G.induce (retainedVertices v)).Coloring C} {c : C}
    (h : τ.colorClass c = ρ.colorClass c) :
    c ∈ usedNeighborColors v τ ↔ c ∈ usedNeighborColors v ρ := by
  simp only [mem_usedNeighborColors_iff]
  have he (u : retainedVertices v) : τ u = c ↔ ρ u = c := Set.ext_iff.mp h u
  exact exists_congr (fun u ↦ and_congr_right (fun _ ↦ he u))

theorem pinnedColorClass_eq_iff {K : Set V} {κ : (G.induce K).Coloring C}
    [DecidableEq C] (v : V) (c : C) (x y : PinnedColoring K κ) :
    x.val.colorClass c = y.val.colorClass c ↔
      ((deletePinnedColoring v x).val.colorClass c, decide (x.val v = c)) =
        ((deletePinnedColoring v y).val.colorClass c, decide (y.val v = c)) := by
  rw [Prod.mk.injEq, decide_eq_decide]
  constructor
  · intro h
    refine ⟨?_, Set.ext_iff.mp h v⟩
    ext w
    change (deletePinnedColoring v x).val w = c ↔ (deletePinnedColoring v y).val w = c
    rw [deletePinnedColoring_apply, deletePinnedColoring_apply]
    exact Set.ext_iff.mp h w.val
  · rintro ⟨hr, hv⟩
    ext w
    change x.val w = c ↔ y.val w = c
    by_cases hw : w = v
    · simpa only [hw] using hv
    · have he := Set.ext_iff.mp hr ⟨w, hw⟩
      change (deletePinnedColoring v x).val ⟨w, hw⟩ = c ↔
        (deletePinnedColoring v y).val ⟨w, hw⟩ = c at he
      simpa only [deletePinnedColoring_apply] using he

theorem pinnedColoring_subsingleton_of_univ {K : Set V} {κ : (G.induce K).Coloring C}
    (hK : K = Set.univ) : Subsingleton (PinnedColoring K κ) := by
  constructor
  intro x y
  apply Subtype.ext
  apply RelHom.ext
  intro v
  have hv : v ∈ K := hK.symm ▸ Set.mem_univ v
  exact (x.property ⟨v, hv⟩).trans (y.property ⟨v, hv⟩).symm

/-- A coloring with no pinned vertices is an ordinary proper coloring. -/
def emptyPinnedColoringEquiv (κ : (G.induce (∅ : Set V)).Coloring C) :
    PinnedColoring (∅ : Set V) κ ≃ G.Coloring C where
  toFun := Subtype.val
  invFun x := ⟨x, fun u ↦ False.elim u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem emptyPinnedColoringEquiv_apply (κ : (G.induce (∅ : Set V)).Coloring C)
    (x : PinnedColoring (∅ : Set V) κ) : emptyPinnedColoringEquiv κ x = x.val := by
  rw [emptyPinnedColoringEquiv]
  rfl

theorem card_retainedVertices_lt [Fintype V] (v : V) [Fintype (retainedVertices v)] :
    Fintype.card (retainedVertices v) < Fintype.card V := by
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro h
  obtain ⟨w, hw⟩ := h v
  exact w.property hw

theorem simplicial_card_neighbors_add_one_le_cliqueNum [Finite V] (v : V)
    (hv : G.IsSimplicial v) : Nat.card (G.neighborSet v) + 1 ≤ G.cliqueNum := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let t := insert v (G.neighborFinset v)
  have ht : G.IsClique (t : Set V) := by
    rw [Finset.coe_insert, coe_neighborFinset, isClique_insert]
    exact ⟨hv, fun _ hw _ ↦ hw⟩
  have hcard : t.card = Nat.card (G.neighborSet v) + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, show Nat.card (G.neighborSet v) = G.degree v from
        G.ncard_neighborSet v]
  rw [← hcard]
  exact ht.card_le_cliqueNum

universe u

private theorem nonempty_pinnedColoring_aux [Fintype C] (n : ℕ) :
    ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (K : Set W) (κ : (H.induce K).Coloring C),
      Fintype.card W = n → H.IsChordal → H.IsClique K → H.cliqueNum ≤ Fintype.card C →
      Nonempty (PinnedColoring K κ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H K κ hn hH hK hq
    classical
    by_cases hfull : K = Set.univ
    · have hk (v : W) : v ∈ K := hfull.symm ▸ Set.mem_univ v
      exact ⟨⟨SimpleGraph.Coloring.mk (fun w ↦ κ ⟨w, hk w⟩) (fun he ↦ κ.valid he),
        fun _ ↦ rfl⟩⟩
    · obtain ⟨v, hv, hvs⟩ := exists_simplicial_outside_clique hH hK hfull
      let U := retainedVertices v
      let : Fintype U := Fintype.ofFinite _
      have hlt : Fintype.card U < n := (card_retainedVertices_lt v).trans_le hn.le
      obtain ⟨τ⟩ := ih _ hlt (H.induce U) (retainedPinSet v K) (retainedPinColoring v κ) rfl
        (hH.induce U) (IsClique.retainedPinSet hK v) ((H.cliqueNum_induce_le U).trans hq)
      have hnum := simplicial_card_neighbors_add_one_le_cliqueNum v hvs
      have hav : 0 < Nat.card (AvailableColors v τ.val) := by
        rw [natCard_availableColors v hvs]
        omega
      obtain ⟨a⟩ := (Nat.card_pos_iff.mp hav).1
      exact ⟨((pinnedDeletionFiberEquiv hv τ).symm a).val⟩

/-- Every proper coloring of a clique extends when the palette is at least
the clique number of the chordal graph. -/
theorem nonempty_pinnedColoring [Finite V] [Fintype C] (hG : G.IsChordal)
    {K : Set V} (hK : G.IsClique K) (κ : (G.induce K).Coloring C)
    (hq : G.cliqueNum ≤ Fintype.card C) : Nonempty (PinnedColoring K κ) := by
  let : Fintype V := Fintype.ofFinite _
  exact nonempty_pinnedColoring_aux (Fintype.card V) G K κ rfl hG hK hq

end

end Papers.arxiv_2607_10119
