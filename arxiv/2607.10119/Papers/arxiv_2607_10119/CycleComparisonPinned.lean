module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonColorings
public import Papers.arxiv_2607_10119.CycleComparisonGraph
public import Papers.arxiv_2607_10119.EdgePinning
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# Pinned colorings of the cycle and the deleted-edge paths
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {n : ℕ} {C : Type*}

/-- Proper colorings of a cycle with its wrap edge pinned. -/
abbrev PinnedCycleColoring (n : ℕ) (ξ ζ : C) :=
  EdgePinnedColoring (cycleGraph (n + 3)) 0 (Fin.last (n + 2)) ξ ζ

/-- Proper colorings of the path left by an unpinned edge deletion. -/
abbrev CyclePathColoring (e : Fin (n + 2)) (ξ ζ : C) :=
  EdgePinnedColoring (cycleDeletedPath e) 0 (Fin.last (n + 2)) ξ ζ

/-- A pinned coloring of the cycle is a coloring of the deleted path. -/
@[expose] def pinnedCycleToPath (e : Fin (n + 2)) {ξ ζ : C} (σ : PinnedCycleColoring n ξ ζ) :
    CyclePathColoring e ξ ζ :=
  ⟨σ.val.comp (Hom.ofLE (cycleDeletedPath_le e)), σ.property⟩

/-- The event that a deleted-path coloring gives its two endpoints distinct colors. -/
@[expose] def closesCycle [DecidableEq C] {e : Fin (n + 2)} {ξ ζ : C}
    (τ : CyclePathColoring e ξ ζ) : Bool :=
  decide (τ.val e.castSucc ≠ τ.val e.succ)

/-- A pinned cycle coloring is precisely a pinned comparison-path coloring
whose endpoints have distinct colors. -/
def pinnedCycleCompletionEquiv [DecidableEq C] (e : Fin (n + 2)) (ξ ζ : C) :
    PinnedCycleColoring n ξ ζ ≃ {τ : CyclePathColoring e ξ ζ // closesCycle τ = true} where
  toFun σ := ⟨pinnedCycleToPath e σ, decide_eq_true (σ.val.valid (cycle_unpinned_edge_adj e))⟩
  invFun τ := by
    let χ := τ.val.val
    have he : χ e.castSucc ≠ χ e.succ := of_decide_eq_true τ.property
    have hχ {i j : Fin (n + 3)} (hij : (cycleGraph (n + 3)).Adj i j) : χ i ≠ χ j := by
      rcases (cycle_adj_deletedPath_or_edge e i j).mp hij with h | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact χ.valid h
      · simpa only [hi, hj] using he.symm
      · simpa only [hi, hj] using he
    exact ⟨Coloring.mk χ hχ, τ.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pinnedCycleCompletionEquiv_apply_val [DecidableEq C]
    (e : Fin (n + 2)) (ξ ζ : C) (σ : PinnedCycleColoring n ξ ζ) :
    (pinnedCycleCompletionEquiv e ξ ζ σ).val = pinnedCycleToPath e σ := by
  unfold pinnedCycleCompletionEquiv
  rfl

/-- The pinned comparison-path fiber for a fixed revealed color class. -/
abbrev ComparisonPathFiber (e : Fin (n + 2)) (ξ ζ c : C)
    (I : Set (Fin (n + 3))) :=
  {τ : CyclePathColoring e ξ ζ // τ.val.colorClass c = I}

/-- The color class of a path coloring in the ordinary path coordinates. -/
private def comparisonPathFiberEquiv (e : Fin (n + 2)) (ξ ζ c : C) (I : Set (Fin (n + 3))) :
    ComparisonPathFiber e ξ ζ c I ≃
      ComparisonColoringFiber (pathGraph (n + 3)) ((cyclePathOrder e).symm 0)
        ((cyclePathOrder e).symm (Fin.last (n + 2))) ξ ζ c ((cyclePathOrder e) ⁻¹' I) := by
  let p := cyclePathOrder e
  let d := cycleDeletedPathIso e
  refine {
    toFun := fun τ ↦ ⟨τ.val.val.comp d.symm.toHom, ?_, ?_, ?_⟩
    invFun := fun σ ↦ ⟨⟨σ.val.comp d.toHom, σ.property.1, σ.property.2.1⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change τ.val.val (p (p.symm 0)) = ξ
    rw [Equiv.apply_symm_apply]
    exact τ.val.property.1
  · change τ.val.val (p (p.symm (Fin.last (n + 2)))) = ζ
    rw [Equiv.apply_symm_apply]
    exact τ.val.property.2
  · intro i
    change τ.val.val (p i) = c ↔ p i ∈ I
    exact Set.ext_iff.mp τ.property (p i)
  · ext i
    change σ.val (p.symm i) = c ↔ i ∈ I
    simpa only [p, Set.mem_preimage, Equiv.apply_symm_apply] using σ.property.2.2 (p.symm i)
  · intro τ
    apply Subtype.ext
    apply Subtype.ext
    apply RelHom.ext
    intro i
    change τ.val.val (p (p.symm i)) = τ.val.val i
    rw [Equiv.apply_symm_apply]
  · intro σ
    apply Subtype.ext
    apply RelHom.ext
    intro i
    change σ.val (p.symm (p i)) = σ.val i
    rw [Equiv.symm_apply_apply]

private theorem comparisonPathFiberEquiv_at_zero (e : Fin (n + 2)) (ξ ζ c : C)
    (I : Set (Fin (n + 3))) (τ : ComparisonPathFiber e ξ ζ c I) :
    (comparisonPathFiberEquiv e ξ ζ c I τ).val 0 = τ.val.val e.succ := by
  change τ.val.val (cyclePathOrder e 0) = _
  rw [cyclePathOrder_zero]

private theorem comparisonPathFiberEquiv_at_last (e : Fin (n + 2)) (ξ ζ c : C)
    (I : Set (Fin (n + 3))) (τ : ComparisonPathFiber e ξ ζ c I) :
    (comparisonPathFiberEquiv e ξ ζ c I τ).val (Fin.last (n + 2)) = τ.val.val e.castSucc := by
  change τ.val.val (cyclePathOrder e (Fin.last (n + 2))) = _
  rw [cyclePathOrder_last]

variable [Fintype C]

/-- Any distinct colors extend to a pinned cycle coloring with at least three colors. -/
theorem nonempty_pinnedCycleColoring (hq : 3 ≤ Fintype.card C) (ξ ζ : C) (hne : ξ ≠ ζ) :
    Nonempty (PinnedCycleColoring n ξ ζ) := by
  classical
  let G := cycleGraph (n + 3)
  let σ := G.recolorOfCardLE (by simpa only [Fintype.card_fin] using hq)
    (cycleGraph.tricoloring (n + 3))
  let p := Equiv.swap (σ 0) ξ
  have hleft : p (σ 0) = ξ := Equiv.swap_apply_left _ _
  have hright : p (σ (Fin.last (n + 2))) ≠ ξ := by
    rw [← hleft]
    exact fun h ↦ σ.valid cycle_pinned_edge_adj (p.injective h).symm
  let q := Equiv.swap (p (σ (Fin.last (n + 2)))) ζ
  have hfix : q ξ = ξ := Equiv.swap_apply_of_ne_of_ne hright.symm hne
  refine ⟨⟨Coloring.mk (fun v ↦ q (p (σ v)))
    (fun h h' ↦ σ.valid h (p.injective (q.injective h'))), ?_, ?_⟩⟩
  · change q (p (σ 0)) = ξ
    rw [hleft, hfix]
  · exact Equiv.swap_apply_left _ _

/-- In each comparison-path observation fiber that appears on the cycle,
at least half of the colorings close to a cycle. -/
theorem cyclePathFiber_bad_count_le_good (e : Fin (n + 2)) {ξ ζ c : C}
    (hq : 3 ≤ Fintype.card C) (σ : PinnedCycleColoring n ξ ζ) :
    let I := σ.val.colorClass c
    Nat.card {τ : ComparisonPathFiber e ξ ζ c I // τ.val.val e.castSucc = τ.val.val e.succ} ≤
      Nat.card {τ : ComparisonPathFiber e ξ ζ c I // τ.val.val e.castSucc ≠ τ.val.val e.succ} := by
  let I := σ.val.colorClass c
  let d := comparisonPathFiberEquiv e ξ ζ c I
  let EqEnds (η : ComparisonPathFiber e ξ ζ c I) := η.val.val e.castSucc = η.val.val e.succ
  have heq (η : ComparisonPathFiber e ξ ζ c I) :
      EqEnds η ↔ (d η).val 0 = (d η).val (Fin.last (n + 2)) := by
    simp only [d, comparisonPathFiberEquiv_at_zero, comparisonPathFiberEquiv_at_last, EqEnds]
    exact eq_comm
  let b := d.subtypeEquiv (p := EqEnds) (q := fun η ↦ η.val 0 = η.val (Fin.last (n + 2))) heq
  let g := d.subtypeEquiv (p := fun η ↦ ¬ EqEnds η)
    (q := fun η ↦ η.val 0 ≠ η.val (Fin.last (n + 2))) (fun η ↦ not_congr (heq η))
  have hgood : Nonempty {η : ComparisonPathFiber e ξ ζ c I // ¬ EqEnds η} :=
    ⟨⟨⟨pinnedCycleToPath e σ, rfl⟩, σ.val.valid (cycle_unpinned_edge_adj e)⟩⟩
  change Nat.card {η // EqEnds η} ≤ Nat.card {η // ¬ EqEnds η}
  rw [Nat.card_congr b, Nat.card_congr g]
  apply pinnedPath_endpoint_count_le hq _ (hgood.map g)
  exact (cycleDeletedPathIso e).map_rel_iff.mpr (cycleDeletedPath_pinned_edge_adj e)

end

end Papers.arxiv_2607_10119
