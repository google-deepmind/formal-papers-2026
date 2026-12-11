module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The path obtained by deleting an unpinned edge of a cycle

Coordinates start immediately after the deleted edge and go round the cycle.
They place its two endpoints at the two ends of a path.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {n : ℕ}

/-- The cycle order starting at the right endpoint of an unpinned edge. -/
@[expose] def cyclePathOrder (e : Fin (n + 2)) : Fin (n + 3) ≃ Fin (n + 3) :=
  Equiv.addRight e.succ

private theorem castSucc_add_one_eq_succ (e : Fin (n + 2)) :
    e.castSucc + 1 = e.succ := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cycle_last_add_one :
    Fin.last (n + 2) + (1 : Fin (n + 3)) = 0 := by
  apply Fin.ext
  simp

theorem cyclePathOrder_zero (e : Fin (n + 2)) : cyclePathOrder e 0 = e.succ := by
  simp [cyclePathOrder]

theorem cyclePathOrder_last (e : Fin (n + 2)) :
    cyclePathOrder e (Fin.last (n + 2)) = e.castSucc := by
  change Fin.last (n + 2) + e.succ = e.castSucc
  rw [← castSucc_add_one_eq_succ, add_comm e.castSucc, ← add_assoc, cycle_last_add_one, zero_add]

private theorem cycle_adj_path_or_wrap (i j : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj i j ↔ (pathGraph (n + 3)).Adj i j ∨
      (i = 0 ∧ j = Fin.last (n + 2)) ∨ (i = Fin.last (n + 2) ∧ j = 0) := by
  simp only [cycleGraph_adj', pathGraph_adj, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  have hij := Fin.coe_int_sub_eq_ite i j
  have hji := Fin.coe_int_sub_eq_ite j i
  split_ifs at hij hji <;> omega

private theorem cycle_adj_shift_iff (a i j : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj (i + a) (j + a) ↔ (cycleGraph (n + 3)).Adj i j := by
  simp only [cycleGraph_adj, add_sub_add_right_eq_sub]

/-- The path left after deleting the edge indexed by its left endpoint.
The index ranges over the non-wrap edges, so the pinned wrap edge is retained. -/
@[expose] def cycleDeletedPath (e : Fin (n + 2)) : SimpleGraph (Fin (n + 3)) :=
  (pathGraph (n + 3)).comap (cyclePathOrder e).symm

/-- Path coordinates identify the deleted-edge graph with the ordinary path graph. -/
@[expose] def cycleDeletedPathIso (e : Fin (n + 2)) :
    cycleDeletedPath e ≃g pathGraph (n + 3) where
  toEquiv := (cyclePathOrder e).symm
  map_rel_iff' := Iff.rfl

/-- The original cycle is the deleted-edge path with its missing edge restored. -/
theorem cycle_adj_deletedPath_or_edge (e : Fin (n + 2)) (i j : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj i j ↔ (cycleDeletedPath e).Adj i j ∨
      (i = e.succ ∧ j = e.castSucc) ∨ (i = e.castSucc ∧ j = e.succ) := by
  obtain ⟨i, rfl⟩ := (cyclePathOrder e).surjective i
  obtain ⟨j, rfl⟩ := (cyclePathOrder e).surjective j
  have hcycle : (cycleGraph (n + 3)).Adj (cyclePathOrder e i) (cyclePathOrder e j) ↔
      (cycleGraph (n + 3)).Adj i j := cycle_adj_shift_iff e.succ i j
  have hpath : (cycleDeletedPath e).Adj (cyclePathOrder e i) (cyclePathOrder e j) ↔
      (pathGraph (n + 3)).Adj i j := by
    change (pathGraph (n + 3)).Adj ((cyclePathOrder e).symm _) ((cyclePathOrder e).symm _) ↔ _
    simp only [Equiv.symm_apply_apply]
  rw [hcycle, hpath, ← cyclePathOrder_zero e, ← cyclePathOrder_last e]
  simp only [Equiv.apply_eq_iff_eq, cycle_adj_path_or_wrap]

theorem cycleDeletedPath_le (e : Fin (n + 2)) :
    cycleDeletedPath e ≤ cycleGraph (n + 3) :=
  fun {i j} h ↦ (cycle_adj_deletedPath_or_edge e i j).mpr (Or.inl h)

theorem cycleDeletedPath_isAcyclic (e : Fin (n + 2)) : (cycleDeletedPath e).IsAcyclic :=
  (cycleDeletedPathIso e).isAcyclic_iff.mpr (isAcyclic_pathGraph _)

theorem cycleDeletedPath_preconnected (e : Fin (n + 2)) : (cycleDeletedPath e).Preconnected := by
  exact (cycleDeletedPathIso e).preconnected_iff.mpr (preconnected_pathGraph _)

theorem cycle_pinned_edge_adj : (cycleGraph (n + 3)).Adj 0 (Fin.last (n + 2)) :=
  (cycle_adj_path_or_wrap _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private def cycleShift (u : Fin (n + 3)) : cycleGraph (n + 3) ≃g cycleGraph (n + 3) where
  toEquiv := Equiv.addRight u
  map_rel_iff' := cycle_adj_shift_iff u _ _

private def cycleReflection : cycleGraph (n + 3) ≃g cycleGraph (n + 3) where
  toEquiv := Equiv.neg _
  map_rel_iff' := by
    intro i j
    change (cycleGraph (n + 3)).Adj (-i) (-j) ↔ (cycleGraph (n + 3)).Adj i j
    have h (x y : Fin (n + 3)) : -x - -y = y - x := by abel
    simpa only [cycleGraph_adj, h] using
      (or_comm : j - i = 1 ∨ i - j = 1 ↔ i - j = 1 ∨ j - i = 1)

/-- Rotations and reflection carry the two wrap endpoints to any specified
ordered edge of the cycle. -/
theorem cycleGraph_exists_automorphism_pins {u v : Fin (n + 3)}
    (huv : (cycleGraph (n + 3)).Adj u v) :
    ∃ e : cycleGraph (n + 3) ≃g cycleGraph (n + 3), e 0 = u ∧ e (Fin.last (n + 2)) = v := by
  have hlast : (Fin.last (n + 2) : Fin (n + 3)) = -1 :=
    eq_neg_of_add_eq_zero_left cycle_last_add_one
  rcases cycleGraph_adj.mp huv with hl | hr
  · refine ⟨cycleShift u, zero_add _, ?_⟩
    change Fin.last (n + 2) + u = v
    rw [hlast, neg_add_eq_sub]
    exact (sub_eq_iff_eq_add'.mp hl) ▸ (add_sub_cancel_right v 1)
  · refine ⟨cycleReflection.trans (cycleShift u), ?_, ?_⟩
    · change -(0 : Fin (n + 3)) + u = u
      simp
    · change -Fin.last (n + 2) + u = v
      rw [hlast, neg_neg]
      exact (add_comm 1 u).trans (sub_eq_iff_eq_add'.mp hr).symm

/-- The pinned wrap edge is present in each comparison path. -/
theorem cycleDeletedPath_pinned_edge_adj (e : Fin (n + 2)) :
    (cycleDeletedPath e).Adj 0 (Fin.last (n + 2)) := by
  rcases (cycle_adj_deletedPath_or_edge e 0 (Fin.last (n + 2))).mp cycle_pinned_edge_adj with
    hp | ⟨hi, _⟩ | ⟨hi, hj⟩
  · exact hp
  · have hi' := congrArg Fin.val hi
    simp only [Fin.val_zero, Fin.val_succ] at hi'
    omega
  · have hj' := congrArg Fin.val hj
    have hi' := congrArg Fin.val hi
    simp only [Fin.val_last, Fin.val_succ] at hj'
    simp only [Fin.val_zero, Fin.val_castSucc] at hi'
    omega

/-- An unpinned edge joins consecutive vertices in the natural order of the cycle. -/
theorem cycle_unpinned_edge_adj (e : Fin (n + 2)) :
    (cycleGraph (n + 3)).Adj e.castSucc e.succ := by
  apply pathGraph_le_cycleGraph
  exact pathGraph_adj.mpr (Or.inl rfl)

/-- The vertices of a revealed color on a cycle are incident to twice as many
edges, except for an incidence at the pinned wrap edge. -/
theorem cycle_incident_unpinned_card {C : Type*} [DecidableEq C]
    (σ : (cycleGraph (n + 3)).Coloring C) (c : C) :
    ({e : Fin (n + 2) | σ e.castSucc = c ∨ σ e.succ = c} : Finset (Fin (n + 2))).card +
        (if σ 0 = c ∨ σ (Fin.last (n + 2)) = c then 1 else 0) =
      2 * ({v : Fin (n + 3) | σ v = c} : Finset (Fin (n + 3))).card := by
  classical
  let g := fun v : Fin (n + 3) ↦ if σ v = c then (1 : ℕ) else 0
  have hende (e : Fin (n + 2)) : σ e.castSucc ≠ σ e.succ := σ.valid (cycle_unpinned_edge_adj e)
  have hwrap : σ 0 ≠ σ (Fin.last (n + 2)) := σ.valid cycle_pinned_edge_adj
  have hpoint (i j : Fin (n + 3)) (hne : σ i ≠ σ j) :
      (if σ i = c ∨ σ j = c then 1 else 0) = g i + g j := by
    by_cases hi : σ i = c <;> by_cases hj : σ j = c <;> simp_all [g]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hs (e : Fin (n + 2)) :
      (if σ e.castSucc = c ∨ σ e.succ = c then 1 else 0) = g e.castSucc + g e.succ :=
    hpoint _ _ (hende e)
  rw [hpoint _ _ hwrap]
  simp only [hs, Finset.sum_add_distrib]
  change (∑ e : Fin (n + 2), g e.castSucc) + (∑ e : Fin (n + 2), g e.succ) +
      (g 0 + g (Fin.last (n + 2))) =
    2 * ∑ v, g v
  calc
    _ = ((∑ e : Fin (n + 2), g e.castSucc) + g (Fin.last (n + 2))) +
        (g 0 + ∑ e : Fin (n + 2), g e.succ) := by ac_rfl
    _ = _ := by
      rw [← Fin.sum_univ_castSucc (n := n + 2) g, ← Fin.sum_univ_succ (n := n + 2) g, two_mul]

end

end Papers.arxiv_2607_10119
