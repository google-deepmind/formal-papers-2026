module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.BallWindow
public import Papers.sandpile_density.BallShell
public import Papers.sandpile_density.BoxCounts
public import Papers.sandpile_density.Foundations.PercolationBasic

/-! # Counting internal edges with their positive coordinate labels

The lower endpoint and direction uniquely name an unordered bond. If the
bond is open and the lower endpoint lies in the infinite cluster, so does
the other endpoint. Both endpoints must lie in the same scaled window.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell shellBond readShell_apply shellBondEquiv)

namespace SandpileIntegration

private theorem box_direction_card {d : ℕ} (ω : Config d) (a b : Fin d → ℝ)
    (o : Site d) {n : ℕ} (hn : 0 < n) :
    internalBoxEdges ω a b n o =
      (Finset.univ.sigma fun i : Fin d =>
        (boxCluster ω a b o n).filter fun x =>
          x + unitVec i ∈ boxCluster ω a b o n ∧ ω (x, i) = true).card := by
  classical
  rw [internalBoxEdges, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_boxCluster hn]
  constructor
  · rintro ⟨⟨hx, hω⟩, h₁, h₂⟩
    have he : OpenAdj ω x (x + unitVec i) := ⟨i, Or.inl ⟨rfl, hω⟩⟩
    exact ⟨⟨hx, h₁⟩, ⟨mem_infiniteCluster_of_openAdj hx he, h₂⟩, hω⟩
  · rintro ⟨⟨hx, h₁⟩, ⟨_, h₂⟩, hω⟩
    exact ⟨⟨hx, hω⟩, h₁, h₂⟩

private theorem edge_labels_card {d : ℕ} (ω : Config d) (A : Finset (Site d))
    (label : Bond d ≃ Shell.Bond d) (η : Shell.Bond d → Bool)
    (he : ∀ (x : Site d) (i : Fin d), (label (x, i)).val = s(x, x + unitVec i))
    (hr : ∀ e : Bond d, η (label e) = ω e) :
    {e : Shell.Bond d | (∀ z ∈ e.val, z ∈ A) ∧ η e = true}.ncard =
      (Finset.univ.sigma fun i : Fin d =>
        A.filter fun x => x + unitVec i ∈ A ∧ ω (x, i) = true).card := by
  classical
  let E := Finset.univ.sigma fun i : Fin d =>
    A.filter fun x => x + unitVec i ∈ A ∧ ω (x, i) = true
  let O := {e : Shell.Bond d | (∀ z ∈ e.val, z ∈ A) ∧ η e = true}
  have hm (i : Fin d) (x : Site d) :
      (⟨i, x⟩ : Sigma (fun _ : Fin d => Site d)) ∈ E ↔ label (x, i) ∈ O := by
    simp only [E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      O, Set.mem_ofPred_eq, he, hr]
    constructor
    · rintro ⟨hx, hy, ho⟩
      refine ⟨?_, ho⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hx
      · exact hy
    · rintro ⟨h, ho⟩
      exact ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _), ho⟩
  rw [← Set.ncard_coe_finset]
  change O.ncard = (E : Set (Sigma (fun _ : Fin d => Site d))).ncard
  symm
  refine Set.ncard_congr (fun e _ => label (e.2, e.1)) ?_ ?_ ?_
  · rintro ⟨i, x⟩ hx
    exact (hm i x).mp hx
  · rintro ⟨i, x⟩ ⟨j, y⟩ _ _ h
    have hxy : (x, i) = (y, j) := label.injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    rfl
  · intro e he
    obtain ⟨⟨x, i⟩, h⟩ := label.surjective e
    exact ⟨⟨i, x⟩, (hm i x).mpr (h.symm ▸ he), h⟩

/-- The window estimate for positive edge labels counts the same internal
bonds as the finite lower bound on the grain mass. -/
theorem boxCluster_edges {d : ℕ} (ω : Config d) (a b : Fin d → ℝ) (o : Site d)
    {n : ℕ} (hn : 0 < n) :
    Shell.openEdgesOn ((readShell d).symm ω) (boxCluster ω a b o n) =
      internalBoxEdges ω a b n o := by
  rw [box_direction_card ω a b o hn]
  refine edge_labels_card ω (boxCluster ω a b o n) (shellBondEquiv d) ((readShell d).symm ω) ?_ ?_
  · intro x i
    rw [ball_unitVec]
    rfl
  · intro e
    change (readShell d).symm ω (shellBond e) = ω e
    rw [← readShell_apply ((readShell d).symm ω) e, MeasurableEquiv.apply_symm_apply]

end SandpileIntegration

end

end Papers.sandpile_density
