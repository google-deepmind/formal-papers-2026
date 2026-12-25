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

public import Papers.sandpile_density.BallGraph
public import Papers.sandpile_density.BallHeights

/-!
# From a legal lattice firing list to a typed run

We restrict to sites of the infinite cluster. The list graph has no isolated
vertices and has one occurrence of each open neighbour. One legal lattice
firing agrees with the natural-valued update on this graph. Induction on
the legal list therefore preserves the full odometer and all the heights.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}

private theorem fire_nodup {α : Type*} [DecidableEq α] (G : Sandpile.Tip.Graph α)
    (h : α → ℕ) (x y : α) (hn : (G.adj x).Nodup) :
    Sandpile.Tip.fire G h x y =
      (h y - if y = x then (G.adj x).length else 0) +
        if y ∈ G.adj x then 1 else 0 := by
  by_cases hm : y ∈ G.adj x
  · rw [Sandpile.Tip.fire, List.count_eq_one_of_mem hn hm, ite_eq_left hm]
  · rw [Sandpile.Tip.fire, List.count_eq_zero.mpr hm, ite_eq_right hm]

private theorem tip_fire (x : ↥(infiniteCluster ω)) {η : Site d → ℤ}
    (hη : ∀ y, 0 ≤ η y) :
    (fun y : ↥(infiniteCluster ω) => (fire ω x.val η y.val).toNat) =
      Sandpile.Tip.fire (tipGraph ω) (fun y => (η y.val).toNat) x := by
  funext y
  have h0 := hη y.val
  rw [fire_nodup _ _ _ _ (tipGraph_nodup ω x), tipGraph_degree]
  by_cases hy : y = x
  · subst y
    have hn : x ∉ (tipGraph ω).adj x :=
      fun hm => ((tipGraph_mem ω x x).mp hm).ne rfl
    rw [fire_apply_self, ite_eq_left rfl, ite_eq_right hn]
    omega
  · have hy' : y.val ≠ x.val := fun h => hy (Subtype.ext h)
    rw [ite_eq_right hy, Nat.sub_zero]
    split
    · rename_i hm
      rw [fire_apply_openAdj η ((tipGraph_mem ω x y).mp hm).symm]
      omega
    · rename_i hm
      have ha : ¬ OpenAdj ω y.val x.val := fun h => hm ((tipGraph_mem ω x y).mpr h.symm)
      rw [fire_apply_of_ne_of_not_openAdj η hy' ha, Nat.add_zero]

private theorem tip_bump (xs : List (Site d)) (x : ↥(infiniteCluster ω)) :
    (fun y : ↥(infiniteCluster ω) => firingCount (xs ++ [x.val]) y.val) =
      Sandpile.Tip.bump (fun y => firingCount xs y.val) x := by
  funext y
  simp only [firingCount, List.count_append, List.count_singleton, beq_iff_eq,
    Sandpile.Tip.bump, Subtype.val_inj]
  simp only [eq_comm (a := x) (b := y)]

/-- A legal list with its original length, final heights and counts. -/
theorem IsLegalSequence.tip_run {η : Site d → ℤ} {xs : List (Site d)}
    (hxs : IsLegalSequence ω η xs) (hη : ∀ y, 0 ≤ η y) :
    Sandpile.Tip.Run (tipGraph ω) (fun y => (η y.val).toNat)
      (fun y => (finalConfig ω η xs y.val).toNat)
      (fun y => firingCount xs y.val) xs.length := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [finalConfig_nil, firingCount_nil]
    exact .initial
  | append_singleton xs x ih =>
    obtain ⟨hl, hx⟩ := isLegalSequence_append_singleton.mp hxs
    let a : ↥(infiniteCluster ω) := ⟨x, hx.1⟩
    have hlegal : ((tipGraph ω).adj a).length ≤ (finalConfig ω η xs x).toNat := by
      rw [tipGraph_degree]
      change degree ω x ≤ _
      have h := hx.2
      omega
    rw [finalConfig_append, finalConfig_singleton, List.length_append, List.length_singleton]
    change Sandpile.Tip.Run (tipGraph ω) (fun y => (η y.val).toNat)
      (fun y => (fire ω a.val (finalConfig ω η xs) y.val).toNat)
      (fun y => firingCount (xs ++ [a.val]) y.val) (xs.length + 1)
    rw [tip_fire a (hl.finalConfig_nonneg hη), tip_bump xs a]
    exact .step (ih hl) a hlegal

/-- The upstream odometer gives a legal run from exactly n grains at the origin o. -/
theorem IsOdometer.tip_run (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) :
    ∃ t, Sandpile.Tip.Run (tipGraph ω) (fun x => if x = ⟨o, ho⟩ then n else 0)
      (fun x => (heights ω o n u x.val).toNat) (fun x => u x.val) t := by
  obtain ⟨xs, hl, _, rfl⟩ := hu
  have hi : (fun x : ↥(infiniteCluster ω) => (pointMass o n x.val).toNat) =
      (fun x => if x = (⟨o, ho⟩ : ↥(infiniteCluster ω)) then n else 0) := by
    funext x
    simp [pointMass, Subtype.ext_iff, apply_ite Int.toNat]
  refine ⟨xs.length, ?_⟩
  rw [← hi, heights_firingCount]
  exact hl.tip_run (pointMass_nonneg o n)

/-- Stability on the infinite cluster is exactly the required bound on each typed site. -/
theorem IsOdometer.tip_stable (hu : IsOdometer ω o n u) :
    Sandpile.Tip.Stable (tipGraph ω) (fun x => (heights ω o n u x.val).toNat) := by
  intro x
  rw [tipGraph_degree]
  change (heights ω o n u x.val).toNat < degree ω x.val
  have h := hu.heights_lt_degree x.property
  have hn := hu.heights_nonneg x.val
  omega

end SandpileBall

end

end Papers.sandpile_density
