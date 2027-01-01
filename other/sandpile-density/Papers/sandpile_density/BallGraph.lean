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

public import Papers.sandpile_density.PortTip
public import Papers.sandpile_density.Foundations.OpenNeighbors
public import Papers.sandpile_density.Foundations.SandpileLegal
public import Mathlib.Data.Finset.Preimage
public import Papers.sandpile_density.Foundations.SandpileOneStep

/-!
# The firing graph on the infinite cluster

Restrict the neighbour finset of the transported open graph to sites in
the infinite cluster. Every open neighbour of such a site lies in the same
cluster, so the restriction preserves the degree.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ}

/-- The open neighbors of a site in the infinite cluster, viewed as a finite subset of the
infinite cluster. -/
noncomputable def tipNeighbors (ω : Config d) (x : ↥(infiniteCluster ω)) :
    Finset (↥(infiniteCluster ω)) :=
  (openNeighborFinset ω x.val).preimage Subtype.val Subtype.val_injective.injOn

theorem tipNeighbors_mem (ω : Config d) (x y : ↥(infiniteCluster ω)) :
    y ∈ (tipNeighbors ω x).toList ↔ OpenAdj ω x.val y.val := by
  rw [Finset.mem_toList, tipNeighbors, Finset.mem_preimage, mem_openNeighborFinset]

theorem tipNeighbors_image (ω : Config d) (x : ↥(infiniteCluster ω)) :
    (tipNeighbors ω x).image Subtype.val = openNeighborFinset ω x.val := by
  ext y
  rw [Finset.mem_image, mem_openNeighborFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (tipNeighbors_mem ω x z).mp (Finset.mem_toList.mpr hz)
  · intro h
    have hy : y ∈ infiniteCluster ω := mem_infiniteCluster_of_openAdj x.property h
    exact ⟨⟨y, hy⟩, Finset.mem_toList.mp ((tipNeighbors_mem ω x ⟨y, hy⟩).mpr h), rfl⟩

theorem tipNeighbors_degree (ω : Config d) (x : ↥(infiniteCluster ω)) :
    (tipNeighbors ω x).toList.length = degree ω x.val := by
  rw [Finset.length_toList, ← Finset.card_image_of_injective _ Subtype.val_injective,
    tipNeighbors_image]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, degree, bondIndicator] using
    sum_openNeighborFinset ω x.val (fun _ => (1 : ℕ))

theorem count_symmetric {α : Type*} [DecidableEq α] (adj : α → List α)
    (hn : ∀ x, (adj x).Nodup) (hs : ∀ x y, y ∈ adj x → x ∈ adj y) (x y : α) :
    (adj x).count y = (adj y).count x := by
  by_cases h : y ∈ adj x
  · rw [List.count_eq_one_of_mem (hn x) h, List.count_eq_one_of_mem (hn y) (hs x y h)]
  · rw [List.count_eq_zero.mpr h, List.count_eq_zero.mpr (mt (hs y x) h)]

/-- The locally finite graph used to run a sandpile on the infinite cluster. -/
noncomputable def tipGraph (ω : Config d) : Sandpile.Tip.Graph (↥(infiniteCluster ω)) where
  adj x := (tipNeighbors ω x).toList
  positive x := by rw [tipNeighbors_degree]; exact one_le_degree x.property
  symmetric := count_symmetric (fun x => (tipNeighbors ω x).toList)
    (fun _ => Finset.nodup_toList _)
    (fun x y h => (tipNeighbors_mem ω y x).mpr ((tipNeighbors_mem ω x y).mp h).symm)

theorem tipGraph_nodup (ω : Config d) (x : ↥(infiniteCluster ω)) :
    ((tipGraph ω).adj x).Nodup :=
  Finset.nodup_toList _

theorem tipGraph_mem (ω : Config d) (x y : ↥(infiniteCluster ω)) :
    y ∈ (tipGraph ω).adj x ↔ OpenAdj ω x.val y.val :=
  tipNeighbors_mem ω x y

theorem tipGraph_degree (ω : Config d) (x : ↥(infiniteCluster ω)) :
    ((tipGraph ω).adj x).length = degree ω x.val :=
  tipNeighbors_degree ω x

/-- Forgetting the subtype in the firing list recovers all open neighbours. -/
theorem tipGraph_neighbors (ω : Config d) (x : ↥(infiniteCluster ω)) :
    ((tipGraph ω).adj x).toFinset.image Subtype.val = openNeighborFinset ω x.val := by
  change (tipNeighbors ω x).toList.toFinset.image Subtype.val = _
  rw [Finset.toList_toFinset, tipNeighbors_image]

end SandpileBall

end

end Papers.sandpile_density
