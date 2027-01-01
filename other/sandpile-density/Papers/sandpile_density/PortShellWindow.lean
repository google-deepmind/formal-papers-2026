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

public import Papers.sandpile_density.PortShellPlacement
public import Papers.sandpile_density.PortShellCanonical
public import Papers.sandpile_density.PortShellTranslation

/-!
# Counting the attachments wholly inside a finite observation window

The frequency theorem counts translations at the actual root. The local
shape coordinates used for the finite check have a different origin.
Subtracting the local root converts the first convention into the second.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset

variable {d : ℕ}

noncomputable section

open scoped Classical in
/-- All displacements from the local root to a nonroot. -/
def AttachmentIndex.offsets (i : AttachmentIndex d) : Finset (Vertex d) :=
  i.nonroots.image (fun z => z + -i.root)

open scoped Classical in
/-- The attachment event with root at the origin. -/
def AttachmentIndex.atOrigin (i : AttachmentIndex d) : Set (Bond d → Bool) :=
  inducedAttachment 0 i.offsets

open scoped Classical in
theorem AttachmentIndex.prob_atOrigin (i : AttachmentIndex d) (p : unitInterval) :
    (iidBonds (Bond d) p).real i.atOrigin =
      (iidBonds (Bond d) p).real (inducedAttachment i.root i.nonroots) := by
  simpa only [add_neg_cancel, atOrigin, offsets] using
    induced_probability_translate p (-i.root) i.root i.nonroots

open scoped Classical in
/-- The shifted configuration tests the event at the actual root.
The ambient window and all translated sites enter separately. -/
def completeSites (ω : Bond d → Bool) (W : Finset (Vertex d)) (i : AttachmentIndex d) :
    Set (Vertex d) :=
  {x | configTranslate (-x) ω ∈ i.atOrigin ∧ x ∈ W ∧ ∀ y ∈ i.offsets, x + y ∈ W}

open scoped Classical in
theorem finite_completeSites (ω : Bond d → Bool) (W : Finset (Vertex d)) (i : AttachmentIndex d) :
    (completeSites ω W i).Finite :=
  W.finite_toSet.subset fun _ h => h.2.1

open scoped Classical in
/-- Every qualifying root contributes its own translated placement. -/
def completePlacements (ω : Bond d → Bool) (W : Finset (Vertex d)) :
    Finset (AttachmentIndex d × Vertex d) :=
  univ.biUnion fun i => (finite_completeSites ω W i).toFinset.image (fun x => (i, x-i.root))

open scoped Classical in
theorem mem_completePlacements {ω : Bond d → Bool} {W : Finset (Vertex d)}
    {j : AttachmentIndex d × Vertex d} (hj : j ∈ completePlacements ω W) :
    ω ∈ inducedAttachment (j.1.root + j.2) (j.1.nonroots.image (fun z => z + j.2)) ∧
      insert (j.1.root + j.2) (j.1.nonroots.image (fun z => z + j.2)) ⊆ W := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ho, hw, hrest⟩ := (Set.Finite.mem_toFinset (finite_completeSites ω W i)).mp hx
  have hr : i.root + (x - i.root) = x := by abel
  have hs : i.offsets.image (fun y => y + x) = i.nonroots.image (fun z => z + (x - i.root)) := by
    rw [AttachmentIndex.offsets, Finset.image_image]
    congr 1
    funext z
    rw [Function.comp_apply]
    abel
  change ω ∈ inducedAttachment (i.root + (x - i.root))
      (i.nonroots.image (fun z => z + (x - i.root))) ∧
    insert (i.root + (x-i.root)) (i.nonroots.image (fun z => z + (x - i.root))) ⊆ W
  rw [hr, ← hs]
  constructor
  · have hs' := (inducedAttachment_translate x 0 i.offsets (configTranslate (-x) ω)).mpr ho
    have hc : configTranslate x (configTranslate (-x) ω) = ω := by
      simpa only [neg_neg] using configTranslate_cancel (-x) ω
    rwa [hc, zero_add] at hs'
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [add_comm]
    exact hrest y hy

open scoped Classical in
/-- Exact conversion of a finite gain sum into a weighted sum of complete
root counts. -/
theorem sum_completePlacements (ω : Bond d → Bool) (W : Finset (Vertex d))
    (weight : AttachmentIndex d → ℕ) :
    (∑ j ∈ completePlacements ω W, weight j.1) =
      ∑ i : AttachmentIndex d, weight i * (completeSites ω W i).ncard := by
  unfold completePlacements
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hinj : Function.Injective (fun x : Vertex d => (i, x-i.root)) := by
      intro x y he
      exact sub_left_injective (b := i.root) (congrArg Prod.snd he)
    rw [Finset.sum_image hinj.injOn]
    change (∑ _x ∈ (finite_completeSites ω W i).toFinset, weight i) =
      weight i * (completeSites ω W i).ncard
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hn : (↑(finite_completeSites ω W i).toFinset : Set (Vertex d)) = completeSites ω W i :=
      Set.Finite.coe_toFinset _
    rw [← Set.ncard_coe_finset, hn, Nat.cast_id]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwi
    obtain ⟨y, _, he⟩ := Finset.mem_image.mp hwj
    exact hij (congrArg Prod.fst he.symm)

end

end Sandpile.Density.Shell

end

end Papers.sandpile_density
