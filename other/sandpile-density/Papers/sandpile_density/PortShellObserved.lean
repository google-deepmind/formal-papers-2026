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

public import Papers.sandpile_density.PortShellBonds

/-!
# Measurability of induced attachments

The local bond prescription is a countable intersection of coordinate
events. The remaining condition is that the root reaches infinity while
avoiding the nonroots.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set MeasurableSpace

namespace Sandpile.Density.Shell

/-- The attachment event is measurable for any finite set of nonroots. -/
theorem measurable_inducedAttachment {d : ℕ} (r : Vertex d) (S : Finset (Vertex d)) :
    MeasurableSet (inducedAttachment r S) := by
  classical
  have : Countable (Bond d) := by unfold Bond; infer_instance
  have hfield : bondField (opens (I := Bond d)) univ ≤
      (inferInstance : MeasurableSpace (Bond d → Bool)) := by
    apply generateFrom_le
    rintro _ ⟨e, _, rfl⟩
    exact measurable_opens e
  have hreach : MeasurableSet (infiniteReach opens (S : Set (Vertex d))ᶜ r) :=
    hfield _ (measurable_infiniteReach opens _ univ r (fun _ _ _ _ _ _ => mem_univ _))
  let test (e : Bond d) : Set (Bond d → Bool) :=
    {ω | (∃ z ∈ e.val, z ∈ S) → (ω e = true ↔ e ∈ internal r S)}
  have htest (e : Bond d) : MeasurableSet (test e) := by
    by_cases ht : ∃ z ∈ e.val, z ∈ S
    · by_cases hi : e ∈ internal r S
      · simpa only [test, ht, true_implies, hi, iff_true, opens] using measurable_opens e
      · simpa only [test, ht, true_implies, hi, iff_false, opens, compl_ofPred]
          using (measurable_opens e).compl
    · have hfull : test e = univ := by
        ext ω
        exact iff_of_true (fun h => (ht h).elim) (mem_univ _)
      rw [hfull]
      exact MeasurableSet.univ
  have heq : inducedAttachment r S =
      (⋂ e, test e) ∩ infiniteReach opens (S : Set (Vertex d))ᶜ r := by
    ext ω
    simp only [inducedAttachment, mem_ofPred_eq, mem_inter_iff, mem_iInter, test]
  rw [heq]
  exact (MeasurableSet.iInter htest).inter hreach

end Sandpile.Density.Shell

end

end Papers.sandpile_density
