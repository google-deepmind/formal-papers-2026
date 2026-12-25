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

public import Papers.sandpile_density.PortClusterMeans

/-!
# Counting open bonds by their endpoints

If both endpoints of every selected open bond lie in the box and percolate,
the open degrees of the percolating sites in the box count each selected
bond twice. Other open bonds can only increase the sum.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Sandpile.Density

open scoped Classical in
private theorem finite_incident_open {d : ℕ} (y : Site d) (ω : Shell.Bond d → Bool) :
    {e : Shell.Bond d | y ∈ e.val ∧ ω e = true}.Finite := by
  refine ((incidentBonds y).finite_toSet.image (shellBondEquiv d)).subset ?_
  intro e he
  obtain ⟨b, rfl⟩ := (shellBondEquiv d).surjective e
  refine ⟨b, ?_, rfl⟩
  have hy : y ∈ s(bondLo b, bondHi b) := he.1
  rw [Finset.mem_coe, mem_incidentBonds_iff]
  exact (Sym2.mem_iff.mp hy).imp Eq.symm Eq.symm

open scoped Classical in
private theorem count_both_endpoints {d : ℕ} (U : Finset (Site d)) (e : Shell.Bond d)
    (h : ∀ x ∈ e.val, x ∈ U) :
    (∑ y ∈ U, if y ∈ e.val then 1 else 0 : ℕ) = 2 := by
  obtain ⟨a, b, hab, i, hi, _⟩ := e.property
  have hne : a ≠ b := by rintro rfl; simp at hi
  have heq : U.filter (fun y => y ∈ e.val) = {a, b} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_right_of_imp (h y), hab, Sym2.mem_iff]
  rw [← Finset.card_filter, heq]
  simp [hne]

open scoped Classical in
/-- Every selected edge has two percolating endpoints in the box. -/
theorem cycleIncidence_bound {d : ℕ} (U : Finset (Site d)) (ω : Shell.Bond d → Bool)
    (E : Finset (Shell.Bond d))
    (h : ∀ e ∈ E, ω e = true ∧ ∀ x ∈ e.val,
      x ∈ U ∧ ω ∈ Shell.infiniteReach Shell.opens Set.univ x) :
    2 * E.card ≤ ∑ y ∈ U, if ω ∈ Shell.infiniteReach Shell.opens Set.univ y then
      {e : Shell.Bond d | y ∈ e.val ∧ ω e = true}.ncard else 0 := by
  calc
    2 * E.card = ∑ _e ∈ E, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ E, ∑ y ∈ U, if y ∈ e.val then 1 else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact (count_both_endpoints U e (fun x hx => ((h e he).2 x hx).1)).symm
    _ = ∑ y ∈ U, ∑ e ∈ E, if y ∈ e.val then 1 else 0 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : ω ∈ Shell.infiniteReach Shell.opens Set.univ y
      · rw [ite_eq_left hy, ← Finset.card_filter, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (finite_incident_open y ω)
        intro e he
        obtain ⟨heE, hye⟩ := Finset.mem_filter.mp he
        exact ⟨hye, (h e heE).1⟩
      · rw [ite_eq_right hy]
        exact le_of_eq (Finset.sum_eq_zero fun e he =>
          ite_eq_right (fun hye => hy ((h e he).2 y hye).2))

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
