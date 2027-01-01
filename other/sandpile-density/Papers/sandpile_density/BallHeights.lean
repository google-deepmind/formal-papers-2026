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

public import Papers.sandpile_density.Foundations.OpenNeighbors
public import Papers.sandpile_density.Foundations.SandpileLeastAction

/-!
# The amount sent to an open neighbour

The upstream dynamics use a signed Laplacian. In the comparison with the
list-based model we need the exact change at a neighbour, including its
multiplicity. Each open bond contributes exactly one.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {x y : Site d}

theorem fire_apply_openAdj (η : Site d → ℤ) (h : OpenAdj ω y x) :
    fire ω x η y = η y + 1 := by
  have hm : x ∈ openNeighborFinset ω y := mem_openNeighborFinset.mpr h
  have he : laplacian ω (fun z => if z = x then (1 : ℤ) else 0) y =
      ∑ z ∈ openNeighborFinset ω y, (0 - if z = x then (1 : ℤ) else 0) := by
    rw [sum_openNeighborFinset, laplacian]
    simp only [ite_eq_right h.ne]
  rw [fire, Pi.sub_apply, he, Finset.sum_eq_single x]
  · simp
  · intro z _ hne
    simp [hne]
  · exact fun hn => False.elim (hn hm)

end SandpileBall

end

end Papers.sandpile_density
