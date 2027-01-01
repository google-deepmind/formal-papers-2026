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

public import Papers.sandpile_density.PortShellLoss
public import Papers.sandpile_density.PortExtremalGraph
public import Papers.sandpile_density.PortAttachments

/-!
# Local data for the height inequalities

The order of the last topplings determines which endpoint pays for each
edge. A site with all its neighbours inside the observed region also has
an exact balance equation there. The labels of a rooted shape connect the
lattice description with its reduced graph Laplacian.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Sandpile.Duality

variable {d : ℕ}

open scoped Classical in
/-- The consequences of a stable single-source run on a region away from
the source. Here `Z` is the subset that did not topple. -/
structure RunData (ω : Bond d → Bool) (U Z : Finset (Vertex d))
    (H F last : Vertex d → ℕ) : Prop where
  active : ∀ x ∈ U, x ∉ Z ↔ 0 < F x
  ordered : Set.InjOn last (↑(U \ Z) : Set (Vertex d))
  paid : ∀ x ∈ U \ Z, openDegreeOn ω ((U \ Z).filter (fun y => last x < last y)) x ≤ H x
  stable : ∀ x ∈ U, (∀ y, bondAdj ω x y → y ∈ U) → H x < openDegreeOn ω U x
  balance : ∀ x ∈ U, (∀ y, bondAdj ω x y → y ∈ U) →
    H x + F x * openDegreeOn ω U x = ∑ y ∈ U.filter (bondAdj ω x), F y

open scoped Classical in
/-- A labelling of the nonroots that identifies all internal edges and
the bonds to the root. -/
structure ShapeMap {n : ℕ} (G : Network (Fin n)) (r : Vertex d)
    (S : Finset (Vertex d)) (φ : Fin n → Vertex d) : Prop where
  root_out : r ∉ S
  inj : Function.Injective φ
  image : Finset.univ.image φ = S
  bonds : ∀ i j, G.bonds i j = if neighbor (φ i) (φ j) then 1 else 0
  exits : ∀ i, G.exits i = if neighbor (φ i) r then 1 else 0

end Sandpile.Density.Shell

end

end Papers.sandpile_density
