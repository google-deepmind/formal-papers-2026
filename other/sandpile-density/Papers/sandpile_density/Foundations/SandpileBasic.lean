module

/-
Copyright (c) 2026 Ahmed Bou-Rabee, Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee, Samuil Petkov
-/

/- Source paper attribution (adapted work):
Foundational lattice, bond percolation, ergodicity, and Abelian sandpile definitions
and lemmas adapted from Ahmed Bou-Rabee, "The sandpile on the supercritical percolation
cluster" (Apache-2.0),
https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7,
for the standalone formalization of Samuil Petkov, "Explicit Density Bounds for a
Single-Source Sandpile on the Infinite Percolation Cluster",
Hexagon 2612.02621v1 (2026), https://hexagonmath.org/2612.02621v1, CC BY 4.0.
-/

public import Papers.sandpile_density.Foundations.PercolationBasic

/-!
# The Abelian sandpile on the infinite cluster

Grains sit on the vertices of the infinite cluster `V = infiniteCluster ω`. A vertex `x ∈ V` with
at least `degree ω x` grains topples: it sends one grain along each open bond at `x`. Toppling `x`
changes a sandpile `η` into `η - laplacian ω (indicator of x)`.

A finite list of vertices is a sequence of legal topplings from `η` when each toppling is legal
for the sandpile produced by the earlier ones. If the resulting sandpile is stable on `V`, the
number of times each vertex topples is an odometer function of `η`. In the notation of the paper,
for `n` grains started at `o` the odometer function is `u_n` and the stabilization is
`η_n = n δ_o + Δ u_n`, where `laplacian ω u = -Δ u`.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ}

/-- The point mass `n δ_o`, as an integer-valued function. -/
def pointMass (o : Site d) (n : ℕ) : Site d → ℤ := fun x => if x = o then (n : ℤ) else 0

/-- The sandpile obtained from `η` by toppling `x` once. -/
def fire (ω : Config d) (x : Site d) (η : Site d → ℤ) : Site d → ℤ :=
  η - laplacian ω (fun y => if y = x then (1 : ℤ) else 0)

/-- A toppling at `x` is legal for `η` when `x` lies in the infinite cluster and carries at least
its degree in grains. -/
def CanFire (ω : Config d) (η : Site d → ℤ) (x : Site d) : Prop :=
  x ∈ infiniteCluster ω ∧ (degree ω x : ℤ) ≤ η x

/-- `IsLegalSequence ω η xs` holds when the vertices of `xs` can topple in this order starting
from `η`, each toppling being legal for the sandpile produced by the earlier ones. -/
def IsLegalSequence (ω : Config d) : (Site d → ℤ) → List (Site d) → Prop
  | _, [] => True
  | η, x :: xs => CanFire ω η x ∧ IsLegalSequence ω (fire ω x η) xs

/-- The number of times `x` topples in the list `xs`. -/
def firingCount (xs : List (Site d)) (x : Site d) : ℕ := xs.count x

/-- A sandpile is stable on the infinite cluster when every vertex there carries fewer grains
than its degree. -/
def IsStable (ω : Config d) (η : Site d → ℤ) : Prop :=
  ∀ x ∈ infiniteCluster ω, η x < degree ω x

/-- `u` is the odometer function of the sandpile started from `n` grains at `o`: it counts the
topplings of a legal sequence after which the sandpile `n δ_o - laplacian ω u` is stable on the
infinite cluster. -/
def IsOdometer (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ) : Prop :=
  ∃ xs : List (Site d), IsLegalSequence ω (pointMass o n) xs ∧
    IsStable ω (pointMass o n - laplacian ω (fun x => (firingCount xs x : ℤ))) ∧
    u = firingCount xs

/-- The stabilization `n δ_o - laplacian ω u` for the odometer function `u`. -/
def heights (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ) : Site d → ℤ :=
  pointMass o n - laplacian ω (fun x => (u x : ℤ))

end SandpileBall

end

end Papers.sandpile_density
