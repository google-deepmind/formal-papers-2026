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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The lattice `ℤ^d`

Sites of the lattice are functions `Fin d → ℤ`. A nearest-neighbor bond is recorded by its
lower endpoint `x` and its direction `i`; it joins `x` and `x + eᵢ`. This indexing gives each
bond exactly one name.

Sites are placed in Euclidean space `EuclideanSpace ℝ (Fin d)` by `toEuclidean`, so that
distances, balls and Hausdorff distances refer to the Euclidean norm.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- A nearest-neighbor bond of `ℤ^d`. The pair `(x, i)` is the bond joining `x` and `x + eᵢ`. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- Euclidean space `ℝ^d`, in which the scaled sites live. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The unit vector `eᵢ` of `ℤ^d`. -/
def unitVec (i : Fin d) : Site d := Pi.single i 1

/-- The point of `ℝ^d` with the same coordinates as a site. -/
noncomputable def toEuclidean (x : Site d) : Space d := WithLp.toLp 2 (fun i => (x i : ℝ))

@[simp]
lemma toEuclidean_apply (x : Site d) (i : Fin d) : toEuclidean x i = (x i : ℝ) := rfl

lemma toEuclidean_sub (x y : Site d) : toEuclidean (x - y) = toEuclidean x - toEuclidean y := by
  ext i
  simp

lemma toEuclidean_add (x y : Site d) : toEuclidean (x + y) = toEuclidean x + toEuclidean y := by
  ext i
  simp

@[simp]
lemma toEuclidean_zero : toEuclidean (0 : Site d) = 0 := by
  ext i
  simp

lemma toEuclidean_injective : Function.Injective (toEuclidean (d := d)) := by
  intro x y h
  funext i
  have := congrArg (fun v : Space d => v i) h
  simpa using this

lemma unitVec_ne_zero (i : Fin d) : unitVec i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unitVec] at this

lemma add_unitVec_ne_self (x : Site d) (i : Fin d) : x + unitVec i ≠ x := by
  intro h
  exact unitVec_ne_zero i (by simpa using h)

end SandpileBall

end

end Papers.sandpile_density
