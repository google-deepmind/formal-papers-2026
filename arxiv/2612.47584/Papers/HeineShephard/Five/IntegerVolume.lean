/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.ExactVolume

/-!
# The volume of an integer convex hull

The list need only be nonempty. This allows faces in affine spaces
disjoint from the origin.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials RationalHulls MixedVolume Represented

namespace GridAlgorithm

variable {n d k : ℕ}

/-- Compute the ambient volume of the hull of integer points. -/
def integerVolume (L : List (Fin d → ℤ)) : ℚ :=
  exactVolume 1 (L.map fun x i => (x i : ℚ))

theorem integerVolume_correct {L : List (Fin d → ℤ)} (hL : L ≠ []) :
    (integerVolume L : ℝ) = volume.real (convexHull ℝ (latticeCast d '' {x | x ∈ L})) := by
  let f (x : Fin d → ℤ) := fun i => (x i : ℚ)
  have he (x : Fin d → ℤ) : realPoint (f x) = latticeCast d x := by
    ext i
    simp [realPoint, f]
  have hv : vertices (L.map f) = latticeCast d '' {x | x ∈ L} := by
    ext y
    simp [vertices, he, Set.mem_image]
  have ha : Denominator 1 (L.map f) := by
    intro x hx i
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨y i, by simp [f]⟩
  rw [integerVolume, exactVolume_correct one_pos ha (by simpa using hL), hull, hv]

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
