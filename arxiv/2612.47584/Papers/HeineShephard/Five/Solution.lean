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

public import Papers.HeineShephard.Five.Assemble
public import Papers.HeineShephard.Five.Dominating

/-!
# Extracting the polytopes from a solution

Before rounding, the i-th body is exactly the convex hull of the point
columns in the i-th block. The radius used to round that body is its own
sum of widths, including zero for a singleton.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials PolytopeGeometry Approximation.Program

namespace GridAlgorithm

variable {n d s : ℕ}

/-- The output of Theorem 2(i) from any given solution of the generated
system. The intermediate polytopes come from the supplied points. The
output polytopes have vertices on the individually scaled grids. -/
theorem extract_polytopes (hd : 0 < d) (hs : 0 < s)
    {x : Column n d (levelData n d s).dim → ℝ} (hx : Rows.Holds x (system n d s)) :
    ∃ (K : Fin n → Body d) (B : Fin n → GridHull d s),
      (∀ i, (K i : Set (Space d)) = convexHull ℝ (range (position x i))) ∧
      let P := fun i => widthSum (K i) • (B i).body
      (∀ i, K i ≤ P i) ∧ (∀ i, P i ≤ K i + (widthSum (K i) / s) • coordinateCube d) ∧
      (∀ i, IsFiniteHull (P i : Set (Space d))) ∧
      coefficients x ≤ coefficientMap P ∧ bodyVolume (∑ i, P i) ≤ (1 + 4 * (d : ℝ)^2 / s)^d := by
  obtain ⟨h⟩ := levelData_valid n hd hs
  obtain ⟨hc, hv, ha, he⟩ := (h.rows_iff x).mp hx
  let K := fun i => retained (h.vertices x i)
  have hw : Witness (gridFan d hs) K (coefficients x) :=
    ⟨hc, fun i => hv.zero i ▸ mem_retained (h.vertices x i) none,
      hv.inner, ((testBody_spanning hd hs).hasComparison_iff _ _).mpr
        ⟨_, ha, fun z hz => he ⟨z, hz⟩⟩⟩
  obtain ⟨B, hl, hu, hm, hb⟩ := hw.round (fun i => widthSum (K i)) (fun _ => le_rfl)
    zero_le_one (by rw [one_mul, widthSum_sum])
  rw [one_mul] at hb
  refine ⟨K, B, fun i => ?_, hl, hu, fun i => ?_, hm, hb⟩
  · change convexHull ℝ (range (position x i ∘ h.label)) = _
    rw [h.label.surjective.range_comp]
  · exact (((B i).test hs).smul (widthSum_nonneg (K i))).finite

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
