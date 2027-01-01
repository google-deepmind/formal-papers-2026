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

public import Papers.HeineShephard.Five.GridSamples

/-!
# The rational enumeration covers the geometric grid

Each grid choice has a code obtained by filtering the list of mesh
points. Coincident mesh points do not require a separate convention.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials RationalHulls MixedVolume Represented

namespace GridAlgorithm

variable {n d k : ℕ}

private theorem coordinate {q : ℚ} :
    q ∈ coordinateGrid 1 k ↔ ∃ z : Set.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
      q = ((k : ℚ) + 1)⁻¹ * (z.val : ℚ) := by
  rw [coordinateGrid, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨↑i.val - ((k + 1 : ℕ) : ℤ), by constructor <;> omega⟩, ?_⟩
    push_cast
    ring
  · rintro ⟨⟨z, hz⟩, rfl⟩
    have hu := hz.1
    have hv := hz.2
    refine ⟨⟨(z + ((k + 1 : ℕ) : ℤ)).toNat, by omega⟩, ?_⟩
    have he : (((z + ((k + 1 : ℕ) : ℤ)).toNat : ℕ) : ℚ) = ↑(z + ((k + 1 : ℕ) : ℤ)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [he]
    push_cast
    ring

theorem grid_vertices (d k : ℕ) :
    vertices (vertexGrid d 1 k) = grid d (k + 1) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    choose z hz using fun i => coordinate.mp ((mem_vertexGrid _).mp hq i)
    refine ⟨z, funext fun i => ?_⟩
    simp [realPoint, hz, latticePoint]
  · rintro ⟨z, rfl⟩
    let q (i : Fin d) : ℚ := ((k : ℚ) + 1)⁻¹ * ((z i).val : ℚ)
    refine ⟨q, (mem_vertexGrid _).mpr (fun i => coordinate.mpr ⟨z i, rfl⟩), ?_⟩
    ext i
    simp [q, realPoint, latticePoint]

theorem candidate_denominator {L : List (RationalPoint d)} (hL : L ∈ candidates d 1 k) :
    Denominator (k + 1) L := by
  intro x hx i
  have h := (mem_candidates _).mp hL
  obtain ⟨a, ha⟩ := coordinate.mp ((mem_vertexGrid _).mp (h.1.subset hx) i)
  refine ⟨a.val, ?_⟩
  rw [ha]
  push_cast
  rw [mul_inv_cancel_left₀ (by positivity)]

private theorem grid_list (B : GridHull d (k + 1)) :
    ∃ L ∈ candidates d 1 k, vertices L = B.val := by
  classical
  let L := (vertexGrid d 1 k).filter (fun x => realPoint x ∈ B.val)
  refine ⟨L, (mem_candidates _).mpr ⟨List.filter_sublist, ?_⟩, ?_⟩
  · simp [L, zero_mem_vertexGrid, realPoint_zero, B.property.2]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  · intro hx
    obtain ⟨v, hv, rfl⟩ := (show x ∈ vertices (vertexGrid d 1 k) by
      rw [grid_vertices]
      exact B.property.1 hx)
    exact ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hx⟩, rfl⟩

private theorem list_grid {L : List (RationalPoint d)} (hL : L ∈ candidates d 1 k) :
    ∃ B : GridHull d (k + 1), vertices L = B.val := by
  obtain ⟨hs, hz⟩ := (mem_candidates _).mp hL
  refine ⟨⟨vertices L, ?_, ⟨0, hz, realPoint_zero _⟩⟩, rfl⟩
  rw [← grid_vertices]
  exact Set.image_mono (show {x | x ∈ L} ⊆ _ from hs.subset)

theorem realizes_choice (a : GridChoice n d (k + 1)) :
    ∃ v : Dilations n d, ∃ L ∈ candidateTuples n d 1 k, ∀ α,
      (coefficient v k L α : ℝ) = coefficientMap a.tuple α := by
  choose L hL he using fun i => grid_list (a i).2
  let v (i : Fin n) := (a i).1
  have hz (i) := ((mem_candidates _).mp (hL i)).2
  have ht : tuple v L hz = a.tuple := by
    funext i
    apply congrArg (fun X : Body d => radius (v i) • X)
    apply SetLike.coe_injective
    exact congrArg (convexHull ℝ) (he i)
  refine ⟨v, L, (mem_candidateTuples _).mpr hL, fun α => ?_⟩
  rw [coefficient_correct v L hz (fun i => candidate_denominator (hL i)), ht]

theorem realizes_list (v : Dilations n d) {L : Lists n d}
    (hL : L ∈ candidateTuples n d 1 k) :
    ∃ a : GridChoice n d (k + 1), ∀ α,
      (coefficient v k L α : ℝ) = coefficientMap a.tuple α := by
  have h := (mem_candidateTuples _).mp hL
  choose B he using fun i => list_grid (h i)
  let a : GridChoice n d (k + 1) := fun i => (v i, B i)
  have hz (i) := ((mem_candidates _).mp (h i)).2
  have ht : tuple v L hz = a.tuple := by
    funext i
    apply congrArg (fun X : Body d => radius (v i) • X)
    apply SetLike.coe_injective
    exact congrArg (convexHull ℝ) (he i)
  refine ⟨a, fun α => ?_⟩
  rw [coefficient_correct v L hz (fun i => candidate_denominator (h i)), ht]

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
