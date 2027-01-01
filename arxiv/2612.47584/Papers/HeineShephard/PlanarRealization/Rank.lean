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

public import Papers.HeineShephard.PlanarRealization.Width

/-!
# The number of columns and oriented edge directions

The rank controls the number of positive columns before padding. Conversely
a supplied factorisation needs only two extra edge directions, even when it
has more columns than the uniform bound. A zero matrix needs no directions.
-/

@[expose] public section

namespace Papers.HeineShephard.Planar

open VolumePolynomials VolumePolynomials.PolytopeGeometry MeasureTheory
open scoped Pointwise

variable {n k : ℕ} {B : Mat n}

/-- Pass the given number of columns to the two boundary tracks. -/
theorem PositiveGram.polygon (h : PositiveGram B k) : PolygonWitness B (k + 2) := by
  obtain ⟨l, hl, ⟨D⟩⟩ := h.states
  obtain ⟨a, b, hab, ⟨P⟩⟩ := D.boundary
  exact P.polygonWitness (by omega)

/-- Theorem 3.1, with the quotient orders and no unused columns. -/
theorem positiveGram_iff (hn : 0 < n) (hb : B.IsSymm) (hne : B ≠ 0) :
    IsMixedArea B ↔ ∃ k : ℕ, 0 < k ∧ k ≤ (B.rank + 2).choose 2 - 2 ∧ PositiveGram B k := by
  constructor
  · intro hm
    obtain ⟨_, _, ⟨D⟩⟩ := ((ordered_gram_criterion hn hb).mp hm).states
    obtain ⟨k, hk, ⟨D'⟩⟩ := D.compress hne
    have hpos := D'.exists_slot hne
    have hr : 0 < B.rank := by
      by_contra! h
      rw [show B.rank = 0 by omega, show N 0 = 0 from rfl] at hk
      omega
    refine ⟨k, hpos, ?_, D'.positiveGram hne⟩
    change k ≤ R B.rank - 2
    rw [← N_add_two hr]
    omega
  · rintro ⟨_, _, _, h⟩
    obtain ⟨K, hK, _, _⟩ := h.polygon
    exact ⟨K, hK⟩

/-- All bodies can be singletons when the matrix vanishes, also for an empty tuple. -/
theorem polygon_zero (n : ℕ) : PolygonWitness (0 : Mat n) 0 := by
  refine ⟨fun _ => 0, ?_, fun _ => IsFiniteHull.zero, ∅, le_rfl, ?_⟩
  · intro t _
    suffices h : 0 = (volume (0 : Set (Space 2))).toReal by
      simpa [quad, volumeFunction, weightedSum, bodyVolume, Measure.real] using h
    change 0 = (volume {(0 : Space 2)}).toReal
    simp
  · rintro i d _ ⟨p, hp, q, hq, hpq, _⟩
    change p ∈ ({0} : Set (Space 2)) at hp
    change q ∈ ({0} : Set (Space 2)) at hq
    exact (hpq ((Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm)).elim

end Papers.HeineShephard.Planar
