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

public import Papers.HeineShephard.Five.IntegralTests
public import Papers.HeineShephard.Five.Grid

/-!
# Quantitative bounds for the integer arrangement

Each generator contributes at most 2s in every coordinate. Bounding
the whole zonotope by this sum allows a polynomial enumeration of
its lattice points in fixed dimension.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

theorem lattice_card (d s : ℕ) : Fintype.card (LatticeBox d s) = (2 * s + 1) ^ d := by
  rw [Fintype.card_fun, Fintype.card_Icc, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

variable {H : ℕ}

theorem mem_lattice_box {x : Space d} (hi : x ∈ range (latticeCast d))
    (hb : ∀ i, |x i| ≤ H) : ∃ v : LatticeBox d H, latticePoint v = x := by
  obtain ⟨z, rfl⟩ := hi
  have h (i) : |z i| ≤ (H : ℤ) := by
    have := hb i
    rw [latticeCast_apply] at this
    exact_mod_cast this
  exact ⟨fun i => ⟨z i, abs_le.mp (h i)⟩, rfl⟩

/-- A radius for the level-s zonotope before projection. -/
def gridRadius (d s : ℕ) := (2 * (2 * s) + 1) ^ d * (2 * s)

private theorem axis_bound (z : LatticeBox d (2 * s)) :
    BoundedHull (axis d s z : Set (Space d)) (2 * s) := by
  change BoundedHull (segment ℝ (-latticePoint z) (latticePoint z)) _
  rw [← convexHull_pair]
  have hi : latticePoint z ∈ range (latticeCast d) := ⟨fun j => (z j).val, rfl⟩
  have hb (j) : |latticePoint z j| ≤ ((2 * s : ℕ) : ℝ) := by
    unfold latticePoint
    exact_mod_cast abs_le.mpr (z j).property
  refine BoundedHull.of_vertices ((finite_singleton _).insert _) ?_ ?_
  · rintro _ (rfl | h)
    · exact ⟨-(fun j => (z j).val), map_neg _ _⟩
    · exact (mem_singleton_iff.mp h).symm ▸ hi
  · rintro _ (rfl | h) j
    · rw [Pi.neg_apply, abs_neg]
      exact hb j
    · rw [mem_singleton_iff.mp h]
      exact hb j

theorem grid_sum_bound (d s : ℕ) :
    BoundedHull ((∑ z, axis d s z : Body d) : Set (Space d)) (gridRadius d s) := by
  rw [coe_sum_body]
  simpa only [gridRadius, Finset.sum_const, Finset.card_univ, smul_eq_mul, lattice_card] using
    BoundedHull.sum (fun z => (axis d s z : Set (Space d))) (fun _ => 2 * s)
      (axis_bound (s := s)) Finset.univ

theorem grid_bound (hs : 0 < s) :
    BoundedHull ((gridFan d hs).body : Set (Space d)) (gridRadius d s) :=
  grid_sum_bound d s

/-- Column count of the summand system after padding. -/
def testCount (d s : ℕ) :=
  let n := (2 * gridRadius d s + 1) ^ d
  n * d + n * d + (1 + n * (n * n))

/-- Bit bound for the spanning family's integer vertex coordinates. -/
def gridBits (d s : ℕ) :=
  SummandRows.testBits ((2 * gridRadius d s + 1) ^ d) d (gridRadius d s)

end Papers.HeineShephard.Comparison

end

end
