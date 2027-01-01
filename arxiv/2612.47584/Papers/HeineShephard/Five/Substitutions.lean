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

public import Papers.HeineShephard.Five.GridTests
public import Papers.HeineShephard.Five.FiniteCriterion
public import Papers.HeineShephard.Five.IntegerVolume

/-!
# Computing the finite substitutions

A tuple of integer weights of total size at most d is split between
the input bodies and the tests. The weighted tests remain integral.
The volume routine works also for the zero tuple.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open Approximation.Program RationalHulls

/-- All substitutions of total weight at most d, without repeats. -/
def samples (n d : ℕ) : Listing (Sample n d) :=
  Listing.subtype (selections (fun _ : Fin n => List.range (d + 1)))
    (fun z => ∑ i, z i ≤ d) (fun z => decide ((List.ofFn z).sum ≤ d)) (by
      intro z
      simp only [mem_selections, List.mem_range, List.sum_ofFn, decide_eq_true_eq]
      exact and_iff_right_of_imp (fun h i => Nat.lt_succ_of_le ((Finset.single_le_sum (f := z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)))

/-- Scale a point list by an integer factor. -/
def dilate (t : ℕ) (L : List (Fin d → ℤ)) := L.map fun x => (t : ℤ) • x

theorem intHull_dilate (t : ℕ) (L : List (Fin d → ℤ)) :
    intHull (dilate t L) = (t : ℝ) • intHull L := by
  unfold intHull
  rw [← convexHull_smul]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, ⟨z, hz, rfl⟩, by ext i; simp⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(t : ℤ) • z, List.mem_map.mpr ⟨z, hz, rfl⟩, by ext i; simp⟩

/-- Integer vertices of the weighted test at one substitution. -/
def samplePoints (d s : ℕ) (z : Sample (n + (arrays d s).length) d) : List (Fin d → ℤ) :=
  sumList (fun i => dilate (z.val (Fin.natAdd n i)) (testPoints d s i))
    (List.finRange (arrays d s).length)

/-- The weighted test used by the geometrical criterion. -/
noncomputable def sampleBody (d s : ℕ) (z : Sample (n + (arrays d s).length) d) : Body d :=
  weightedSum (testBody d s) (fun i => (z.val (Fin.natAdd n i) : ℝ))

private theorem weighted_hull (K : Fin m → Body d) (L : Fin m → List (Fin d → ℤ))
    (h : ∀ i, (K i : Set (Space d)) = intHull (L i)) (y : Fin m → ℕ) :
    (weightedSum K (fun i => (y i : ℝ)) : Set (Space d)) =
      intHull (sumList (fun i => dilate (y i) (L i)) (List.finRange m)) := by
  rw [weightedSum, coe_sum_body, intHull_sumList]
  rw [show List.finRange m = (Listing.fin m).items from rfl, Listing.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ConvexBody.coe_smul, intHull_dilate, h]

theorem sampleBody_eq (z : Sample (n + (arrays d s).length) d) :
    (sampleBody d s z : Set (Space d)) = intHull (samplePoints d s z) :=
  weighted_hull (testBody d s) (testPoints d s) (fun i => testBody_eq i)
    (fun i => z.val (Fin.natAdd n i))

theorem samplePoints_nonempty (z : Sample (n + (arrays d s).length) d) :
    samplePoints d s z ≠ [] := by
  have hn := (sampleBody d s z).nonempty
  rw [sampleBody_eq] at hn
  intro he
  simp [intHull, he] at hn

theorem sampleBody_test (hd : 0 < d) (hs : 0 < s) (z : Sample (n + (arrays d s).length) d) :
    (gridFan d hs).IsTest (sampleBody d s z) :=
  Fan.IsTest.weighted (testBody_spanning hd hs).test (fun _ => Nat.cast_nonneg _)

theorem sampleVolume (z : Sample (n + (arrays d s).length) d) :
    (integerVolume (samplePoints d s z) : ℝ) = bodyVolume (sampleBody d s z) := by
  rw [integerVolume_correct (samplePoints_nonempty z)]
  exact congrArg volume.real (sampleBody_eq z).symm

end GridAlgorithm

end Papers.HeineShephard.Comparison

end
