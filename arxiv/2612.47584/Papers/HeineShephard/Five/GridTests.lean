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

public import Papers.HeineShephard.Five.KernelList
public import Papers.HeineShephard.Five.ZonotopeList

/-!
# Computing the spanning test polytopes of §5.3

The lattice zonotope supplies the integral input to the summand system.
Its nonnegative kernel is spanned by the computed arrays. The difference
of their two blocks of coordinates reads off the required test vertices.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open SummandRows

/-- Each column in the list encodes one actual summand. -/
def arrays (d s : ℕ) :=
  IntegralCone.generators (matrix (zonotope d s).get) (columns (zonotope d s).length d)

/-- Integer coordinates of a support piece read from one column. -/
def coordinates {k : ℕ} (x : Column (Fin k) d → ℤ) (i : Fin k) (j : Fin d) : ℤ :=
  x (.inl (.inl (i, j))) - x (.inl (.inr (i, j)))

/-- The generating points of the ith test, with repeats allowed. -/
def testPoints (d s : ℕ) (i : Fin (arrays d s).length) : List (Fin d → ℤ) :=
  List.ofFn (coordinates ((arrays d s).get i))

/-- The computed finite family of test polytopes. -/
def testLists (d s : ℕ) := List.ofFn (testPoints d s)

local instance nonemptyIndices (d s : ℕ) : Nonempty (Fin (zonotope d s).length) :=
  ⟨⟨0, List.length_pos_iff.mpr (zonotope_nonempty d s)⟩⟩

/-- Interpret the ith column as a convex body. -/
noncomputable def testBody (d s : ℕ) (i : Fin (arrays d s).length) : Body d :=
  hull (IntegralCone.toReal ((arrays d s).get i))

theorem testBody_eq (i : Fin (arrays d s).length) :
    (testBody d s i : Set (Space d)) = intHull (testPoints d s i) := by
  let x := (arrays d s).get i
  have he : point (IntegralCone.toReal x) = latticeCast d ∘ coordinates x := by
    funext j k
    simp [point, coordinates, IntegralCone.toReal]
  change convexHull ℝ (range (point (IntegralCone.toReal x))) = _
  rw [he, Set.range_comp, intHull]
  congr 2
  ext y
  simp [testPoints, List.mem_ofFn, x]

theorem testPoints_nonempty (i : Fin (arrays d s).length) : testPoints d s i ≠ [] := by
  have hn := (testBody d s i).nonempty
  rw [testBody_eq] at hn
  intro he
  simp [he, intHull] at hn

theorem arrays_length (d s : ℕ) : (arrays d s).length ≤ testCount d s := by
  refine (IntegralCone.generators_length _ _).trans ?_
  simp only [Column, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, testCount]
  have h := zonotope_size d s
  gcongr

theorem testLists_length (d s : ℕ) : (testLists d s).length ≤ testCount d s := by
  simpa only [testLists, List.length_ofFn] using arrays_length d s

private theorem matrix_height (d s : ℕ) :
    ∀ r c, |matrix (zonotope d s).get r c| ≤ ((gridRadius d s + 1 : ℕ) : ℤ) :=
  matrix_bound (fun i j => zonotope_bound (List.get_mem _ i) j)

theorem testBody_bound (i : Fin (arrays d s).length) :
    BoundedHull (testBody d s i : Set (Space d)) (2 ^ gridBits d s) := by
  have hh := (IntegralCone.generator_properties (matrix_height d s)
    (L := columns (zonotope d s).length d) (List.get_mem (arrays d s) i)).2.2
  refine (bounded_hull (x := IntegralCone.toReal ((arrays d s).get i))
    (fun j => ⟨_, rfl, hh j⟩)).mono ?_
  simp only [Column, Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_option, gridBits, testBits, IntegralCone.bits]
  have h := zonotope_size d s
  gcongr

/-- Correctness of the test list for every real polytope compatible with
the fan, including lower-dimensional polytopes. -/
theorem testBody_spanning (hd : 0 < d) (hs : 0 < s) :
    Spanning (gridFan d hs) (testBody d s) := by
  have hq : ((gridFan d hs).body : Set (Space d)) =
      convexHull ℝ (range (latticeCast d ∘ (zonotope d s).get)) := by
    rw [Set.range_comp, Set.range_list_get, zonotope_correct]
  refine spanning_of_arrays hd hq (X := IntegralCone.toReal ∘ (arrays d s).get)
    (fun i => ?_) (fun x hx => ?_)
  · obtain ⟨hv, he, _⟩ := IntegralCone.generator_properties (matrix_height d s)
      (L := columns (zonotope d s).length d) (List.get_mem (arrays d s) i)
    exact ⟨hv, he⟩
  · exact IntegralCone.generators_span _ _ hx.1 hx.2

end GridAlgorithm

/-- Fixed d gives polynomially many tests with polynomial bit heights. -/
theorem grid_test_bound (hd : 0 < d) (hs : 0 < s) :
    ∃ (m : ℕ) (B : Fin m → Body d), m ≤ testCount d s ∧
      (∀ i, BoundedHull (B i : Set (Space d)) (2 ^ gridBits d s)) ∧
      Spanning (gridFan d hs) B := by
  exact ⟨_, GridAlgorithm.testBody d s, GridAlgorithm.arrays_length d s,
    GridAlgorithm.testBody_bound, GridAlgorithm.testBody_spanning hd hs⟩

end Papers.HeineShephard.Comparison

end
