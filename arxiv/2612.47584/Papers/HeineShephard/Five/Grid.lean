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

public import Papers.HeineShephard.Five.Lists
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.CoefficientModulus

/-!
# The fans of the integer arrangements

The fan at level s is defined by the zonotope with generators the integer
vectors of supremum norm at most 2s. The zero vector contributes a point.
Ordering the vertices in a fixed cone gives a single support form there,
including on the walls of the cone.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry Set
open scoped Pointwise

variable {d s t : ℕ}

/-- Coordinates of the integer grid before rescaling. -/
abbrev LatticeBox (d s : ℕ) := Fin d → Set.Icc (-(s : ℤ)) s

/-- An integer vector regarded as a real vector. -/
def latticePoint (z : LatticeBox d s) : Space d := fun i => ((z i).val : ℝ)

/-- The points of the cube on the mesh of side 1/s. -/
def grid (d s : ℕ) : Set (Space d) :=
  Set.range fun z : LatticeBox d s => (s : ℝ)⁻¹ • latticePoint z

theorem finite_grid (d s : ℕ) : (grid d s).Finite := Set.finite_range _

theorem zero_mem_grid (d s : ℕ) : 0 ∈ grid d s := by
  refine ⟨fun _ => ⟨0, by constructor <;> omega⟩, ?_⟩
  ext i
  simp [latticePoint]

/-- One of the segments defining the grid zonotope. -/
def axis (d s : ℕ) (z : LatticeBox d (2 * s)) : Body d :=
  segmentBody (-latticePoint z) (latticePoint z)

theorem axis_finite (z : LatticeBox d (2 * s)) :
    IsFiniteHull (axis d s z : Set (Space d)) := by
  refine ⟨{-latticePoint z, latticePoint z}, (Set.finite_singleton _).insert _, ?_⟩
  rw [convexHull_pair]
  rfl

private theorem axis_zero (z : LatticeBox d (2 * s)) : 0 ∈ axis d s z :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_neg, neg_add_cancel]⟩

theorem full_zonotope (d : ℕ) (hs : 0 < s) :
    (interior ((∑ z, axis d s z : Body d) : Set (Space d))).Nonempty := by
  let Q : Body d := ∑ z, axis d s z
  rw [Q.convex.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ Q.nonempty]
  apply top_unique
  intro x _
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Space d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  let z : LatticeBox d (2 * s) := fun j =>
    ⟨if j = i then 1 else 0, by split <;> constructor <;> omega⟩
  have he : latticePoint z = Pi.single i (1 : ℝ) := by
    ext j
    simp [latticePoint, z, Pi.single_apply]
  have h := body_le_sum_of_zero_mem (axis d s) axis_zero z
  have hv : latticePoint z ∈ Q := h (right_mem_segment ℝ _ _)
  have hz : (0 : Space d) ∈ Q := h (axis_zero z)
  simpa only [vsub_eq_sub, sub_zero, he] using vsub_mem_vectorSpan ℝ hv hz

/-- The normal fan of the zonotope in §5.2. -/
def gridFan (d : ℕ) {s : ℕ} (hs : 0 < s) : Fan d where
  body := ∑ z, axis d s z
  finite := by
    rw [coe_sum_body]
    exact IsFiniteHull.sum _ _ (fun z _ => axis_finite z)
  full := full_zonotope d hs

private theorem axis_test (hs : 0 < s) (z : LatticeBox d (2 * s)) :
    (gridFan d hs).IsTest (axis d s z) := by
  classical
  refine (gridFan d hs).test_of_summand (R := ∑ k ∈ Finset.univ.erase z, axis d s k)
    (axis_finite z) ?_
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

/-- The arrangements refine as s increases. -/
theorem gridFan_refines (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    (gridFan d ht).IsTest (gridFan d hs).body := by
  have hz : (gridFan d ht).IsTest 0 := by
    simpa only [body_zero_smul] using (gridFan d ht).test_self.smul (le_refl (0 : ℝ))
  refine Finset.sum_induction (axis d s) (gridFan d ht).IsTest
    (fun _ _ ha hb => ha.add hb) hz fun z _ => ?_
  let z' : LatticeBox d (2 * t) := fun i => ⟨(z i).val, by
    obtain ⟨hl, hu⟩ := (z i).property
    constructor <;> omega⟩
  exact axis_test ht z'

/-- The sign of a generator on a selected normal fixes the weak sign
throughout its closed cone. -/
theorem lattice_sign (hs : 0 < s) (F : (gridFan d hs).Face)
    (z : LatticeBox d (2 * s)) (hz : 0 ≤ F.normal (latticePoint z))
    {u : Normal d} (hu : u ∈ F.cone) : 0 ≤ u (latticePoint z) := by
  have hv : latticePoint z ∈ F.normal.toExposed (axis d s z : Set (Space d)) := by
    refine ⟨right_mem_segment ℝ _ _, ?_⟩
    change segment ℝ (-latticePoint z) (latticePoint z) ⊆
      {x | F.normal x ≤ F.normal (latticePoint z)}
    exact (convex_halfSpace_le F.normal.toLinearMap.isLinear _).segment_subset
      (show F.normal (-latticePoint z) ≤ _ by rw [map_neg]; linarith) le_rfl
  have h := F.exposed_subset (axis_test hs z) F.normal_exposes hu hv
  simpa only [map_zero] using h.2 _ (axis_zero z)

/-- The order on any two mesh points can only acquire ties when moving
from the chosen interior normal to the boundary of its cone. -/
theorem grid_order (hs : 0 < s) (F : (gridFan d hs).Face)
    {x y : Space d} (hx : x ∈ grid d s) (hy : y ∈ grid d s)
    (he : F.normal x ≤ F.normal y) {u : Normal d} (hu : u ∈ F.cone) : u x ≤ u y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  let z : LatticeBox d (2 * s) := fun i => ⟨(b i).val - (a i).val, by
    obtain ⟨ha, ha'⟩ := (a i).property
    obtain ⟨hb, hb'⟩ := (b i).property
    constructor <;> omega⟩
  have hz : latticePoint z = latticePoint b - latticePoint a := by
    ext i
    simp [latticePoint, z]
  have hs' : 0 < (s : ℝ)⁻¹ := by positivity
  simp only [map_smul, smul_eq_mul, mul_le_mul_iff_right₀ hs'] at he ⊢
  have hn : 0 ≤ F.normal (latticePoint z) := by rw [hz, map_sub, sub_nonneg]; exact he
  simpa only [hz, map_sub, sub_nonneg] using lattice_sign hs F z hn hu

theorem grid_hull_test (hs : 0 < s) {S : Set (Space d)} (hS : S ⊆ grid d s)
    (P : Body d) (hp : (P : Set (Space d)) = convexHull ℝ S) :
    (gridFan d hs).IsTest P := by
  classical
  have hf := (finite_grid d s).subset hS
  have hn : S.Nonempty := by
    by_contra! h
    have := P.nonempty
    simp [hp, h] at this
  refine ⟨⟨S, hf, hp⟩, fun F => ?_⟩
  obtain ⟨p, hp', hm⟩ := hf.toFinset.exists_max_image F.normal
    (by simpa only [Set.Finite.toFinset_nonempty] using hn)
  have hps := hf.mem_toFinset.mp hp'
  refine ⟨p, fun u hu => le_antisymm (support_le _ _ ?_) (le_support _ _ ?_)⟩
  · intro x hx
    have hx' : x ∈ convexHull ℝ S := hp ▸ (show x ∈ (P : Set (Space d)) from hx)
    exact convexHull_min (fun y hy => grid_order hs F (hS hy) (hS hps)
      (hm y (hf.mem_toFinset.mpr hy)) hu) (convex_halfSpace_le u.toLinearMap.isLinear _) hx'
  · change p ∈ (P : Set (Space d))
    rw [hp]
    exact subset_convexHull ℝ S hps

/-- Corner of the unit cube in the given orthant. -/
def corner (a : Fin d → Bool) : Space d := fun i => if a i then 1 else -1

theorem corner_mem (a : Fin d → Bool) : corner a ∈ coordinateCube d := by
  constructor <;> intro i <;> simp only [corner] <;> split <;> norm_num

theorem cube_eq_hull (d : ℕ) :
    (coordinateCube d : Set (Space d)) = convexHull ℝ (Set.range corner) := by
  have he : Set.range (corner (d := d)) = Set.pi Set.univ (fun _ => ({-1, 1} : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩ i _
      unfold corner
      split <;> simp
    · intro hx
      refine ⟨fun i => decide (x i = 1), ?_⟩
      ext i
      have hi : x i = -1 ∨ x i = 1 := hx i (Set.mem_univ _)
      rcases hi with h | h <;> norm_num [corner, h]
  rw [he, convexHull_pi]
  simp only [convexHull_pair, segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem cube_test (hs : 0 < s) : (gridFan d hs).IsTest (coordinateCube d) := by
  refine grid_hull_test hs ?_ _ (cube_eq_hull d)
  rintro _ ⟨a, rfl⟩
  let z : LatticeBox d s := fun i =>
    ⟨if a i then s else -(s : ℤ), by split <;> constructor <;> omega⟩
  refine ⟨z, ?_⟩
  ext i
  have hs' : (s : ℝ) ≠ 0 := by positivity
  cases h : a i <;> simp [corner, latticePoint, z, h, hs']

end Papers.HeineShephard.Comparison

end
