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

public import Papers.HeineShephard.Five.GridSize
public import Papers.HeineShephard.Approximation.Enumeration

/-!
# Computing the grid zonotope

Take all sums of one endpoint from each generating segment. Removing
duplicates after every addition gives a list of lattice points with
a polynomial length bound at fixed dimension.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Approximation.Program RationalHulls

namespace GridAlgorithm

variable {H : ℕ} {ι : Type}

/-- Inclusive integer interval, in increasing order. -/
def interval (H : ℕ) : Listing (Set.Icc (-(H : ℤ)) H) :=
  Listing.cover ((List.finRange (2 * H + 1)).map fun i =>
    ⟨(i.val : ℤ) - H, by constructor <;> omega⟩) (by
      rintro ⟨z, hl, hu⟩
      exact List.mem_map.mpr ⟨⟨(z + H).toNat, by omega⟩, List.mem_finRange _,
        Subtype.ext (by simp; omega)⟩)

/-- Enumerate every integer point of a coordinate box once. -/
def box (d H : ℕ) : Listing (LatticeBox d H) :=
  Listing.cover (selections (fun _ : Fin d => (interval H).items)) (by
    intro z
    exact (mem_selections _ _).mpr (fun i => (interval H).includes (z i)))

/-- The integral hull represented by a list of points. -/
noncomputable def intHull (L : List (Fin d → ℤ)) : Set (Space d) :=
  convexHull ℝ (latticeCast d '' {x | x ∈ L})

/-- One step of Minkowski addition, removing repeated points. -/
def addList (A B : List (Fin d → ℤ)) : List (Fin d → ℤ) :=
  (A.flatMap fun x => B.map (x + ·)).dedup

theorem intHull_addList (A B : List (Fin d → ℤ)) :
    intHull (addList A B) = intHull A + intHull B := by
  unfold intHull
  rw [← convexHull_add]
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hx)
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
    exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw', rfl⟩, (map_add _ _ _).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨v + w, List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨v, hv, List.mem_map.mpr ⟨w, hw, rfl⟩⟩), map_add _ _ _⟩

/-- All sums of one listed point from each summand. -/
def sumList (A : ι → List (Fin d → ℤ)) (L : List ι) : List (Fin d → ℤ) :=
  L.foldr (fun i B => addList (A i) B) [0]

theorem sumList_nodup (A : ι → List (Fin d → ℤ)) (L : List ι) : (sumList A L).Nodup := by
  cases L with
  | nil => simp [sumList]
  | cons i L => exact List.nodup_dedup _

theorem intHull_sumList (A : ι → List (Fin d → ℤ)) (L : List ι) :
    intHull (sumList A L) = (L.map fun i => intHull (A i)).sum := by
  induction L with
  | nil =>
    have he : {x : Fin d → ℤ | x ∈ [0]} = {0} := by ext; simp
    simp only [sumList, List.foldr_nil, intHull, he, image_singleton, map_zero,
      convexHull_singleton, List.map_nil, List.sum_nil]
    rfl
  | cons i L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact intHull_addList _ _

/-- Both endpoints of the segment indexed by z. -/
def endpoints (z : LatticeBox d H) : List (Fin d → ℤ) :=
  [-(fun i => (z i).val), fun i => (z i).val]

theorem intHull_endpoints (z : LatticeBox d (2 * s)) :
    intHull (endpoints z) = (axis d s z : Set (Space d)) := by
  let v : Fin d → ℤ := fun i => (z i).val
  have he : {x : Fin d → ℤ | x ∈ endpoints z} = {-v, v} := by
    ext x
    simp [endpoints, v]
  rw [intHull, he, image_insert_eq, image_singleton, map_neg, convexHull_pair]
  rfl

/-- Generating list of the grid zonotope. Every partial sum is deduplicated. -/
def zonotope (d s : ℕ) := sumList endpoints (box d (2 * s)).items

theorem zonotope_hull (d s : ℕ) :
    intHull (zonotope d s) = ((∑ z, axis d s z : Body d) : Set (Space d)) := by
  rw [zonotope, intHull_sumList, Listing.sum, coe_sum_body]
  exact Finset.sum_congr rfl fun z _ => intHull_endpoints z

theorem zonotope_correct (hs : 0 < s) :
    ((gridFan d hs).body : Set (Space d)) =
      convexHull ℝ (latticeCast d '' {x | x ∈ zonotope d s}) :=
  (zonotope_hull d s).symm

theorem zonotope_nodup (d s : ℕ) : (zonotope d s).Nodup := sumList_nodup _ _

theorem zonotope_nonempty (d s : ℕ) : zonotope d s ≠ [] := by
  intro he
  have hn := (∑ z, axis d s z : Body d).nonempty
  rw [← zonotope_hull, he] at hn
  simp [intHull] at hn

theorem zonotope_bound {x : Fin d → ℤ} (hx : x ∈ zonotope d s) (i : Fin d) :
    |x i| ≤ gridRadius d s := by
  have hv : latticeCast d x ∈ intHull (zonotope d s) :=
    subset_convexHull ℝ _ ⟨_, hx, rfl⟩
  rw [zonotope_hull] at hv
  have hh := (grid_sum_bound d s).bound _ hv i
  rw [latticeCast_apply] at hh
  exact_mod_cast hh

theorem zonotope_size (d s : ℕ) :
    (zonotope d s).length ≤ (2 * gridRadius d s + 1) ^ d := by
  let c : Fin (zonotope d s).length → LatticeBox d (gridRadius d s) :=
    fun k i => ⟨(zonotope d s).get k i, abs_le.mp (zonotope_bound (List.get_mem _ k) i)⟩
  have hi : Function.Injective c := by
    intro k l he
    exact (zonotope_nodup d s).get_inj_iff.mp
      (funext fun i => congrArg Subtype.val (congrFun he i))
  simpa only [lattice_card, Fintype.card_fin] using Fintype.card_le_of_injective c hi

end GridAlgorithm

end Papers.HeineShephard.Comparison

end
