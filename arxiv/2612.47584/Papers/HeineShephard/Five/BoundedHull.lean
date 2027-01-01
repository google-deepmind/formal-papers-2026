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

public import Papers.HeineShephard.Five.LatticeVolume

/-!
# Bounds for integral hulls and their coordinate projections

Integer weighted sums preserve integrality and add the given radii.
The same coordinate box bounds all exposed faces. Projecting such a
face gives a rational volume of controlled height.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

/-- Integral polytopes whose points lie in a fixed coordinate box. -/
structure BoundedHull (S : Set (Space d)) (R : ℕ) : Prop where
  /-- All vertices are integral. -/
  lattice : LatticeHull S
  /-- The radius bounds each coordinate. -/
  bound : ∀ x ∈ S, ∀ i, |x i| ≤ R

namespace BoundedHull

variable {R T : ℕ} {S' : Set (Space d)}

theorem mono (h : BoundedHull S R) (hle : R ≤ T) : BoundedHull S T :=
  ⟨h.lattice, fun _ hx i => (h.bound _ hx i).trans (by exact_mod_cast hle)⟩

theorem of_vertices {V : Set (Space d)} (hf : V.Finite) (hi : V ⊆ range (latticeCast d))
    (h : ∀ x ∈ V, ∀ i, |x i| ≤ R) : BoundedHull (convexHull ℝ V) R := by
  refine ⟨⟨V, hf, hi, rfl⟩, fun x hx i => ?_⟩
  let L : Space d →ₗ[ℝ] ℝ := LinearMap.proj i
  have hh : V ⊆ L ⁻¹' Set.Icc (-(R : ℝ)) R := fun y hy => abs_le.mp (h y hy i)
  exact abs_le.mpr (convexHull_min hh (convex_Icc _ _ |>.linear_preimage L) hx)

theorem exposed (h : BoundedHull S R) (u : Normal d) : BoundedHull (u.toExposed S) R :=
  ⟨h.lattice.exposed u, fun _ hx => h.bound _ hx.1⟩

theorem image (h : BoundedHull S R) (L : Space d →ₗ[ℝ] Space m)
    (hl : ∀ i, ∃ j, ∀ x, L x i = x j) : BoundedHull (L '' S) R := by
  refine ⟨h.lattice.image L hl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i
  obtain ⟨j, hj⟩ := hl i
  rw [hj]
  exact h.bound x hx j

theorem add (h : BoundedHull S R) (h' : BoundedHull S' T) :
    BoundedHull (S + S') (R + T) := by
  constructor
  · obtain ⟨V, hf, hi, he⟩ := h.lattice
    obtain ⟨W, hg, hj, he'⟩ := h'.lattice
    refine ⟨V + W, hf.add hg, ?_, by rw [he, he', convexHull_add]⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨v, rfl⟩ := hi hx
    obtain ⟨w, rfl⟩ := hj hy
    exact ⟨v + w, map_add _ _ _⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩ i
    simp only [Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h.bound x hx i) (h'.bound y hy i))

theorem smul (h : BoundedHull S R) (k : ℕ) : BoundedHull ((k : ℝ) • S) (k * R) := by
  constructor
  · obtain ⟨V, hf, hi, he⟩ := h.lattice
    refine ⟨(k : ℝ) • V, hf.image _, ?_, by rw [he, convexHull_smul]⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := hi hx
    exact ⟨(k : ℤ) • z, by ext i; simp⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x hx i) (Nat.cast_nonneg _)

theorem zero : BoundedHull (0 : Set (Space d)) 0 := by
  refine ⟨⟨{0}, finite_singleton _, ?_, (convexHull_singleton _).symm⟩, ?_⟩
  · exact singleton_subset_iff.mpr ⟨0, map_zero _⟩
  · rintro _ rfl i
    simp

theorem sum {ι : Type} (V : ι → Set (Space d)) (r : ι → ℕ) (h : ∀ i, BoundedHull (V i) (r i))
    (s : Finset ι) : BoundedHull (∑ i ∈ s, V i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem weighted (V : Fin m → Body d) (h : ∀ i, BoundedHull (V i : Set (Space d)) R)
    (z : Fin m → ℕ) :
    BoundedHull (weightedSum V (fun i => (z i : ℝ)) : Set (Space d)) ((∑ i, z i) * R) := by
  rw [weightedSum, coe_sum_body, Finset.sum_mul]
  exact sum _ _ (fun i => (h i).smul (z i)) _

theorem volume_bound (h : BoundedHull S R) : volume.real S ≤ (2 * (R : ℝ)) ^ d := by
  let B := Set.Icc (fun _ : Fin d => -(R : ℝ)) (fun _ => (R : ℝ))
  have hs : S ⊆ B := fun x hx =>
    ⟨fun i => (abs_le.mp (h.bound x hx i)).1, fun i => (abs_le.mp (h.bound x hx i)).2⟩
  refine (measureReal_mono hs isCompact_Icc.measure_lt_top.ne).trans_eq ?_
  rw [measureReal_def, Real.volume_Icc_pi_toReal
    (show (fun _ : Fin d => -(R : ℝ)) ≤ (fun _ => (R : ℝ)) from fun _ =>
      neg_le_self (Nat.cast_nonneg _))]
  simp [sub_neg_eq_add, two_mul]

/-- Every stored volume admits an integer numerator bounded in terms
of the radius and a denominator independent of the polytope. -/
theorem volume_height (h : BoundedHull S R) (hn : S.Nonempty) :
    ∃ k : ℤ, latticeDen d * volume.real S = k ∧
      |k| ≤ (latticeDen d : ℤ) * (2 * (R : ℤ)) ^ d := by
  obtain ⟨k, hk⟩ := h.lattice.volume_multiple hn
  refine ⟨k, hk, ?_⟩
  have hp := mul_le_mul_of_nonneg_left h.volume_bound (Nat.cast_nonneg (latticeDen d))
  have hk' : |(k : ℝ)| ≤ latticeDen d * (2 * (R : ℝ)) ^ d := by
    rw [← hk, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
    exact hp
  exact_mod_cast hk'

end BoundedHull

end Papers.HeineShephard.Comparison

end

end
