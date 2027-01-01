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

public import Papers.HeineShephard.Five.RationalLinear
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates

/-!
# Rational finite hulls

Passing to an exposed face, adding rational hulls and taking a rational
linear image preserve rationality. Simultaneous rational approximation
preserves membership in a positive dilate, with the dilation transformed
by the same linear map as the coordinates.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry Filter Set
open scoped Topology Pointwise

variable {d m : ℕ}

/-- A polytope specified by finitely many rational points. -/
def RationalHull (P : Set (Space d)) : Prop :=
  ∃ S : Set (Space d), S.Finite ∧ (∀ x ∈ S, RationalVector x) ∧ P = convexHull ℝ S

namespace RationalHull

variable {P A : Set (Space d)}

theorem finite (h : RationalHull P) : IsFiniteHull P := by
  obtain ⟨S, hf, _, he⟩ := h
  exact ⟨S, hf, he⟩

theorem extreme (h : RationalHull P) {x : Space d} (hx : x ∈ P.extremePoints ℝ) :
    RationalVector x := by
  obtain ⟨S, _, hr, rfl⟩ := h
  exact hr x (extremePoints_convexHull_subset hx)

theorem exposed (h : RationalHull P) (u : Space d →L[ℝ] ℝ) :
    RationalHull (u.toExposed P) := by
  have he : IsExposed ℝ P (u.toExposed P) := ContinuousLinearMap.toExposed.isExposed
  have hf := (h.finite.exposed u).finite_extremePoints
  refine ⟨_, hf, fun _ hx => h.extreme (he.isExtreme.extremePoints_subset_extremePoints hx), ?_⟩
  have he' := closure_convexHull_extremePoints (he.isCompact h.finite.isCompact)
    (he.convex h.finite.convex)
  rwa [(hf.isClosed_convexHull ℝ).closure_eq, eq_comm] at he'

theorem singleton {x : Space d} (h : RationalVector x) : RationalHull {x} :=
  ⟨{x}, finite_singleton _, fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ h,
    (convexHull_singleton _).symm⟩

theorem zero : RationalHull (0 : Set (Space d)) := singleton RationalVector.zero

theorem add (h : RationalHull P) (h' : RationalHull A) : RationalHull (P + A) := by
  obtain ⟨S, hf, hr, rfl⟩ := h
  obtain ⟨T, hg, hs, rfl⟩ := h'
  refine ⟨S + T, hf.add hg, ?_, (convexHull_add S T).symm⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (hr x hx).add (hs y hy)

theorem smul (h : RationalHull P) (q : ℚ) : RationalHull ((q : ℝ) • P) := by
  obtain ⟨S, hf, hr, rfl⟩ := h
  refine ⟨(q : ℝ) • S, hf.image _, ?_, (convexHull_smul (q : ℝ) S).symm⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hr x hx).smul q

theorem sum {ι : Type*} (s : Finset ι) (C : ι → Set (Space d))
    (h : ∀ i ∈ s, RationalHull (C i)) : RationalHull (∑ i ∈ s, C i) :=
  Finset.sum_induction C RationalHull (fun _ _ ha hb => ha.add hb) zero h

theorem image (h : RationalHull P) (T : Space d →ₗ[ℝ] Space m)
    (ht : ∀ x, RationalVector x → RationalVector (T x)) : RationalHull (T '' P) := by
  obtain ⟨S, hf, hr, rfl⟩ := h
  refine ⟨T '' S, hf.image T, ?_, T.toAffineMap.image_convexHull S⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ht _ (hr x hx)

theorem specialize_mem (h : RationalHull P) {f : ℕ → ℝ →ₗ[ℚ] ℚ}
    (hf : ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x))
    {r : ℝ} (hr : 0 < r) {x : Space d} (hx : x ∈ r • P) :
    ∀ᶠ n in atTop, specialize (f n) x ∈ (f n r : ℝ) • P := by
  obtain ⟨S, _, hS, rfl⟩ := h
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨ι, _, w, z, hw, hw', hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hp := (hf r).eventually (lt_mem_nhds hr)
  have he : ∀ᶠ n in atTop, ∀ i, 0 ≤ (f n (r * w i) : ℝ) :=
    eventually_all.mpr fun i => eventually_nonnegative hf (mul_nonneg hr.le (hw i))
  filter_upwards [hp, he] with n hn hn'
  change 0 < (f n r : ℝ) at hn
  let a := fun i => (f n (r * w i) : ℝ) / (f n r : ℝ)
  have ha : ∑ i, a i = 1 := by
    unfold a
    rw [← Finset.sum_div, ← Rat.cast_sum, ← map_sum, ← Finset.mul_sum, hw', mul_one,
      div_self hn.ne']
  refine ⟨_, mem_convexHull_of_exists_fintype a z
    (fun i => div_nonneg (hn' i) hn.le) ha hz rfl, ?_⟩
  change (f n r : ℝ) • (∑ i, a i • z i) = _
  rw [Finset.smul_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold a
  rw [smul_smul, smul_smul, specialize_smul _ (hS _ (hz i)), mul_comm, div_mul_cancel₀ _ hn.ne']

end RationalHull

end Papers.HeineShephard.Comparison

end
