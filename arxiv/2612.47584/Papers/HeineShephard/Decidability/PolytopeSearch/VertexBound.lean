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

public import Papers.HeineShephard.Five.RationalVolume

/-!
# Vertex bounds for recursive volume certificates

A projected face has at most as many vertices as the original polytope.
Thus the same upper bound on the number of supporting inequalities
can be used at every node of the pyramid decomposition.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.PolytopeSearch

open VolumePolynomials PolytopeGeometry MeasureTheory Set
open scoped Pointwise

open HalfspacePyramids PyramidVolume

variable {d m n : ℕ} {S T : Set (Space d)}

/-- A finite hull with at most n distinct extreme points. -/
structure VertexBound (S : Set (Space d)) (n : ℕ) : Prop where
  /-- The set is a polytope, possibly of lower dimension. -/
  finite : IsFiniteHull S
  /-- The vertex bound. -/
  card : (S.extremePoints ℝ).ncard ≤ n

namespace VertexBound

theorem of_hull {V : Set (Space d)} (hf : V.Finite) (hc : V.ncard ≤ n) :
    VertexBound (convexHull ℝ V) n :=
  ⟨⟨V, hf, rfl⟩, (ncard_le_ncard extremePoints_convexHull_subset hf).trans hc⟩

theorem hull_eq (h : VertexBound S n) : S = convexHull ℝ (S.extremePoints ℝ) := by
  have hh := closure_convexHull_extremePoints h.finite.isCompact h.finite.convex
  rwa [(h.finite.finite_extremePoints.isClosed_convexHull ℝ).closure_eq, eq_comm] at hh

theorem singleton (x : Space d) : VertexBound {x} 1 := by
  simpa only [convexHull_singleton] using of_hull (finite_singleton x)
    (ncard_singleton x).le

theorem add (h : VertexBound S n) (h' : VertexBound T m) :
    VertexBound (S + T) (n * m) := by
  let V := S.extremePoints ℝ
  let W := T.extremePoints ℝ
  have hv := h.finite.finite_extremePoints
  have hw := h'.finite.finite_extremePoints
  have he : S + T = convexHull ℝ (V + W) := by
    rw [convexHull_add]
    exact congrArg₂ (· + ·) h.hull_eq h'.hull_eq
  rw [he]
  refine of_hull (hv.add hw) ?_
  exact (ncard_image2_le (f := (· + ·)) hv hw).trans (Nat.mul_le_mul h.card h'.card)

theorem image (h : VertexBound S n) (L : Space d →ₗ[ℝ] Space m) : VertexBound (L '' S) n := by
  rw [h.hull_eq, L.image_convexHull]
  have hv := h.finite.finite_extremePoints
  exact of_hull (hv.image L) ((ncard_image_le hv).trans h.card)

theorem smul (h : VertexBound S n) (t : ℝ) : VertexBound (t • S) n :=
  h.image (t • LinearMap.id)

theorem exposed (h : VertexBound S n) (u : Space d →L[ℝ] ℝ) : VertexBound (u.toExposed S) n := by
  have he : IsExposed ℝ S (u.toExposed S) := ContinuousLinearMap.toExposed.isExposed
  exact ⟨h.finite.exposed _, (ncard_le_ncard he.isExtreme.extremePoints_subset_extremePoints
    h.finite.finite_extremePoints).trans h.card⟩

/-- Distinct exposed faces are distinguished by subsets of the original
vertex set, also when the polytope has repeated generating points. -/
theorem faces (h : VertexBound S n) {f : Fin m → Space d →L[ℝ] ℝ}
    (hi : Function.Injective (fun i => (f i).toExposed S)) : m ≤ 2 ^ n := by
  let p := fun i => ((f i).toExposed S).extremePoints ℝ
  have hp : Function.Injective p := by
    intro i j he
    exact hi ((h.exposed (f i)).hull_eq.trans
      ((congrArg (convexHull ℝ) he).trans (h.exposed (f j)).hull_eq.symm))
  have hs : range p ⊆ 𝒫 (S.extremePoints ℝ) := by
    rintro _ ⟨i, rfl⟩
    have he : IsExposed ℝ S ((f i).toExposed S) := ContinuousLinearMap.toExposed.isExposed
    exact he.isExtreme.extremePoints_subset_extremePoints
  have hh := ncard_le_ncard hs h.finite.finite_extremePoints.powerset
  rw [ncard_range_of_injective hp, Nat.card_fin,
    ncard_powerset _ h.finite.finite_extremePoints] at hh
  exact hh.trans (Nat.pow_le_pow_right (by decide) h.card)

end VertexBound

end Papers.HeineShephard.PolytopeSearch

end

end
