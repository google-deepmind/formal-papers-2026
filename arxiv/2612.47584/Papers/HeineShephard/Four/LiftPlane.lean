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

public import Papers.HeineShephard.Four.LiftSlicing
public import Papers.HeineShephard.VolumePolynomial.AveragedPlanarNormalization
public import Papers.HeineShephard.VolumePolynomial.RightTriangleFormula
public import Papers.HeineShephard.VolumePolynomial.PlanarApproximation

/-!
# The coefficient linear in a planar summand

Slicing the other summands over the complementary factor identifies the
quadratic coefficient with area times projected volume. The linear coefficient
is a continuous Minkowski functional, so the same average works for all tests.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

open ConvexFibers FiberVolume PlanarExtrusion PlanarMixedForm
open PlanarInteraction (fiber_area_integrable fiber_functional_integrable)

variable {e k : ℕ}

section Cavalieri

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem volume_over_projection (D : ConvexBody (E × Space e)) :
    volume.real (D : Set (E × Space e)) =
      ∫ y in projection D, volume.real (fiberBody D y : Set E) := by
  have h := realVolume_scaled_sum_of_pos D 0 (show (0 : ℝ) < 1 from zero_lt_one)
  have hz : embedBody (U := Space e) (0 : ConvexBody E) = 0 :=
    map_zero (mapBodyHom (ContinuousLinearMap.inl ℝ E (Space e)))
  simpa only [one_smul, one_pow, one_mul, hz, add_zero] using h

theorem horizontal_integral (D : ConvexBody (E × Space e)) (A : ConvexBody E) (x : ℝ) :
    sliceVolume D A x = ∫ y in projection D,
      volume.real ((fiberBody D y + x • A : ConvexBody E) : Set E) := by
  simpa only [sliceVolume, one_smul, one_pow, one_mul] using
    realVolume_scaled_sum_of_pos D (x • A) (show (0 : ℝ) < 1 from zero_lt_one)

end Cavalieri

theorem plane_rank : finrank ℝ Plane = 2 := by simp [Plane, finrank_prod]

theorem area_test (A B : ConvexBody Plane) :
    mixedArea volume A B =
      mixedVolumeFunctional volume (fun _ : Fin 1 => B) plane_rank A := by
  change mixedVolume volume ![A, B] = mixedVolume volume (Fin.cons A (fun _ : Fin 1 => B))
  congr 1
  funext i
  fin_cases i <;> rfl

theorem mixed_integrable (D : ConvexBody (Plane × Space e)) (A : ConvexBody Plane) :
    IntegrableOn (fun y => 2 * mixedArea volume A (fiberBody D y)) (projection D) := by
  have h := fiber_functional_integrable D
    (mixedVolumeFunctional volume (fun _ : Fin 1 => A) plane_rank)
  simp_rw [mixedArea_symm volume A, area_test]
  exact h.const_mul _

/-- The coefficient of the linear term in the integrated planar expansion. -/
def linearTerm (D : ConvexBody (Plane × Space e)) (A : ConvexBody Plane) : ℝ :=
  ∫ y in projection D, 2 * mixedArea volume A (fiberBody D y)

theorem plane_expansion (D : ConvexBody (Plane × Space e)) (A : ConvexBody Plane)
    {x : ℝ} (hx : 0 ≤ x) :
    sliceVolume D A x = volume.real (D : Set (Plane × Space e)) + x * linearTerm D A +
      x ^ 2 * volume.real (A : Set Plane) * volume.real (projection D) := by
  have hc : IntegrableOn (fun _ : Space e => x ^ 2 * volume.real (A : Set Plane))
      (projection D) := integrableOn_const (projection_compact D).measure_ne_top
  rw [horizontal_integral, volume_over_projection D]
  simp_rw [area_add_smul volume plane_rank _ A hx]
  rw [integral_add (f := fun y => volume.real (fiberBody D y : Set Plane) +
      x * (2 * mixedArea volume A (fiberBody D y)))
    ((fiber_area_integrable D).add ((mixed_integrable D A).const_mul x)) hc,
    integral_add (fiber_area_integrable D) ((mixed_integrable D A).const_mul x),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real (projection D))]
  rfl

theorem continuous_linearTerm (D : ConvexBody (Plane × Space e)) :
    Continuous (linearTerm D) := by
  have he : linearTerm D = fun A : ConvexBody Plane =>
      volume.real ((D + embedBody A : ConvexBody (Plane × Space e)) : Set (Plane × Space e)) -
        volume.real (D : Set (Plane × Space e)) -
        volume.real (A : Set Plane) * volume.real (projection D) := by
    funext A
    have h := plane_expansion D A (x := 1) zero_le_one
    simp only [one_mul, one_pow, sliceVolume, one_smul] at h
    linarith
  rw [he]
  have hc : Continuous (fun A : ConvexBody Plane => D + embedBody A) :=
    continuous_const.add (continuous_mapBody _)
  exact (((continuous_convexBody_realMeasure volume).comp hc).sub continuous_const).sub
    ((continuous_convexBody_realMeasure volume).mul continuous_const)

/-- The linear term as a Minkowski functional of the planar summand. -/
def linearTest (D : ConvexBody (Plane × Space e)) : MinkowskiFunctional Plane where
  toFun := linearTerm D
  continuous_toFun := continuous_linearTerm D
  monotone := by
    intro A B h
    apply integral_mono (mixed_integrable D A) (mixed_integrable D B)
    intro y
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [area_test, area_test]
    exact MinkowskiFunctional.monotone _ h
  map_add := by
    intro A B
    unfold linearTerm
    simp_rw [mixedArea_add_left, mul_add]
    exact integral_add (mixed_integrable D A) (mixed_integrable D B)
  map_nonneg_smul := by
    intro r hr A
    unfold linearTerm
    simp_rw [mixedArea_smul_left volume _ _ hr, mul_left_comm (2 : ℝ) r]
    exact integral_const_mul _ _

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
