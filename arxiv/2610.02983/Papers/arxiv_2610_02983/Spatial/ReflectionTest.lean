module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.CoordinateReflectionH1
public import Papers.arxiv_2610_02983.Spatial.DirichletExtensionContinuity

/-! Actual full-space test jets and their coordinate reflections. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SpatialTest
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The full-space first-order Sobolev jet of a smooth compactly supported test on `S`. -/
@[expose]
def fullJet (φ : SpatialTest S) : WeakSobolevJet d 1 volume univ :=
  WeakSobolevJet.zeroExtendDirichlet isOpen_univ φ.toUniv.sobolevJet
    (test_mem_dirichletJetSpace univ φ.toUniv)

theorem fullJet_value_ae (φ : SpatialTest S) :
    WeakSobolevJet.value φ.fullJet =ᵐ[volume] φ.value :=
  φ.toUniv.zeroExtendDirichlet_value_ae isOpen_univ

theorem fullJet_restrict (hS : IsOpen S) (φ : SpatialTest S) :
    WeakSobolevJet.restrictDomain S φ.fullJet=φ.sobolevJet :=
  restrictedJet_eq_test hS φ φ.fullJet φ.fullJet_value_ae

/-- The full-space test obtained by reflecting `φ` across the coordinate plane `x r = c`. -/
@[expose] def reflectCoordinate (φ : SpatialTest S) (r : Fin d) (c : ℝ) :
    SpatialTest (univ : Set (SpatialCoordinates d)) :=
  φ.pullbackAffine (coordinateSignFlip r).toContinuousLinearEquiv
    ((2*c) • EuclideanSpace.basisFun (Fin d) ℝ r) (subset_univ _)

theorem reflectCoordinate_value (φ : SpatialTest S) (r : Fin d) (c : ℝ)
    (x : SpatialCoordinates d) :
    (φ.reflectCoordinate r c).value x=φ.value (coordinateReflection r c x) := rfl

theorem reflectCoordinate_fullJet (φ : SpatialTest S) (r : Fin d) (c : ℝ) :
    (φ.reflectCoordinate r c).fullJet=WeakSobolevJet.reflectCoordinate r c φ.fullJet := by
  apply WeakSobolevJet.value_injective isOpen_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
  rw [WeakSobolevJet.reflectCoordinate_value]
  apply Lp.ext
  filter_upwards [(φ.reflectCoordinate r c).fullJet_value_ae,
    coordinateReflectionLp_ae r c (WeakSobolevJet.value φ.fullJet),
    (coordinateReflection_measurePreserving r c).quasiMeasurePreserving.ae φ.fullJet_value_ae]
    with x h1 h2 h3
  exact h1.trans (h2.trans h3).symm

/-- The full-space test obtained by subtracting the reflection of `φ` across the plane `x r = c`
from `φ`. -/
@[expose]
def oddReflectionTest (φ : SpatialTest S) (r : Fin d) (c : ℝ) :
    SpatialTest (univ : Set (SpatialCoordinates d)) :=
  φ.toUniv.addTest ((φ.reflectCoordinate r c).smulTest (-1))

theorem oddReflectionTest_value (φ : SpatialTest S) (r : Fin d) (c : ℝ)
    (x : SpatialCoordinates d) :
    (φ.oddReflectionTest r c).value x=φ.value x-φ.value (coordinateReflection r c x) := by
  change φ.value x+(-1)*φ.value (coordinateReflection r c x)=_
  ring

theorem oddReflectionTest_fullJet (φ : SpatialTest S) (r : Fin d) (c : ℝ) :
    (φ.oddReflectionTest r c).fullJet=φ.fullJet-WeakSobolevJet.reflectCoordinate r c φ.fullJet := by
  apply WeakSobolevJet.value_injective isOpen_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
  rw [map_sub,WeakSobolevJet.reflectCoordinate_value]
  apply Lp.ext
  filter_upwards [(φ.oddReflectionTest r c).fullJet_value_ae,φ.fullJet_value_ae,
    coordinateReflectionLp_ae r c (WeakSobolevJet.value φ.fullJet),
    (coordinateReflection_measurePreserving r c).quasiMeasurePreserving.ae φ.fullJet_value_ae,
    Lp.coeFn_sub (WeakSobolevJet.value φ.fullJet)
      (coordinateReflectionLp r c (WeakSobolevJet.value φ.fullJet))]
    with x h1 h2 h3 h4 h5
  rw [h1,h5,Pi.sub_apply,h2,h3,Function.comp_apply,h4,oddReflectionTest_value]

end Papers.arxiv_2610_02983.SpatialTest
