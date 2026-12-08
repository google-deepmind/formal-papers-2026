/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.RingTheory.Localization.FractionRing

public section

/-! A domain and its monomial localization have the same fraction field.
Only a common-multiplier property is needed; no unit determinant is assumed. -/

namespace Papers.pisot.Pisot.GeneralAlgebra

open scoped nonZeroDivisors

variable {R S F : Type*} [CommRing R] [CommRing S]
  [Field F] [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F]
  [IsFractionRing S F]

/-- Clearing two elements of S by a common nonzero scalar proves that the
fraction field of S is also the fraction field of its embedded domain R. -/
theorem isFractionRing_of_common_multiplier
    (hinj : Function.Injective (algebraMap R S))
    (hclear : ∀ x y : S, ∃ u : S, u ≠ 0 ∧ ∃ a b : R,
      algebraMap R S a = u * x ∧ algebraMap R S b = u * y) :
    IsFractionRing R F := by
  have hRF : Function.Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R S F]
    exact (IsFractionRing.injective S F).comp hinj
  let : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr hRF
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective S z
  obtain ⟨u,hu,a,b,ha,hb⟩ := hclear x y
  have huF : algebraMap S F u ≠ 0 := by
    intro h
    exact hu ((IsFractionRing.injective S F) (h.trans (map_zero _).symm))
  refine ⟨a,b,?_⟩
  rw [← hxy, IsScalarTower.algebraMap_apply R S F a,
    IsScalarTower.algebraMap_apply R S F b, ha, hb, map_mul, map_mul]
  exact (mul_div_mul_left _ _ huF).symm


end Papers.pisot.Pisot.GeneralAlgebra
