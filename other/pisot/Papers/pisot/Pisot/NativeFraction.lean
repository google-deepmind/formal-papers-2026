/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativePositive
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

import Papers.pisot.Pisot.GeneralFraction

public section

/-! The actual native Laurent fraction field is also the ordinary polynomial
fraction field. This enables UFD arguments without assuming unimodularity. -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The polynomial embedding makes Laurent polynomials an algebra over ordinary polynomials. -/
scoped instance ordinaryLaurentAlgebra : Algebra OrdinaryPolynomial Laurent := mvEmbed.toAlgebra

/-- The polynomial action on the Laurent fraction field factors through the Laurent algebra. -/
scoped instance ordinaryLaurentFractionTower :
    IsScalarTower OrdinaryPolynomial Laurent (FractionRing Laurent) :=
  IsScalarTower.of_algebraMap_eq (R := OrdinaryPolynomial) (S := Laurent)
    (A := FractionRing Laurent) (fun _ => rfl)

@[simp] theorem ordinary_algebraMap_laurent (P : OrdinaryPolynomial) :
    algebraMap OrdinaryPolynomial Laurent P = mvEmbed P := rfl

@[simp] theorem ordinary_algebraMap_fraction (P : OrdinaryPolynomial) :
    algebraMap OrdinaryPolynomial (FractionRing Laurent) P =
      algebraMap Laurent (FractionRing Laurent) (mvEmbed P) := rfl

theorem native_monomial_ne_zero (u : Population) : monomial u ≠ 0 := by
  intro hz
  have h : monomial (-u) * monomial u = 1 := by
    rw [monomial_mul, neg_add_cancel, monomial_zero]
  rw [hz, mul_zero] at h
  exact zero_ne_one h

/-- Both numerator and denominator are cleared by the same monomial. -/
scoped instance ordinaryFractionRing :
    IsFractionRing OrdinaryPolynomial (FractionRing Laurent) := by
  apply Papers.pisot.Pisot.GeneralAlgebra.isFractionRing_of_common_multiplier
    (R := OrdinaryPolynomial) (S := Laurent) (F := FractionRing Laurent)
  · exact mvEmbed_injective
  · intro x y
    obtain ⟨t,Q,hQ⟩ := simultaneous_ordinary_lift (fun b : Bool => if b then x else y)
    refine ⟨monomial t, native_monomial_ne_zero t, Q true, Q false, ?_, ?_⟩
    · simpa using hQ true
    · simpa using hQ false


end Papers.pisot.Pisot.Native
