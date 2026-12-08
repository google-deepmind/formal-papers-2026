/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.General20.NoSmall
public import Papers.pisot.Pisot.NativeFraction
public import Papers.pisot.Pisot.NativePerron
public import Papers.pisot.Pisot.NativeMinorTransfer

public section

/-! The higher-rank algebraic obstruction for the actual prefix matrix.
All coefficients and exponents are those of the given word substitution. -/

noncomputable section
namespace Papers.pisot.Pisot.Native

open scoped BigOperators
open Polynomial Matrix

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem ordinary_augmentation_eq_eval_one_general (p : OrdinaryPolynomial) :
    Papers.pisot.Pisot.Algebra.augmentation p = MvPolynomial.eval (fun _ => (1 : ℚ)) p := by
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  rfl

theorem native_complex_pisot_integral (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) : IsIntegral ℤ (β : ℂ) := by
  refine ⟨(incidence σ).charpoly, Matrix.charpoly_monic _, ?_⟩
  change aeval (β : ℂ) (incidence σ).charpoly = 0
  have hroot : aeval (β : ℂ) (rationalCharpoly σ) = 0 := hP.2.2.1
  have hm : (incidence σ).charpoly.map (algebraMap ℤ ℚ) = rationalCharpoly σ :=
    (Matrix.charpoly_map (incidence σ) _).symm
  simpa only [← hm, aeval_map_algebraMap] using hroot

/-- There is no independent r-column ordinary family stable under the
native prefix substitution when 0 < r < d-1. The coefficient field is the
actual Laurent fraction field, also proved to be the ordinary fraction field. -/
theorem native_no_small_stable_ordinary_columns
    {τ : Type*} [Fintype τ] [Nonempty τ]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (hcount : Fintype.card τ + 1 < Fintype.card Letter)
    (B : Matrix Letter τ OrdinaryPolynomial)
    (hB : LinearIndependent (FractionRing Laurent)
      (B.map (algebraMap OrdinaryPolynomial (FractionRing Laurent))).col) :
    ¬ ∀ a : τ,
      (fun i => algebraMap OrdinaryPolynomial (FractionRing Laurent)
        (ordinaryEdgeSubstitution σ (B.col a) i)) ∈
      Submodule.span (FractionRing Laurent)
        (Set.range (B.map (algebraMap OrdinaryPolynomial (FractionRing Laurent))).col) := by
  classical
  let h : OrdinaryExponent →+ ℂ :=
    Complex.ofRealHom.toAddMonoidHom.comp ((physicalHeight ℓ).comp mvExponent)
  have hh : Function.Injective h :=
    Complex.ofReal_injective.comp
      ((physicalHeight_injective σ β ℓ hP hℓ).comp mvExponent_injective)
  have hm (u : OrdinaryExponent) : h (positivePush σ u) = (β : ℂ) * h u := by
    change (physicalHeight ℓ (mvExponent (positivePush σ u)) : ℂ) =
      (β : ℂ) * (physicalHeight ℓ (mvExponent u) : ℂ)
    rw [← pushPopulation_mvExponent, physicalHeight_pushPopulation σ β ℓ hℓ]
    exact Complex.ofReal_mul _ _
  have hJ : (ordinaryPrefixMatrix σ).map Papers.pisot.Pisot.Algebra.augmentation =
      (incidence σ).map (Int.castRingHom ℚ) := by
    ext i j
    change Papers.pisot.Pisot.Algebra.augmentation (ordinaryPrefixMatrix σ i j) =
      (incidence σ i j : ℚ)
    rw [ordinary_augmentation_eq_eval_one_general, evalOne_ordinaryPrefixMatrix]
  have hmin : minpoly ℚ (β : ℂ) =
      ((ordinaryPrefixMatrix σ).map Papers.pisot.Pisot.Algebra.augmentation).charpoly := by
    rw [hJ]
    exact Papers.pisot.Pisot.Perron.minpoly_eq_charpoly (β : ℂ)
      ((incidence σ).map (Int.castRingHom ℚ)) hP.1 hP.2.2.1
  have hmin' : minpoly ℚ (β : ℂ) = rationalCharpoly σ := by
    rw [hmin, hJ]
    rfl
  have hb0 : (β : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hP.2.1).ne'
  have hcontract (x : ℂ) (hx : aeval x (minpoly ℚ (β : ℂ)) = 0)
      (hne : x ≠ (β : ℂ)) : ‖x‖ < 1 :=
    (hP.2.2.2 x (hmin' ▸ hx) hne).2
  intro hstable
  apply Papers.pisot.Pisot.General20.no_small_stable_columns (F := FractionRing Laurent)
    h hh (positivePush σ) (β : ℂ) hm (ordinaryPrefixMatrix σ) hmin
    (native_complex_pisot_integral σ β hP) hb0 hcontract hcount B hB
  intro a
  exact hstable a


end Papers.pisot.Pisot.Native
