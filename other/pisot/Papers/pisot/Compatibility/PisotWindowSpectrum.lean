/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic

/-!
# Transport of the symbolic Pisot conclusion

The two systems use the same configurations. Equality of their window predicates
therefore suffices to identify their measures and their complex Koopman operators.
-/

public section

open MeasureTheory
open SymbolicDynamics.Substitution

namespace Papers.pisot.Compatibility.Pisot

/-- The Koopman spectrum at the unique invariant probability of a measurable map. -/
@[expose] def UniqueShiftSpectrum {X : Type*} [MeasurableSpace X] (T : X → X) : Prop :=
  ∃ hu : IsUniquelyErgodic T, HasDiscreteSpectrum T hu.uniqueErgodicMeasure

/-- The almost-everywhere eigenfunction identity gives the Koopman eigenvector identity. -/
theorem uniqueShiftSpectrum_of_eigenfunctions {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (hμ : IsProbabilityMeasure μ)
    (hT : MeasurePreserving T μ μ)
    (hu : ∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving T ν ν → ν = μ)
    (hd : Dense (↑(Submodule.span ℂ {f : Lp ℂ 2 μ |
      f ≠ 0 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x ∂μ, f (T x) = z * f x}) : Set (Lp ℂ 2 μ))) :
    UniqueShiftSpectrum T := by
  have he : IsUniquelyErgodic T := ⟨μ, ⟨hT, hμ⟩, fun ν hν ↦ hu ν hν.2 hν.1⟩
  refine ⟨he, ?_⟩
  rw [hu _ he.isProbabilityMeasure_uniqueErgodicMeasure he.measurePreserving_uniqueErgodicMeasure]
  let _ : IsProbabilityMeasure μ := hμ
  apply hasDiscreteSpectrum_iff.mpr
  refine ⟨inferInstanceAs (IsFiniteMeasure μ), hT, top_unique fun f _ ↦ ?_⟩
  change f ∈ closure (↑(Submodule.span ℂ _ : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ))
  apply Dense.mono ?_ hd f
  apply Submodule.span_mono
  rintro v ⟨_, z, _, hv⟩
  refine ⟨z, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v hT, Lp.coeFn_smul z v, hv] with x hx hz h
  exact hx.trans (h.trans hz.symm)

/-- Coincident carriers with the same coordinate shift carry the same spectral property. -/
theorem uniqueShiftSpectrum_of_carrier_eq {n : ℕ} {P Q : Set (ℤ → Fin n)} (h : P = Q)
    (S : P → P) (T : Q → Q) (hS : ∀ x i, (S x).val i = x.val (1 + i))
    (hT : ∀ x i, (T x).val i = x.val (1 + i)) (hs : UniqueShiftSpectrum S) :
    UniqueShiftSpectrum T := by
  subst Q
  have he : S = T := funext fun x ↦ Subtype.ext (funext fun i ↦ (hS x i).trans (hT x i).symm)
  exact he ▸ hs

/-- A spectrum on a legal-word space with PaperLib's windows gives its native conclusion. -/
theorem paperlib_of_window_spectrum {n : ℕ} (s : Fin n → List (Fin n)) (P : Set (ℤ → Fin n))
    (hP : P = (substitutionSubshift s : Set (ℤ → Fin n))) (S : P → P)
    (hS : ∀ x i, (S x).val i = x.val (1 + i)) (hs : UniqueShiftSpectrum S) :
    HasPureDiscreteSpectrum s := by
  exact uniqueShiftSpectrum_of_carrier_eq hP S ((substitutionSubshift s).restrictShift (1 : ℤ))
    hS (fun _ _ ↦ rfl) hs

end Papers.pisot.Compatibility.Pisot
