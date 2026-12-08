/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic
public import Papers.pisot.Pisot.Target

import Papers.pisot.Compatibility.PisotNativeBridge
import Papers.pisot.Pisot.FullConjecture

/-! # The bilateral shift and the real suspension of an irreducible Pisot substitution -/

public section

namespace Papers.pisot.Compatibility.Pisot

open Papers.pisot.Pisot.Native

/-- Theorem 1.1. The shift is nonempty and has pure discrete spectrum. At the Pisot root,
every positive left Perron length gives a real suspension with pure discrete spectrum.
Both spectral predicates include the existence and uniqueness of the invariant probability. -/
theorem manuscript_pisot_substitution {n : ℕ} (hn : 0 < n) (s : Fin n → List (Fin n))
    (hs : SymbolicDynamics.Substitution.IsIrreduciblePisot s) :
    letI : AlphabetSize n := ⟨hn⟩
    Nonempty (Subshift s) ∧ SymbolicDynamics.Substitution.HasPureDiscreteSpectrum s ∧
      ∃ β : ℝ, IsIrreduciblePisot s β ∧ (∃ ℓ, IsPerronLength s β ℓ) ∧
        ∀ ℓ, IsPerronLength s β ℓ → TilingPurePoint s ℓ := by
  let _ : AlphabetSize n := ⟨hn⟩
  obtain ⟨β, hβ⟩ := native_pisot_data hs
  have hprim := native_primitive hs
  obtain ⟨hshift, hlength, hflow⟩ := native_irreducible_pisot s β hprim hβ
  refine ⟨?_, paperlib_of_native_symbolic s hshift, β, hβ, hlength, hflow⟩
  obtain ⟨μ, hμ, _⟩ := hshift
  exact @MeasureTheory.nonempty_of_isProbabilityMeasure _ _ μ hμ.1

end Papers.pisot.Compatibility.Pisot
