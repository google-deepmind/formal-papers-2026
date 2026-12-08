/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic
public import Papers.pisot.Pisot.Target

import Papers.pisot.Compatibility.PisotRootData
import Papers.pisot.Compatibility.PisotWindowSpectrum
import Papers.pisot.Pisot.TargetStandard

/-!
# PaperLib's finite substitution and the native symbolic system
-/

public section

open MeasureTheory
open SymbolicDynamics.Substitution
open Papers.pisot.Pisot.Native

namespace Papers.pisot.Compatibility.Pisot

section PositiveAlphabet

variable {n : ℕ} [AlphabetSize n]

/-- The native integer column matrix transposes PaperLib's row matrix. -/
theorem native_incidence_eq (s : Fin n → List (Fin n)) :
    incidence s = ((incidenceMatrix s).map (Nat.cast : ℕ → ℤ)).transpose := by
  ext i j
  exact incidence_eq_count s i j

/-- The rational characteristic polynomial is independent of the incidence convention. -/
theorem native_charpoly_eq (s : Fin n → List (Fin n)) :
    rationalCharpoly s = ((incidenceMatrix s).map (Nat.cast : ℕ → ℚ)).charpoly := by
  have hm : (incidence s).map (Int.castRingHom ℚ) =
      ((incidenceMatrix s).map (Nat.cast : ℕ → ℚ)).transpose := by
    ext i j
    simp [Matrix.map_apply, incidence_eq_count, incidenceMatrix]
  rw [rationalCharpoly, hm, Matrix.charpoly_transpose]

/-- PaperLib's Pisot hypothesis supplies a strictly positive integer matrix power. -/
theorem native_primitive {s : Fin n → List (Fin n)}
    (hs : SymbolicDynamics.Substitution.IsIrreduciblePisot s) :
    Papers.pisot.Pisot.Native.IsPrimitive s := by
  obtain ⟨_, hm⟩ := isPrimitive_iff.mp hs.isPrimitive
  obtain ⟨_, k, hk, hpos⟩ := hm.transpose
  exact ⟨k, hk, by rwa [native_incidence_eq]⟩

/-- PaperLib's Pisot hypothesis supplies the real spectral data used by the native theorem. -/
theorem native_pisot_data {s : Fin n → List (Fin n)}
    (hs : SymbolicDynamics.Substitution.IsIrreduciblePisot s) :
    ∃ β : ℝ, Papers.pisot.Pisot.Native.IsIrreduciblePisot s β := by
  obtain ⟨β, hβ⟩ := paperlib_root_data s hs
  refine ⟨β, (isIrreduciblePisot_iff_standard s β).mpr ?_⟩
  rwa [native_charpoly_eq]

/-- Word iteration in the two definitions agrees at every depth. -/
theorem native_iterWord_eq (s : Fin n → List (Fin n)) (k : ℕ) (w : List (Fin n)) :
    iterWord s k w = (applyWord s)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterWord, Function.iterate_succ_apply', ih]; rfl

/-- Native legality is exactly membership in the PaperLib substitution language. -/
theorem native_legal_iff (s : Fin n → List (Fin n)) (w : List (Fin n)) :
    LegalWord s w ↔ w ∈ substitutionLanguage s := by
  constructor
  · rintro ⟨k, a, p, q, he⟩
    exact ⟨k, a, p, q, he.symm.trans (native_iterWord_eq s k [a])⟩
  · rintro ⟨k, a, p, q, he⟩
    exact ⟨k, a, p, q, (native_iterWord_eq s k [a]).trans he.symm⟩

/-- Both windows start at the given integer index and contain exactly the given length. -/
theorem native_block_eq (x : ℤ → Fin n) (i : ℤ) (m : ℕ) :
    block x i m = InfiniteWord.biSlice x i m := by
  apply List.ext_getElem
  · simp [block, InfiniteWord.biSlice]
  · intro k hk hk'
    simp [block, InfiniteWord.biSlice, ← List.map_eq_flatMap]

/-- The symbolic native conclusion implies the exact upstream pure-spectrum predicate. -/
theorem paperlib_of_native_symbolic (s : Fin n → List (Fin n)) (hs : SymbolicPurePoint s) :
    HasPureDiscreteSpectrum s := by
  let P : Set (ℤ → Fin n) := {x | ∀ i m, LegalWord s (block x i m)}
  have hP : P = (substitutionSubshift s : Set (ℤ → Fin n)) := by
    ext x
    change (∀ i m, LegalWord s (block x i m)) ↔ ∀ i m, InfiniteWord.biSlice x i m ∈ _
    simp only [native_legal_iff, native_block_eq]
  apply paperlib_of_window_spectrum s P hP (Papers.pisot.Pisot.Native.shift s)
    (fun _ _ ↦ rfl)
  obtain ⟨μ, hμ, hu, hd⟩ := hs
  exact uniqueShiftSpectrum_of_eigenfunctions _ μ hμ.1 hμ.2
    (fun ν hprob hpres ↦ hu ν ⟨hprob, hpres⟩) hd

end PositiveAlphabet

/-- The symbolic projection of the native theorem gives every cardinality of the PaperLib goal. -/
theorem paperlib_of_native_nontrivial (h : NativeNontrivialPisotConjecture) :
    SymbolicDynamics.Substitution.PisotSubstitutionConjecture := by
  intro d
  match d with
  | 0 => exact paperlib_empty
  | 1 => exact pisotSubstitutionConjectureFor_fin_one
  | k + 2 =>
    let _ : AlphabetSize (k + 2) := ⟨by omega⟩
    let _ : Nat.AtLeastTwo (k + 2) := ⟨by omega⟩
    intro s hs
    obtain ⟨β, hβ⟩ := native_pisot_data hs
    exact paperlib_of_native_symbolic s (h s β (native_primitive hs) hβ).1

end Papers.pisot.Compatibility.Pisot
