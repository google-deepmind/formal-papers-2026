/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierScalarFiniteEdge
public import Papers.fourier_ten_percent.FourierFreeModelObserved
public import Papers.fourier_ten_percent.FourierTenPercentWordTail
import Mathlib.Tactic.NormNum

/-! Turn pointwise entry comparisons in the two observation bases into the
literal old tests for one reveal batch. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentLocalTests

open Matrix RandomColorSpectralWindow FourierScalarObservedFrame FourierScalarActualBatch
  FourierScalarFiniteEdge FourierScalarSparseAssembly FourierScalarExteriorBatch
  FourierBinaryBranch FourierScalarRevealPencil FourierFreeModel
  FourierTenPercentStageLaw FourierTenPercentWordTail FourierMatrixConcentrationHistory
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] {J : ℕ}

open Classical in
theorem packed_entry (U X : Matrix I I ℂ) (r : Record I J) (a c : Bool) (i l : I) :
    ((eligible U r)ᴴ * X * eligible U r) (a,i) (c,l) =
      if (r i).isNone ∧ (r l).isNone then
        entryObservation (stageBases U) a c i l X
      else 0 := by
  have col (b : Bool) (k n : I) :
      eligible U r k (b,n) = if (r n).isNone then stageBases U b k n else 0 := by
    cases b <;> rfl
  by_cases hi : (r i).isNone <;> by_cases hl : (r l).isNone <;>
    simp [hi,hl,entryObservation, FourierWordProbability.observe, Matrix.mul_apply,
      Matrix.conjTranspose_apply,col]

open Classical in
theorem atSite_eq_packed (U X : Matrix I I ℂ) (r : Record I J) (i : I) (a c : Bool) :
    ((atSite (eligible U r) i)ᴴ * X * atSite (eligible U r) i) a c =
      ((eligible U r)ᴴ * X * eligible U r) (a,i) (c,i) := rfl

open Classical in
private theorem spectral_congr {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (eq : A = B) (f : ℝ → ℝ) : spectral hA f = spectral hB f := by
  subst B
  rfl

open Classical in
/-- Three pointwise comparisons for the actual finite polynomial tests. -/
structure EntryTests (q : Budget) (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (j : ℕ) (ρ t K g d : ℝ) (m : ℕ) : Prop where
  cutoff : ∀ a i,
    ‖entryObservation (stageBases U) a a i i
      ((spectral (pencil_hermitian U τ (upperEffective ρ) j t)
          (RandomColorSpectralWindow.cutoff K g))^m)‖ ≤
        q.leverage/2
  entries : ∀ a c i l, i≠l →
    ‖entryObservation (stageBases U) a c i l
      (spectral (pencil_hermitian U τ (upperEffective ρ) j t)
          (fun y => inverseTest K y m))‖ ≤ q.entry
  diagonal : ∀ a c i, ((past τ j) i).isNone →
    ‖entryObservation (stageBases U) a c i i
      (spectral (pencil_hermitian U τ (upperEffective ρ) j t) (fun y => inverseTest K y m)) -
      (if a=c then (mean ρ t:ℂ) else 0)‖ ≤ d

open Classical in
theorem localTests_of_entries (q : Budget) (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (j : ℕ) (ρ t K g d : ℝ) (m : ℕ)
    (hμ : 0 ≤ q.entry) (h : EntryTests q U τ j ρ t K g d m) :
    LocalTests q U (past τ j) ρ t K g d m m := by
  have same := history_to_pencil U τ j (upperEffective ρ) t
  have ms (f : ℝ → ℝ) :
      spectral (oldHerm U (past τ j) ρ t) f =
      spectral (pencil_hermitian U τ (upperEffective ρ) j t) f :=
    spectral_congr _ _ same f
  constructor
  · intro i a
    rw [atSite_eq_packed,packed_entry,ms]
    by_cases hi : ((past τ j) i).isNone
    · simpa only [hi,and_self,ite_true] using (Complex.re_le_norm _).trans (h.cutoff a i)
    · simpa [hi] using (show 0 ≤ q.leverage/2 by exact div_nonneg q.hLeverage (by norm_num))
  · intro a c i l hil
    unfold polynomial
    rw [packed_entry,ms]
    split
    · exact h.entries a c i l hil
    · simpa using hμ
  · intro a c i hi
    unfold polynomial
    rw [packed_entry,ms]
    simpa [hi,Matrix.one_apply] using h.diagonal a c i hi

omit [Fintype I] in
/-- The effective atom has resolvent mean M on both observation bases. -/
theorem effective_observation {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t)
    (τ : I → Fin (J + 1) × Bool) (j : ℕ) (i : I) (hi : ((past τ j) i).isNone) :
    ((V ρ (parameter ρ t)-dilutedValues ρ (parameter ρ t) (stageAtom j (τ i)))⁻¹ : ℝ) =
        mean ρ t := by
  have key := (regular_parameters hρ half (parameter_correct hρ half ht).1).2.2.2.1
  have at0 : stageAtom j (τ i) = 0 := by
    rw [← recordAtom_eq]
    change recordAtom ((past τ j) i) = 0
    cases hx : (past τ j) i <;> simp [hx, recordAtom] at hi ⊢
  rw [at0]
  change (V ρ (parameter ρ t) - effective ρ (parameter ρ t))⁻¹ =
    cauchy ρ (V ρ (parameter ρ t))
  rw [← key, sub_sub_cancel, inv_inv]

end FourierTenPercentLocalTests

end

end Papers.fourier_ten_percent
