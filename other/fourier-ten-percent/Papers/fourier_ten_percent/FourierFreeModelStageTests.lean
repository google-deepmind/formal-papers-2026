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

public import Papers.fourier_ten_percent.FourierFreeModelObservedTests
public import Papers.fourier_ten_percent.FourierFreeModelStagePencil
public import Papers.fourier_ten_percent.FourierDilutedWindow
import Mathlib.Tactic.Linarith

/-! Uniform spectral test estimates for entries of the actual clock/bit stage
pencil. The free approximation error occurs only on a matched diagonal. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix FourierScalarRevealPencil FourierBinaryBranch RandomColorSpectralWindow
open FourierPencilComparison

variable {I : Type*} [Fintype I] {N : ℕ}

open Classical in
/-- The simultaneous word event at one exposure fraction. It is independent
of the real target shift. -/
@[expose] def StageWordGood (p : Mass (Fin 3)) (U : Matrix I I ℂ) (τ : I → Fin (N + 1) × Bool)
    (stage order : ℕ) (η : ℝ) : Prop :=
  let f := fun (a : Bool×Fin 3)
      (_ : I) z => indicatorCentered (repeatedMass p) a (stageAtom stage z)
  ∀ s t (w : List (Bool×Fin 3)), (w.map Prod.fst).IsChain (· ≠ ·) → w.length≤2*order →
    ∀ i j, ‖FourierWordProbability.observe (stageBases U) s t
      (FourierWordProbability.word (stageBases U) f τ w) i j -
      FourierWordProbability.referenceEntry s t f τ w i j‖ ≤ η

/-- Twice the sum of the absolute coefficients in the stage pencil. -/
@[expose] def testMass (ρ x : ℝ) := (|x|+2*|upperEffective ρ x|+2)*2

/-- The weighted coefficient bound for the cutoff polynomial raised to order `m`. -/
@[expose] def cutoffCost (K a T : ℝ) (m : ℕ) := (|K^2/(K^2-a^2)|+|(K^2-a^2)⁻¹| *T^2)^m
/-- The weighted coefficient bound for the inverse polynomial of order `m`. -/
@[expose] def inverseCost (K T : ℝ) (m : ℕ) :=
  |(K^2)⁻¹| *T*(∑ k ∈ Finset.range m, (1+|(K^2)⁻¹| *T^2)^k)

private theorem stageTerms_eq_window (ρ x α : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (ha : 0 ≤ α) (ha' : α ≤ 1) :
    let p := dilutedMass ρ α hρ.le (by linarith) ha ha'
    eval (freeAtoms (repeatedMass p)) (stageTerms (upperEffective ρ x) x) =
      windowPencil ρ x α hρ half ha ha' := by
  dsimp only
  rw [upperEffective,stageTerms_free,windowPencil,Algebra.algebraMap_eq_smul_one,op_ofReal_smul,
    Algebra.algebraMap_eq_smul_one]

open Classical in
private theorem spectral_congr {A B : Matrix I I ℂ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (f : ℝ → ℝ) : spectral hA f = spectral hB f := by subst B; rfl

open Classical in
theorem stage_spectral_comparison (ρ x α : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ))
    (τ : I → Fin (N + 1) × Bool) (stage : ℕ) (s t : Bool) (i j : I)
    (K a : ℝ) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    let p := dilutedMass ρ α hρ.le (by linarith) ha ha'
    let k := stageAtom stage (τ i)
    let H := pencil_hermitian U τ (upperEffective ρ) stage x
    let W := windowPencil ρ x α hρ half ha ha'
    let L := entryObservation (stageBases U) s t i j
    let R := freeObservation (repeatedMass p) s t i j k
    0 < p.val k → StageWordGood p U τ stage m η →
    ‖L ((spectral H (cutoff K a)) ^ m) - R (cfc (fun y : ℝ => (cutoff K a y) ^ m) W)‖ ≤
      cutoffCost K a (testMass ρ x) m * η ∧
    ‖L (spectral H (fun y => inverseTest K y m)) - R (cfc (fun y : ℝ => inverseTest K y m) W)‖ ≤
      inverseCost K (testMass ρ x) m * η := by
  dsimp only
  intro hk good
  let p := dilutedMass ρ α hρ.le (by linarith) ha ha'
  let C := fun (_ : Bool) (_ : I) (z : Fin (N+1) × Bool) => stageAtom stage z
  let b := stageTerms (upperEffective ρ x) x
  have finite : eval (sampledAtoms (stageBases U) C τ) b = pencil U τ (upperEffective ρ) stage x :=
    stageTerms_sampled U stage τ ρ x
  have free : eval (freeAtoms (repeatedMass p)) b = windowPencil ρ x α hρ half ha ha' :=
    stageTerms_eq_window ρ x α hρ half ha ha'
  have hH : (eval (sampledAtoms (stageBases U) C τ) b).IsHermitian :=
    finite ▸ pencil_hermitian U τ (upperEffective ρ) stage x
  have hW : IsSelfAdjoint (eval (freeAtoms (repeatedMass p)) b) :=
    free ▸ windowPencil_self ρ x α hρ half ha ha'
  have h := observed_affine_spectral_tests (repeatedMass p) (stageBases U) (stageBases_unitary U hU)
    C τ s t i j hk b (stageTerms_affine _ _) hH hW K a m hη
    (fun w hr hd => good s t w hr hd i j)
  dsimp only at h
  simp only [spectral_congr finite hH (pencil_hermitian U τ (upperEffective ρ) stage x),free] at h
  simpa only [b,stageTerms_mass,cutoffCost,inverseCost,testMass] using h

open Classical in
/-- The observed tests have a common spectral gap and cutoff across the grid.
All off-site and cross-basis entries have only the finite word error. -/
theorem uniform_stage_test_entries (ρ lo hi : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) :
    ∃ g K : ℝ, 0 < g ∧ g ≤ K ∧ 2 + max |lo| |hi| ≤ K ∧
      (0 ≤ cutoff K (g / 2) g ∧ cutoff K (g / 2) g < 1) ∧
      (0 ≤ 1 - g ^ 2 / K ^ 2 ∧ 1 - g ^ 2 / K ^ 2 < 1) ∧
      ∀ x ∈ Set.Icc lo hi, ∀ α (ha : 0 ≤ α) (ha' : α ≤ 1),
      let p := dilutedMass ρ α hρ.le (by linarith) ha ha'
      ∀ (U : Matrix I I ℂ) (_ : U ∈ unitary (Matrix I I ℂ)) (τ : I → Fin (N + 1) × Bool)
        (stage m : ℕ) (η : ℝ) (_ : 0 ≤ η) (_ : StageWordGood p U τ stage m η)
        (s t : Bool) (i j : I),
        let k := stageAtom stage (τ i)
        let H := pencil_hermitian U τ (upperEffective ρ) stage x
        let L := entryObservation (stageBases U) s t i j
        let v := V ρ (parameter ρ x) - dilutedValues ρ (parameter ρ x) k
        0 < p.val k →
          ‖L ((spectral H (cutoff K (g / 2))) ^ m)‖ ≤ cutoffCost K (g / 2) (testMass ρ x) m * η +
            (if s = t ∧ i = j then (cutoff K (g / 2) g) ^ m else 0) ∧
          ‖L (spectral H (fun y => inverseTest K y m)) -
              (if s = t ∧ i = j then ((v⁻¹ : ℝ) : ℂ) else 0)‖ ≤
            inverseCost K (testMass ρ x) m * η +
                (if s = t ∧ i = j then (1 - g ^ 2 / K ^ 2) ^ m / g else 0) := by
  obtain ⟨g,K,hg,hgK,hK,cr,ir,free⟩ := uniform_grid_polynomial_tests ρ lo hi hρ half hlo
  refine ⟨g,K,hg,hgK,hK,cr,ir,?_⟩
  dsimp only
  intro x hx α ha ha' U hU τ stage m η hη good s t i j hk
  obtain ⟨c,inv⟩ := stage_spectral_comparison ρ x α hρ half ha ha' U hU τ stage s t i j
    K (g/2) m hη hk good
  obtain ⟨fc,fi⟩ := free x hx α ha ha' s (stageAtom stage (τ i)) m hk
  dsimp only at *
  by_cases he : s=t ∧ i=j
  · simp only [freeObservation,ite_eq_left he,LinearMap.restrictScalars_apply,
        ContinuousLinearMap.coe_coe] at c inv
    simp only [ite_eq_left he]
    have tri (y z : ℂ) : ‖y‖ ≤ ‖y-z‖+‖z‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub y z 0
    refine ⟨(tri _ _).trans (add_le_add c fc),?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add inv fi)
  · simpa [freeObservation,he] using And.intro c inv

end FourierFreeModel

end

end Papers.fourier_ten_percent
