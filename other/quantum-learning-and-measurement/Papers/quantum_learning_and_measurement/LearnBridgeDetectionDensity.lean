/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectionMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Square-root Kraus density for every operator-valued detector
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick


variable {i : ι} {z z' : Line}

namespace Archive
open QuantumLearning.Control.Feedback (Instrument)
open QuantumLearning.Control.Readout (state effect state_one state_effect)
open QuantumLearning.Control.Feedback (measurable_positive)
open QuantumLearning.Control.Readout (Detector sqrt_effect)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Y : Type} [MeasurableSpace Y] (A : Detector Y H F) (D : Setting H G)
    [FiniteDimensional ℂ H] [Nontrivial H]

open scoped Classical in
theorem representation :
    ∃ I : Instrument (control A) H H, StronglyMeasurable I.stack ∧
      ∀ s, MeasurableSet s → (∫ y in s, effect (I.stack y) ∂control A) = effect (A.branch s) := by
  obtain ⟨Q,hq,hstrong,hp,he⟩ := measurable_positive (ν := control A) (vector A)
    (absolutely A) (vector_positive A)
  let R (y : Y) := CFC.sqrt (Q y)
  have hr (y : Y) : effect (R y) = Q y := sqrt_effect (hp y)
  have ht : ∫ y, effect (R y) ∂control A = 1 := by
    simp_rw [hr]
    simpa only [setIntegral_univ,vector_eq A MeasurableSet.univ,A.total] using
      he Set.univ MeasurableSet.univ
  let I : Instrument (control A) H H := ⟨R,by simp_rw [hr]; exact hq,ht⟩
  refine ⟨I,Control.Feedback.sqrt_strong hstrong hp,fun s hs => ?_⟩
  change (∫ y in s, effect (R y) ∂control A) = effect (A.branch s)
  simp_rw [hr]
  exact (he s hs).trans (vector_eq A hs)

open scoped Classical in
/-- `density` is given by `(representation A).choose`. -/
def density := (representation A).choose

open scoped Classical in
theorem density_strong : StronglyMeasurable (density A).stack :=
  (representation A).choose_spec.1

open scoped Classical in
theorem density_effect {s : Set Y} (hs : MeasurableSet s) :
    (∫ y in s, effect ((density A).stack y) ∂control A) = effect (A.branch s) :=
  (representation A).choose_spec.2 s hs


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
