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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeasurementLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Using any measurable final detector directly in an adaptive line protocol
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

variable {J : Type} {f : J → O → ℝ} {Q : Line → J → ℝ}

open scoped Classical in
theorem Tree.valid (h : Tree G f N Q) (hf : ∀ j o, f j o ∈ Set.Icc (0 : ℝ) 1)
    (z : Line) (j : J) : Q z j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨W,hW,he⟩ := h.finite (fun _ : Unit => z) (fun _ : Unit => j)
  exact (he () ()) ▸ hW.unit (fun _ => hf j) z ()

omit [Nontrivial H] in
open scoped Classical in
theorem Tree.detector (K : Y → Line → J → ℝ)
    (h : ∀ y, Tree G f N (K y))
    (hi : ∀ z j, Integrable (fun y => K y z j) (read A D z)) :
    Tree G f (N+1) (fun z j => ∫ y, K y z j ∂read A D z) := by
  have : Nontrivial H := ⟨D.input,0,fun hh => by
    have hh' := D.unit
    rw [hh,norm_zero] at hh'
    exact zero_ne_one hh'⟩
  simp_rw [read_integral]
  exact .trial (density A) D K (fun z j => read_integrable A D z (hi z j)) h

omit [Nontrivial H] in
open scoped Classical in
theorem Tree.measurable_detector (K : Y → Line → J → ℝ)
    (hf : ∀ j o, f j o ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y, Tree G f N (K y))
    (hi : ∀ z j, AEMeasurable (fun y => K y z j) (read A D z)) :
    Tree G f (N+1) (fun z j => ∫ y, K y z j ∂read A D z) := by
  apply Tree.detector A D K h
  intro z j
  refine Integrable.of_bound (hi z j).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
  have hu := (h y).valid hf z j
  rw [Real.norm_of_nonneg hu.1]
  exact hu.2

end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
