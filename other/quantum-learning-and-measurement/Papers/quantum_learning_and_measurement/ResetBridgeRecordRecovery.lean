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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}
open QuantumLearning.CombFactor
variable {K : Mat (β × α)} {O : Operation α β}

namespace Choi

variable [Nonempty α] (M : Choi Y α β)

theorem recover_push (X : Mat α) (hs : MeasurableSet s) :
    (∫ y in s, (M.record y).push X ∂M.law.reference) = (factor (M.op s)).push X := by
  let L := (forward (β := β) X).toContinuousLinearMap
  simp only [M.output,factor_forward (M.positive _ hs)]
  have ht := L.integral_comp_comm (M.law.integrable.integrableOn (s := s))
  rw [M.law.recover hs] at ht
  exact ht

theorem recover_pull (H : Mat β) (hs : MeasurableSet s) :
    (∫ y in s, (M.record y).pull H ∂M.law.reference) = (factor (M.op s)).pull H := by
  let L := (back (α := α) H).toContinuousLinearMap
  simp only [M.backward,factor_back (M.positive _ hs)]
  have ht := L.integral_comp_comm (M.law.integrable.integrableOn (s := s))
  rw [M.law.recover hs] at ht
  exact ht

theorem density : Density M.law.reference M.record := by
  refine ⟨M.pull_integrable 1,?_⟩
  simpa only [setIntegral_univ, factor_effect (M.positive _ MeasurableSet.univ),
    M.normal] using M.recover_pull 1 MeasurableSet.univ

theorem raw {W : Y → Ω → E → Mat β →ₗ[ℝ] ℝ}
    (h : Integrated D M.law.reference M.record W U)
    (next : ∀ y, Program B D Ω S (W y)) : Program B D Ω S U :=
  .record M.density h next

omit [Fintype J] in
theorem reduce [Finite J] {W : Y → Ω → E → Mat β →ₗ[ℝ] ℝ}
    (h : Integrated D M.law.reference M.record W U)
    (next : ∀ y, Program B D Ω S (W y)) (f : J → E) (hf : ∀ j, f j ∈ D) :
    ∃ T, FiniteProgram B S T ∧ ∀ j ω, T ω (f j) = U ω (f j) := by
  let _ := Fintype.ofFinite J
  exact (M.raw h next).reduce f hf

end Choi

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
