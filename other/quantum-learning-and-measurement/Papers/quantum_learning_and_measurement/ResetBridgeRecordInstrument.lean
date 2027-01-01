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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordChannel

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

lemma factor_back (hk : K.PosSemidef) (H : Mat β) :
    (factor K).pull H = back H K := by rw [← back_identity,factor_reconstruct hk]

lemma factor_forward (hk : K.PosSemidef) (X : Mat α) :
    (factor K).push X = forward X K := by rw [← forward_identity,factor_reconstruct hk]

lemma factor_effect (hk : K.PosSemidef) : (factor K).pull 1 = traceOut K := by
  rw [← dualChoi_fold,factor_reconstruct hk]

/-- Fields of `Choi` for the companion construction: `op`, `positive`, `normal`. -/
structure Choi (Y α β : Type) [MeasurableSpace Y] [DecidableEq α] [Fintype β] where
  /-- `Choi.op` has type `VectorMeasure Y (Mat (β × α))`. -/
  op : VectorMeasure Y (Mat (β × α))
  /-- `Choi.positive` has type `∀ s, MeasurableSet s → (op s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  /-- `Choi.normal` has type `traceOut (op Set.univ) = 1`. -/
  normal : traceOut (op Set.univ) = 1

namespace Choi

variable (M : Choi Y α β)

omit [DecidableEq β] in
lemma trace_total : (M.op Set.univ).trace = Fintype.card α := by
  classical
  rw [← foldTrace,M.normal,trace_one]

variable [Nonempty α]

/-- `law` in the companion construction. -/
def law : PositiveLaw Y (β × α) where
  op := M.op
  positive := M.positive
  nonzero := by rw [M.trace_total,Complex.natCast_re]; positivity

/-- `record` is given by `factor (M.law.density y)`. -/
def record (y : Y) := factor (M.law.density y)

lemma trace_density : ∀ᵐ y ∂M.law.reference,
    ((M.record y).pull 1).trace.re = (Fintype.card α : ℝ) := by
  filter_upwards [M.law.trace_ae] with y hy
  rw [record,factor_effect (M.law.psd y),foldTrace,hy]
  change (M.op Set.univ).trace.re = _
  rw [M.trace_total,Complex.natCast_re]

lemma backward (H : Mat β) (y : Y) :
    (M.record y).pull H = back H (M.law.density y) :=
  factor_back (M.law.psd _) _

lemma output (X : Mat α) (y : Y) :
    (M.record y).push X = forward X (M.law.density y) :=
  factor_forward (M.law.psd _) _

lemma output_integrable (X : Mat α) :
    Integrable (fun y => (M.record y).push X) M.law.reference := by
  simp only [M.output]
  exact (forward (β := β) X).toContinuousLinearMap.integrable_comp M.law.integrable

lemma pull_integrable (H : Mat β) :
    Integrable (fun y => (M.record y).pull H) M.law.reference := by
  simp only [M.backward]
  exact (back (α := α) H).toContinuousLinearMap.integrable_comp M.law.integrable

end Choi

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
