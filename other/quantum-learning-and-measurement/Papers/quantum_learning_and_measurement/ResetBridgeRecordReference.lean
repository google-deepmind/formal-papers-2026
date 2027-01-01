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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordPositive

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

/-- Fields of `PositiveLaw` for the companion construction: `op`, `positive`, `nonzero`. -/
structure PositiveLaw (Y α : Type) [MeasurableSpace Y] [Fintype α] [DecidableEq α] where
  /-- `PositiveLaw.op` has type `VectorMeasure Y (Mat α)`. -/
  op : VectorMeasure Y (Mat α)
  /-- `PositiveLaw.positive` has type `∀ s, MeasurableSet s → (op s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  /-- `PositiveLaw.nonzero` has type `0 < (op Set.univ).trace.re`. -/
  nonzero : 0 < (op Set.univ).trace.re

namespace PositiveLaw

variable (M : PositiveLaw Y α)

/-- `size` is given by `(M.op Set.univ).trace.re`. -/
def size : ℝ := (M.op Set.univ).trace.re

/-- `weight` is given by `M.size⁻¹ • (pairMap (1:Mat α)).toContinuousLinearMap`. -/
def weight : Mat α →L[ℝ] ℝ := M.size⁻¹ • (pairMap (1:Mat α)).toContinuousLinearMap

lemma weight_eq (X : Mat α) : M.weight X = X.trace.re / M.size := by
  change M.size⁻¹ * rp 1 X = _
  rw [rp_comm,rp_one,div_eq_mul_inv,mul_comm]

lemma weight_nonneg (hs : MeasurableSet s) : 0 ≤ M.weight (M.op s) := by
  rw [M.weight_eq]
  exact div_nonneg (Complex.nonneg_iff.mp (M.positive _ hs).trace_nonneg).1 M.nonzero.le

/-- `reference` in the companion construction. -/
def reference : Measure Y :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (M.weight (M.op s)))
    (by rw [M.op.empty,map_zero,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := (M.op.m_iUnion hm hd).mapL M.weight
      rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => M.weight_nonneg (hm i)) h.summable])

lemma reference_apply (hs : MeasurableSet s) :
    M.reference s = ENNReal.ofReal (M.weight (M.op s)) :=
  Measure.ofMeasurable_apply _ hs

lemma reference_real (hs : MeasurableSet s) :
    M.reference.real s = (M.op s).trace.re / M.size := by
  rw [measureReal_def, M.reference_apply hs, ENNReal.toReal_ofReal (M.weight_nonneg hs),
    M.weight_eq]

instance probability : IsProbabilityMeasure M.reference where
  measure_univ := by
    rw [M.reference_apply MeasurableSet.univ,M.weight_eq,size,div_self M.nonzero.ne',
        ENNReal.ofReal_one]

theorem absolute (s : Set Y) (hs : MeasurableSet s) (hz : M.reference s = 0) : M.op s = 0 := by
  have h := M.reference_real hs
  rw [measureReal_def,hz,ENNReal.toReal_zero] at h
  have he := (div_eq_zero_iff.mp h.symm).resolve_right M.nonzero.ne'
  exact (M.positive _ hs).trace_eq_zero_iff.mp
    (Complex.ext he (Complex.nonneg_iff.mp (M.positive _ hs).trace_nonneg).2.symm)

theorem density_exists :
    ∃ G : Y → Mat α, Integrable G M.reference ∧ StronglyMeasurable G ∧
      (∀ y, (G y).PosSemidef) ∧
      ∀ s, MeasurableSet s → (∫ y in s, G y ∂M.reference) = M.op s :=
  positive_matrix_density M.op M.absolute M.positive

end PositiveLaw

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
