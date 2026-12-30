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

public import Papers.quantum_learning_and_measurement.LearnBridgeChoiTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reference probability for an arbitrary outcome Choi instrument
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe (Op)
open Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  {ι : Type} [Fintype ι] [CompleteSpace H]

namespace Choi

/-- Fields of `Process` for reference probability for an arbitrary outcome Choi instrument: `op`,
`positive`, `total`. -/
structure Process (Y : Type*) [MeasurableSpace Y] (ι H : Type) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- `Process.op` has type `VectorMeasure Y (Op (Register ι H))`. -/
  op : VectorMeasure Y (Op (Register ι H))
  /-- `Process.positive` has type `∀ s, MeasurableSet s → 0 ≤ op s`. -/
  positive : ∀ s, MeasurableSet s → 0 ≤ op s
  /-- `Process.total` has type `sumBlocks (H := H) ι (op Set.univ) = 1`. -/
  total : sumBlocks (H := H) ι (op Set.univ) = 1

variable [FiniteDimensional ℂ H] [Nontrivial H]

/-- `count` in reference probability for an arbitrary outcome Choi instrument. -/
def count (ι : Type) [Fintype ι] : Op (Register ι H) →L[ℝ] ℝ :=
  trace.comp ((sumBlocks (H := H) ι).restrictScalars ℝ)

/-- `normalized` has type `Op (Register ι H) →L[ℝ] ℝ` in reference probability for an arbitrary
outcome Choi instrument. -/
def normalized (ι : Type) [Fintype ι] : Op (Register ι H) →L[ℝ] ℝ :=
  (Module.finrank ℂ H : ℝ)⁻¹ • count (H := H) ι

omit [CompleteSpace H] in
theorem dimension : (0:ℝ) < Module.finrank ℂ H := by
  exact_mod_cast Module.finrank_pos (R := ℂ) (M := H)

namespace Process
variable (P : Process Y ι H)

theorem positive_mass (hs : MeasurableSet s) : 0 ≤ normalized (H := H) ι (P.op s) :=
  mul_nonneg (inv_nonneg.mpr (dimension (H := H)).le) (trace_pos (P.positive s hs))

/-- `reference` in reference probability for an arbitrary outcome Choi instrument. -/
def reference : Measure Y :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (normalized (H := H) ι (P.op s)))
    (by rw [P.op.empty,map_zero,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := (P.op.m_iUnion hm hd).mapL (normalized (H := H) ι)
      rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => P.positive_mass (hm i)) h.summable])

theorem reference_apply (hs : MeasurableSet s) :
    P.reference s = ENNReal.ofReal (normalized (H := H) ι (P.op s)) :=
  Measure.ofMeasurable_apply _ hs

theorem reference_real (hs : MeasurableSet s) :
    P.reference.real s * (Module.finrank ℂ H : ℝ) = count (H := H) ι (P.op s) := by
  rw [Measure.real,P.reference_apply hs,ENNReal.toReal_ofReal (P.positive_mass hs),
    normalized,smul_apply,smul_eq_mul,mul_comm,← mul_assoc,
    mul_inv_cancel₀ (dimension (H := H)).ne',one_mul]

instance probability : IsProbabilityMeasure P.reference where
  measure_univ := by
    rw [P.reference_apply MeasurableSet.univ]
    change ENNReal.ofReal ((Module.finrank ℂ H : ℝ)⁻¹ *
      trace (sumBlocks (H := H) ι (P.op Set.univ))) = _
    rw [P.total,trace_one,inv_mul_cancel₀ (dimension (H := H)).ne',ENNReal.ofReal_one]

theorem absolutely (s : Set Y) (hs : MeasurableSet s) (hz : P.reference s = 0) :
    P.op s = 0 := by
  apply trace_zero (P.positive s hs)
  have hh := P.reference_real hs
  rw [Measure.real,hz,ENNReal.toReal_zero,zero_mul] at hh
  exact hh.symm


end Process
end Choi
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
