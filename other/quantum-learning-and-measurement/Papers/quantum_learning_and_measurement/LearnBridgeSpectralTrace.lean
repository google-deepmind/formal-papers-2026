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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpectrum
public import Papers.quantum_learning_and_measurement.LearnBridgeStrongRadon

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The trace reference of an arbitrary positive matrix-valued spectral law
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open Control.Readout Control.Feedback
open Control.Probe (Op)
variable {B : Op (Fiber ι)} {A : Set ℝ}

/-- `trace` is given by `∑ i, state (EuclideanSpace.basisFun ι ℂ i)`. -/
def trace (ι : Type) [Fintype ι] : Op (Fiber ι) →L[ℝ] ℝ :=
  ∑ i, state (EuclideanSpace.basisFun ι ℂ i)

theorem trace_sqrt (h : 0 ≤ B) :
    trace ι B = ∑ i, ‖CFC.sqrt B (EuclideanSpace.basisFun ι ℂ i)‖^2 := by
  rw [trace,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← state_effect,sqrt_effect h]

theorem trace_pos (h : 0 ≤ B) : 0 ≤ trace ι B := by
  rw [trace_sqrt h]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem trace_zero (h : 0 ≤ B) (hz : trace ι B = 0) : B = 0 := by
  rw [trace_sqrt h] at hz
  have hh := (Detector.opNorm_trace (EuclideanSpace.basisFun ι ℂ) (CFC.sqrt B)).trans_eq hz
  have he : CFC.sqrt B = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  rw [← sqrt_effect h,he]
  simp [effect]

/-- Fields of `MatrixLaw` for the trace reference of an arbitrary positive matrix-valued spectral
law: `μ`, `positive`, `budget`. -/
structure MatrixLaw (ι : Type) [Fintype ι] (M : ℝ) where
  /-- `MatrixLaw.μ` has type `VectorMeasure ℝ (Op (Fiber ι))`. -/
  μ : VectorMeasure ℝ (Op (Fiber ι))
  /-- `MatrixLaw.positive` has type `∀ A, MeasurableSet A → 0 ≤ μ A`. -/
  positive : ∀ A, MeasurableSet A → 0 ≤ μ A
  /-- `MatrixLaw.budget` has type `trace ι (μ Set.univ) ≤ M`. -/
  budget : trace ι (μ Set.univ) ≤ M

namespace MatrixLaw

variable (P : MatrixLaw ι M)

/-- `ν` in the trace reference of an arbitrary positive matrix-valued spectral law. -/
def ν : Measure ℝ :=
  Measure.ofMeasurable (fun A _ => ENNReal.ofReal (trace ι (P.μ A)))
    (by rw [P.μ.empty,map_zero,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := (P.μ.m_iUnion hm hd).mapL (trace ι)
      rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
        (fun i => trace_pos (P.positive _ (hm i))) h.summable])

theorem ν_apply (hA : MeasurableSet A) : P.ν A = ENNReal.ofReal (trace ι (P.μ A)) :=
  Measure.ofMeasurable_apply _ hA

instance finite : IsFiniteMeasure P.ν where
  measure_univ_lt_top := by rw [P.ν_apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

theorem ν_real (hA : MeasurableSet A) : P.ν.real A = trace ι (P.μ A) := by
  rw [Measure.real,P.ν_apply hA,ENNReal.toReal_ofReal (trace_pos (P.positive _ hA))]

theorem absolutely (A : Set ℝ) (hA : MeasurableSet A) (hz : P.ν A = 0) : P.μ A = 0 := by
  apply trace_zero (P.positive _ hA)
  rw [← P.ν_real hA,Measure.real,hz,ENNReal.toReal_zero]


end MatrixLaw
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
