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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqAnswer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary output encoding commutes with composition by a measurable continuation
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Matrix ProbabilityTheory
namespace Register
variable (K : Kernel Y Ω) (h : State.Bundle ν (fun y => encoded (K y) s))

theorem bit_integral (hs : MeasurableSet s) (hf : ∀ y, IsFiniteMeasure (K y))
    (hi : Integrable (fun y => bit (K y) s) ν) :
    (∫ y, bit (K y) s ∂ν) = bit (K ∘ₘ ν) s := by
  apply Matrix.ext
  intro i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  change L (∫ y, bit (K y) s ∂ν) = bit (K ∘ₘ ν) s i j
  rw [← L.integral_comp_comm hi]
  change (∫ y, bit (K y) s i j ∂ν) = bit (K ∘ₘ ν) s i j
  by_cases hij : i = j
  · subst j
    simp_rw [bit,diagonal_apply_eq]
    rw [integral_complex_ofReal,Feedback.real_integral K ν
      (show MeasurableSet (labels s i) from by
        cases i
        · exact hs.compl
        · exact hs) hf]
  simp [bit,diagonal_apply_ne _ hij]

theorem bit_value (μ : Measure Ω) {t : Set Unit} (ht : MeasurableSet t) (h : () ∈ t) :
    (encoded μ s).op t = bit μ s := VectorMeasure.dirac_apply_of_mem ht h

theorem bit_zero (μ : Measure Ω) {t : Set Unit} (h : () ∉ t) :
    (encoded μ s).op t = 0 := VectorMeasure.dirac_apply_of_notMem h

theorem mix (hs : MeasurableSet s) (hf : ∀ y, IsFiniteMeasure (K y)) :
    h.mix = encoded (K ∘ₘ ν) s := by
  have he : h.mix.op = (encoded (K ∘ₘ ν) s).op := by
    apply VectorMeasure.ext
    intro t ht
    rw [h.mix_apply]
    by_cases hp : () ∈ t
    · have hi := h.integrable ht
      simp_rw [fun μ => bit_value (s := s) μ ht hp] at hi ⊢
      exact bit_integral K hs hf hi
    simp_rw [fun μ => bit_zero (s := s) μ hp]
    exact integral_zero _ _
  exact (show Function.Injective (@State.op Unit Bool _ _ _) from by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ h
    cases h
    rfl) he


end Register
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
