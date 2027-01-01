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

public import Papers.quantum_learning_and_measurement.ReceiverSkySphere

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical angular sampling and model-based identifiability on a sphere
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `percentage` is given by `100 * μ.real s / μ.real univ`. -/
def percentage (μ : Measure Ω) (s : Set Ω) : ℝ := 100 * μ.real s / μ.real univ

theorem point_and_pattern (μ : Measure Ω) [NullSingletonClass μ] (hμ : 0 < μ.real univ)
    (d : Ω → Direction) (e : ℝ) (a : Ω) :
    percentage μ {a} = 0 ∧ percentage μ {b | identified e (d b)} = 100 := by
  refine ⟨?_,full_measure μ d e hμ⟩
  simp [percentage,measureReal_def]

theorem finite_points (μ : Measure Ω) [NullSingletonClass μ] {s : Set Ω} (hs : s.Finite) :
    percentage μ s = 0 := by
  rw [percentage,measureReal_def,hs.measure_zero μ]
  simp

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
