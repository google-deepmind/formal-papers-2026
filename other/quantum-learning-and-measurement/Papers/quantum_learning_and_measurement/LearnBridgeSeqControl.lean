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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqIntegrated
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqOutput
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqNecessary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Subsequence convergence for all bounded Pauli outputs and adaptive calibration laws
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Cq.Subsequence (Integrated)
open Spin.Actual (Session Physical)

open scoped Classical in
theorem fixed_policies (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Moments T M (z ∘ φ) ∧
      (∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
        (Q : X → Cq.State Ω I), Physical T M Q → Integrated (z ∘ φ) Q) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), Session T M μ →
        ∃ ν, IsProbabilityMeasure ν ∧ Converges (z ∘ φ) μ ν) := by
  obtain ⟨φ,hφ,hm,hu⟩ := universal ha ht M z
  refine ⟨φ,hφ,hm,fun Ω I _ _ _ Q h => ?_,hu⟩
  exact (hm.actual ha ht h).integrated h.enlarge.total


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
