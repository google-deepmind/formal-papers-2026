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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqObserved
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqAdaptive
public import Papers.quantum_learning_and_measurement.LearnBridgeSession

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single subsequence for every fixed finite adaptive calibration with real Pauli controls
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Spin.Actual
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

open scoped Classical in
theorem Moments.session (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Session T M μ) : Variation z μ := by
  induction h with
  | start ν => exact Variation.same z ν
  | observe h => exact hm.observed ha ht h.enlarge
  | randomize old K ih =>
    have hp := old.probability
    exact ih.next (fun _ => K) (fun t => Variation.same z (K t))
  | adaptive old K h ih =>
    have hp := old.probability
    exact ih.next K (fun t => hm.observed ha ht (h t).enlarge)

open scoped Classical in
theorem universal (ha : 0 < a) (ht : 0 ≤ T) (M : X → Device.{u} a) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Moments T M (z ∘ φ) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), Session T M μ →
        ∃ ν, IsProbabilityMeasure ν ∧ Converges (z ∘ φ) μ ν := by
  obtain ⟨φ,hφ,hm⟩ := extract T ha M z
  refine ⟨φ,hφ,hm,fun Ω _ μ h => ?_⟩
  have hp := h.probability
  have hv := hm.session ha ht h
  exact ⟨hv.law,hv.probability,hv.converges⟩


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
