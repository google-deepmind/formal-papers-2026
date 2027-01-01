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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakExposure
public import Papers.quantum_learning_and_measurement.LearnBridgeWeakQuantum
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqAdaptive
public import Papers.quantum_learning_and_measurement.LearnBridgeLabSession

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One subsequence works simultaneously for the fixed Gaussian experiments
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick

variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open Control.Cq.Subsequence (Integrated)
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

open scoped Classical in
theorem Kernels.session (hm : Kernels D z) (h : Lab.Session G D μ) : Variation z μ := by
  induction h with
  | start ν => exact Variation.same z ν
  | observe h => exact hm.recorded h.enlarge
  | randomize old K ih =>
    have hp := old.probability
    exact ih.next (fun _ => K) (fun t => Variation.same z (K t))
  | adaptive old K h ih =>
    have hp := old.probability
    exact ih.next K (fun t => hm.recorded (h t).enlarge)

open scoped Classical in
theorem fixed_policies (D : X → Spectrum ι M) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Kernels D (z ∘ φ) ∧
      (∀ (G : ℝ) (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
        (Q : X → Control.Cq.State Ω I), Lab.Physical G D Q → Integrated (z ∘ φ) Q) ∧
      (∀ (G : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), Lab.Session G D μ →
        ∃ ν, IsProbabilityMeasure ν ∧ Converges (z ∘ φ) μ ν) := by
  obtain ⟨φ,hφ,hm⟩ := extract D z
  refine ⟨φ,hφ,hm,fun _ _ _ _ _ _ _ h => hm.actual h,fun _ _ _ _ h => ?_⟩
  have hp := h.probability
  have hv := hm.session h
  exact ⟨hv.law,hv.probability,hv.converges⟩


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
