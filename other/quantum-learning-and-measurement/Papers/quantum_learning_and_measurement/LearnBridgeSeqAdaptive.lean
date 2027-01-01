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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqTransfer
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMixtures

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transfer of total variation convergence under arbitrary adaptive continuation kernels
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open QuantumLearning.Control.Feedback (real_integral)

open scoped Classical in
theorem change_kernel (ν ρ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {ε : ℝ} (h : ∀ s : Set Ω, MeasurableSet s → |ν.real s - ρ.real s| ≤ ε)
    (K : Kernel Ω Y) [IsMarkovKernel K] {s : Set Y} (hs : MeasurableSet s) :
    |(K ∘ₘ ν).real s - (K ∘ₘ ρ).real s| ≤ ε := by
  rw [← real_integral _ _ hs (fun _ => inferInstance),← real_integral _ _ hs (fun _ =>
      inferInstance)]
  refine change_bound ν ρ h (K.measurable_coe hs).ennreal_toReal fun y => ⟨measureReal_nonneg,?_⟩
  exact (measureReal_mono (μ := K y) (Set.subset_univ s)).trans_eq (by simp)

open scoped Classical in
theorem Variation.same (z : ℕ → X) (ν : Measure Ω) : Variation z (fun _ => ν) := by
  intro ε he
  exact ⟨0,fun _ _ _ _ _ _ => by simpa using he⟩

open scoped Classical in
theorem Variation.next [∀ x, IsProbabilityMeasure (μ x)] (h : Variation z μ)
    (K : X → Kernel Ω Y) [∀ x, IsMarkovKernel (K x)]
    (hK : ∀ t, Variation z (fun x => K x t)) :
    Variation z (fun x => K x ∘ₘ μ x) := by
  have hp := h.probability
  have ht : Variation z (fun x => K x ∘ₘ h.law) :=
    Variation.mixture K (fun _ => inferInstance) (fun _ _ => inferInstance)
      hK (integrable_const (1:ℝ)) (fun _ _ => by simp)
  intro ε he
  obtain ⟨N,hN⟩ := ht (ε/3) (by positivity)
  obtain ⟨L,hL⟩ := h.converges (ε/3) (by positivity)
  refine ⟨max N L,fun n hn m hm s hs => ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have htest (i) (hi : L ≤ i) := change_kernel (μ (z i)) h.law
    (fun t ht => (hL i hi t ht).le) (K (z i)) hs
  obtain ⟨hl,hu⟩ := abs_lt.mp (hN n hn₁ m hm₁ s hs)
  obtain ⟨hl₁,hu₁⟩ := abs_le.mp (htest n hn₂)
  obtain ⟨hl₂,hu₂⟩ := abs_le.mp (htest m hm₂)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
