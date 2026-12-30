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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakTests

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One subsequence for a countable family of bounded coefficients on different domains
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {I : Type} {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : ℝ}

open TopologicalSpace

open scoped Classical in
/-- `Stable` is given by `∀ f : Ω → ℂ, Integrable f μ → CauchySeq (fun n => ∫ x, u n x * f x ∂μ)`.
-/
def Stable (μ : Measure Ω) (u : ℕ → Ω → ℂ) :=
  ∀ f : Ω → ℂ, Integrable f μ → CauchySeq (fun n => ∫ x, u n x * f x ∂μ)

open scoped Classical in
theorem diagonal [Countable I] (ν : ∀ i, Measure (Y i))
    [∀ i, SecondCountableTopology (Lp ℂ 1 (ν i))]
    (u : ∀ i, ℕ → Y i → ℂ) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hu : ∀ i n, Measurable (u i n)) (hb : ∀ i n x, ‖u i n x‖ ≤ c i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Stable (ν i) (fun n => u i (φ n)) := by
  let D (i : I) := TopologicalSpace.denseSeq (Lp ℂ 1 (ν i))
  let U (n : ℕ) (k : I × ℕ) := test (ν k.1) (u k.1 n) (D k.1 k.2)
  let S (k : I × ℕ) := Metric.closedBall (0:ℂ) (c k.1 * ‖D k.1 k.2‖)
  have hs (k) : IsCompact (S k) := isCompact_closedBall _ _
  have he (n : ℕ) : ∀ k, U n k ∈ S k := by
    intro k
    simpa only [S,U,Metric.mem_closedBall,dist_zero_right] using
      bound (hb k.1 n) (D k.1 k.2)
  obtain ⟨L,_,φ,hφ,hL⟩ := (isCompact_pi_infinite hs).tendsto_subseq (x := U) he
  refine ⟨φ,hφ,fun i f hf => ?_⟩
  have h (k : ℕ) : CauchySeq (fun n => test (ν i) (u i (φ n)) (D i k)) :=
    (tendsto_pi_nhds.mp hL (i,k)).cauchySeq
  have eq (n : ℕ) : (∫ x, u i (φ n) x * f x ∂ν i) =
      test (ν i) (u i (φ n)) (hf.toL1 f) := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toL1] with x hx
    rw [hx]
  simp_rw [eq]
  exact complete (hc i) (fun n => hu i (φ n)) (fun n => hb i (φ n))
    _ (TopologicalSpace.denseRange_denseSeq _) h


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
