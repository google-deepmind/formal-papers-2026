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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounded control masks including discontinuous contour order tests
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {u : ℕ → Ω → ℂ} {v : ℕ → Y → ℂ} {f : Ω × Y → ℂ} {B C : ℝ}

omit [SFinite μ] in
open scoped Classical in
theorem Stable.piecewise {v : ℕ → Ω → ℂ} (h : Stable μ u) (k : Stable μ v)
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B)
    (hv : ∀ n, Measurable (v n)) (hc : ∀ n x, ‖v n x‖ ≤ C)
    {s : Set Ω} (hs : MeasurableSet s) :
    Stable μ (fun n => s.piecewise (u n) (v n)) := by
  intro f hf
  have h₁ := hf.indicator hs
  have h₂ := hf.indicator hs.compl
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete (h _ h₁)
  obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete (k _ h₂)
  refine ((hA.add hC).congr fun n => ?_).cauchySeq
  rw [← integral_add (h₁.bdd_mul (hu n).aestronglyMeasurable (Eventually.of_forall (hb n)))
    (h₂.bdd_mul (hv n).aestronglyMeasurable (Eventually.of_forall (hc n)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx,Set.piecewise]


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
