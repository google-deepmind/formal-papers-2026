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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakProducts
public import Papers.quantum_learning_and_measurement.LearnBridgeScoredPaths
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqResponse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All the finite Wick coefficients for any tested word converge on a common subsequence
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick

variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open Wick.During
open Wick.Readout (Budget)
open Control.Subsequence (add total)
variable {f : List (Stamp ι) → ℂ} (A : Budget ι G)

open scoped Classical in
theorem Kernels.iterated (h : Kernels D z) (hf : Tested f B)
    (l : List (Stamp ι)) (n : ℕ) (u : Labels ι k) :
    CauchySeq (fun m => Wick.average (D (z m)) (iterate A (D (z m)) f n) l u) := by
  induction n generalizing k with
  | zero => exact h.average hf l u
  | succ n ih =>
    let g := fun m (a : Receiver.Index ι) => ((source A).charge a : ℂ) *
      Wick.average (k := k+1) (D (z m)) (iterate A (D (z m)) f n) l (prepend a u)
    have hc : CauchySeq (fun m => ∑ a, g m a) := by
      refine add _ _ fun a => ?_
      obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (ih (k := k+1) (prepend a u))
      exact (hL.const_mul _).cauchySeq
    obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ((hL.div_const 2).congr fun m => ?_).cauchySeq
    rw [iterate_succ]
    unfold g
    rw [(source A).average_full (D (z m)) (iterate_test A (D (z m)) hf n)]
    ring

open scoped Classical in
theorem Kernels.term (h : Kernels D z) (hf : Tested f B) (n : ℕ) :
    CauchySeq (fun m => During.term A (D (z m)) f n) := by
  have hh := h.iterated A hf [] n (k := 0) Fin.elim0
  simp_rw [Wick.average_zero] at hh
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hh
  exact (hL.div_const _).cauchySeq


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
