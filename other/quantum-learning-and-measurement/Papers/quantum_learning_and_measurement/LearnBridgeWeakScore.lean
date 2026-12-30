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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakIterate
public import Papers.quantum_learning_and_measurement.LearnBridgeFockEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Convergence of all vacuum expectations from only two-time weak convergence
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick

variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open Boson (Tracked transit transit_norm vacuum vacuum_norm Space Exposure Collected)
open Wick.During (Hold value)
open Wick.Readout (Budget)
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Setting (send)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Ω : Type} [MeasurableSpace Ω] {A : Budget ι G} {v : Hold ι H}
    {V : ∀ x, Joint (Space (D x).Space) H} {μ : X → Measure Ω} {l c : ℝ}

open scoped Classical in
theorem Kernels.score (h : Kernels D z) (A : Budget ι G)
    {f : List (Stamp ι) → ℂ} (hf : Tested f B) :
    CauchySeq (fun m => During.score A (D (z m)) f) :=
  Control.Subsequence.total _ (h.term A hf) _
    (Control.majorant_sum B (Receiver.growth M G)).summable (fun _ => During.term_bound A _ hf)

omit [CompleteSpace H] in
open scoped Classical in
theorem Kernels.value (h : Kernels D z) (A : Budget ι G) (v : Hold ι H) :
    CauchySeq (fun m => During.value A (D (z m)) v) := by
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (h.score A v.tested)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hL).cauchySeq

omit [CompleteSpace H] in
open scoped Classical in
theorem Kernels.fixed (h : Kernels D z) (hv : Tracked D A 1 v V) (W : H →L[ℂ] F) :
    CauchySeq (fun m => ‖send W (V (z m))‖^2) := by
  have he (x) : ‖send W (V x)‖^2 = During.value A (D x) (v.push W) :=
    ((hv.push W).mass x).symm
  simp_rw [he]
  exact h.value A _


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
