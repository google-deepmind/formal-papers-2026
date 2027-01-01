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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakScore
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqDetector
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMixtures

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single sequence controls all fixed Fock measurements with intermediate records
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
theorem Kernels.exposure [FiniteDimensional ℂ H] (hm : Kernels D z)
    (h : Exposure D A 1 l V μ) (hl : 0 ≤ l) (hp : Tracked D A l v V)
    (hv : ∀ x, ‖V x‖ ^ 2 ≤ c) : Variation z μ := by
  induction h generalizing c with
  | endAt hr V S B =>
    refine local_event _ B (c := c) ?_ (hm.fixed (hp.advance S hl hr))
    intro x
    rw [transit_norm _ _ _ hl (hl.trans hr)]
    exact hv x
  | @branch H F _ _ _ _ _ _ _ _ l b hb hr V S Y _ ν _ B K tail ih =>
    have hh (x y) :
        ‖send (B.stack y) (transit A (D x) S l b (V x))‖^2 ≤ B.weight y * c := by
      refine (B.le_weight _ y).trans ?_
      rw [transit_norm _ _ _ hl (hl.trans hb)]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine Variation.mixture K ((Exposure.branch hb hr V S B K tail).finite hl)
      (fun x y => (tail y).finite (hl.trans hb) x)
      (fun y => ih y (hl.trans hb) ((hp.advance S hl hb).push (B.stack y)) (fun x => hh x y))
      (B.weight_integrable.mul_const c) fun x y => ?_
    rw [Measure.real,(tail y).mass (hl.trans hb),ENNReal.toReal_ofReal (sq_nonneg _)]
    exact hh x y

open scoped Classical in
theorem Kernels.collected (hm : Kernels D z) (h : Collected G D μ) : Variation z μ := by
  obtain ⟨H,nH,iH,cH,fH,A,u,hu,h⟩ := h
  refine hm.exposure h le_rfl (Tracked.start hu) (c := 1) (fun x => ?_)
  rw [atom_norm,vacuum_norm,hu,one_mul,one_pow]

open scoped Classical in
theorem Kernels.recorded (hm : Kernels D z) (h : During.Recorded G D μ) : Variation z μ :=
  hm.collected (Boson.collected_iff.mpr h)


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
