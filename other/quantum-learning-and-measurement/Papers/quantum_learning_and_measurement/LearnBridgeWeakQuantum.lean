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
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqRelease
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMix
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqIntegrated
public import Papers.quantum_learning_and_measurement.LearnBridgeLabProcedure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint trace-norm convergence for every fixed Fock output receiver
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

open Control.Cq.Subsequence
variable {I : Type} [Fintype I] [DecidableEq I] {Q : X → Control.Cq.State Ω I}

open scoped Classical in
theorem Kernels.procedure [FiniteDimensional ℂ H] (hm : Kernels D z)
    (h : Control.Cq.Field.Procedure D A 1 l V Q) (hl : 0 ≤ l)
    (hp : Tracked D A l v V) (hv : ∀ x, ‖V x‖ ^ 2 ≤ c) : Uniform z Q := by
  induction h generalizing c with
  | finish hr V S L ω =>
    refine terminal _ L ω (c := c) ?_ (hm.fixed (hp.advance S hl hr))
    intro x
    rw [transit_norm _ _ _ hl (hl.trans hr)]
    exact hv x
  | @branch H F _ _ _ _ _ _ _ _ l b hb hr V S Y _ ν _ B K hK tail ih =>
    have hh (x y) :
        ‖send (B.stack y) (transit A (D x) S l b (V x))‖^2 ≤ B.weight y * c := by
      refine (B.le_weight _ y).trans ?_
      rw [transit_norm _ _ _ hl (hl.trans hb)]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine mixture K hK
      (fun y => ih y (hl.trans hb) ((hp.advance S hl hb).push (B.stack y)) (fun x => hh x y))
      (B.weight_integrable.mul_const c) fun x y => ?_
    rw [(tail y).total (hl.trans hb)]
    exact hh x y

open scoped Classical in
theorem Kernels.output (hm : Kernels D z) (h : Control.Cq.Field.Physical G D Q) : Half z Q := by
  refine Uniform.half ?_ h.total
  obtain ⟨H,nH,iH,cH,fH,A,u,hu,h⟩ := h
  refine hm.procedure h le_rfl (Tracked.start hu) (c := 1) (fun x => ?_)
  rw [atom_norm,vacuum_norm,hu,one_mul,one_pow]

open scoped Classical in
theorem Kernels.actual (hm : Kernels D z) (h : Lab.Physical G D Q) : Integrated z Q :=
  (hm.output h.enlarge).integrated h.enlarge.total


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
