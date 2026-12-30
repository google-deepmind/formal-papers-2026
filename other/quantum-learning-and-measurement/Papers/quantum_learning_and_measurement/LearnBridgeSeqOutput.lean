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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqRelease
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMix
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqFixed
public import Papers.quantum_learning_and_measurement.LearnBridgePauliProcedure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace norm Cauchy for every fixed finite quantum policy with arbitrary records
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Stationary.Boson (divisor shrink shrink_small shrink_cancel)
open Stationary.Boson.Dilation (Cell Register store recover)
open Probe Setting Readout Volterra Joint Feedback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l b t r c : ℝ}
variable {v : ∀ x, Joint (M x).E H}

open Cq.Subsequence
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {Q : X → Cq.State Ω I}

open scoped Classical in
theorem Moments.procedure [FiniteDimensional ℂ H] (hm : Moments T M z)
    (ha : 0 < a) (ht : 0 ≤ T) (h : Cq.Procedure M T l v Q) (hl : 0 ≤ l)
    (hp : Tracked M l v) (hv : ∀ x, ‖v x‖ ^ 2 ≤ c) : Uniform z Q := by
  induction h generalizing c with
  | finish hr v S L ω =>
    refine terminal _ L ω (c := c) ?_ ((hp.advance S hl hr).fixed hm ha ht)
    intro x
    rw [outgoing_norm _ _ hr]
    exact hv x
  | @branch H G _ _ _ _ _ _ _ _ l b hb hr v S Y _ ν _ B K hK tail ih =>
    have hh (x y) :
        ‖send (B.stack y) (outgoing (M x).bath S l b (v x))‖^2 ≤ B.weight y * c := by
      refine (B.le_weight _ y).trans ?_
      rw [outgoing_norm _ _ hb]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine mixture K hK
      (fun y => ih y (hl.trans hb) ((hp.advance S hl hb).push (B.stack y)) (fun x => hh x y))
      (B.weight_integrable.mul_const c) fun x y => ?_
    rw [(tail y).total]
    exact hh x y

open scoped Classical in
theorem Moments.output (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Cq.Physical T M Q) : Half z Q := by
  refine Uniform.half ?_ h.total
  obtain ⟨H,nH,iH,cH,fH,u,hu,h⟩ := h
  refine hm.procedure ha ht h le_rfl (Tracked.start hu) (c := 1) (fun x => ?_)
  rw [atom_norm,Bath.unit,hu,one_mul,one_pow]

open scoped Classical in
theorem Moments.actual (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Spin.Actual.Physical T M Q) : Half z Q := hm.output ha ht h.enlarge


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
