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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqDetector
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMixtures
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqFixed
public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One subsequence works for every fixed feedback instrument tree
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

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

open scoped Classical in
theorem Moments.tree [FiniteDimensional ℂ H] (hm : Moments T M z)
    (ha : 0 < a) (ht : 0 ≤ T) (h : Tree M T l v μ) (hl : 0 ≤ l)
    (hp : Tracked M l v) (hv : ∀ x, ‖v x‖ ^ 2 ≤ c) : Variation z μ := by
  induction h generalizing c with
  | endAt hr v S D =>
    refine local_event _ D (c := c) ?_ ((hp.advance S hl hr).fixed hm ha ht)
    intro x
    rw [outgoing_norm _ _ hr]
    exact hv x
  | @branch H G _ _ _ _ _ _ _ _ l b hb hr v S Y _ ν _ I K tail ih =>
    have hh (x y) :
        ‖send (I.stack y) (outgoing (M x).bath S l b (v x))‖^2 ≤ I.weight y * c := by
      refine (I.le_weight _ y).trans ?_
      rw [outgoing_norm _ _ hb]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine Variation.mixture K (Tree.branch hb hr v S I K tail).finite
      (fun x y => (tail y).finite x)
      (fun y => ih y (hl.trans hb) ((hp.advance S hl hb).push (I.stack y)) (fun x => hh x y))
      (I.weight_integrable.mul_const c) fun x y => ?_
    rw [Measure.real,(tail y).mass,ENNReal.toReal_ofReal (sq_nonneg _)]
    exact hh x y

open scoped Classical in
theorem Moments.observed (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T)
    (h : Feedback.Observed T M μ) : Variation z μ := by
  obtain ⟨H,nH,iH,cH,fH,u,hu,h⟩ := h
  refine hm.tree ha ht h le_rfl (Tracked.start hu) (c := 1) (fun x => ?_)
  rw [atom_norm,Bath.unit,hu,one_mul,one_pow]


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
