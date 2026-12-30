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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleChoose

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Randomized selection of single-spin protocols at a bounded intervention depth
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

namespace Single
open Register (place select)
open Volterra (evolve evolve_intertwine)
open Joint (interaction interaction_generator)
open Setting (send_atom)
open Probe (coin coin_bounds)
open Readout (effect reduced)
variable (isY nextY pos imag : Bool) (C : Clock)

open QuantumLearning.ProductTest (Law)
variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

theorem more (h : Measured M r d n l v μ) {k : ℕ} (hk : n ≤ k) :
    Measured M r d k l v μ := by
  induction h generalizing k with
  | finish hd h v S B => exact .finish hd h v S B
  | branch hd hl hr v S B K tail ih =>
    cases k
    · omega
    exact .branch hd hl hr v S B K (fun y => ih y (by omega))

/-- `Possible` is given by `∃ (k : ℕ) (isY : Bool) (μ : Z → Measure Bool), Measured M T 2 k 0
(input M isY (fun x => (M x).bath.e)) μ ∧ ∀ x, (μ x).real {true} = p x`. -/
def Possible (T : ℝ) (M : Z → Device.{u} a) (p : Z → ℝ) : Prop :=
  ∃ (k : ℕ) (isY : Bool) (μ : Z → Measure Bool),
    Measured M T 2 k 0 (input M isY (fun x => (M x).bath.e)) μ ∧
      ∀ x, (μ x).real {true} = p x

theorem Possible.actual {p : Z → ℝ} (hp : Possible T M p) :
    ∃ μ : Z → Measure Bool, Observed T M μ ∧ ∀ x, (μ x).real {true} = p x := by
  obtain ⟨k,i,μ,h,he⟩ := hp
  exact ⟨μ,⟨ℂ,_,_,_,inferInstance,2,k,state i,unit _,h⟩,he⟩

theorem random (hT : 0 ≤ T) (w : Lottery J) {p : J → Z → ℝ}
    (h : ∀ j, Possible T M (p j)) : Possible T M (fun x => w.average fun j => p j x) := by
  choose k f μ hμ he using h
  let m := univ.sup k
  have hm (j : J) : Measured M T 2 m 0 (input M (f j) (fun x => (M x).bath.e)) (μ j) :=
    more (hμ j) (le_sup (f := k) (mem_univ j))
  let K (x : Z) := discreteKernel (fun j => μ j x)
  refine ⟨m+1,false,fun x => K x ∘ₘ reference w,
    .branch dimension.le (le_refl 0) hT _ Drive.bare (choice w f) K ?_,fun x => ?_⟩
  · intro j
    rw [show input M false (fun x => (M x).bath.e) =
      (fun x => atom (M x).bath.e (state false)) from rfl,initial]
    exact hm j
  exact (evaluateKernel w _ (fun j => (hμ j).enlarge.finite x)
    (measurableSet_singleton true)).trans (congrArg w.average (funext fun j => he j x))


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
