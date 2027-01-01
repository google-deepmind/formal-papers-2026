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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleTerminal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bounded-depth measured policy using only the exposed qubit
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

/-- `depth` in A bounded-depth measured policy using only the exposed qubit. -/
def depth : {l r : ℝ} → Plan l r → ℕ
  | _, _, .finish _ => 0
  | _, _, .step _ _ _ _ _ L => depth L + 1

/-- `basis` in A bounded-depth measured policy using only the exposed qubit. -/
def basis : {l r : ℝ} → Plan l r → Bool
  | _, _, .finish _ => false
  | _, _, .step _ _ isY _ _ _ => isY

theorem dimension : Module.finrank ℂ Space = 2 := by
  rw [show Module.finrank ℂ Space = Module.finrank ℂ (ℂ × ℂ) from
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).toLinearEquiv.finrank_eq]
  simp

/-- `input` is given by `atom (V x) (state isY)`. -/
def input (M : Z → Device.{u} a) (isY : Bool) (V : ∀ x, (M x).E) (x : Z) :=
  atom (V x) (state isY)

/-- `next` is given by `root • outcome isY p (C.run (M x).bath l b (prepare isY (V x)))`. -/
def next (M : Z → Device.{u} a) (l b : ℝ) (isY : Bool) (C : Clock)
    (V : ∀ x, (M x).E) (p : Bool) (x : Z) :=
  root • outcome isY p (C.run (M x).bath l b (prepare isY (V x)))

theorem next_input (hl : l ≤ b) (M : Z → Device.{u} a) (V : ∀ x, (M x).E) (p : Bool) :
    (fun x => send ((instrument isY nextY).stack p)
      (outgoing (M x).bath (pulse isY C).system l b (input M isY V x))) =
      input M nextY (next M l b isY C V p) := by
  funext x
  rw [input,run _ _ _ hl,update_vector]
  rfl

variable {μ : Bool → Z → Measure Ω}

theorem step (hl : l ≤ b) (hr : b ≤ r) (V : ∀ x, (M x).E)
    (hμ : ∀ p, Measured M r 2 n b (input M nextY (next M l b isY C V p)) (μ p)) :
    Measured M r 2 (n+1) l (input M isY V)
      (fun x => discreteKernel (fun p => μ p x) ∘ₘ reference fair) := by
  refine .branch dimension.le hl hr _ (pulse isY C) (instrument isY nextY)
    (fun x => discreteKernel (fun p => μ p x)) (fun p => ?_)
  rw [next_input isY nextY C hl M V p]
  exact hμ p


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
