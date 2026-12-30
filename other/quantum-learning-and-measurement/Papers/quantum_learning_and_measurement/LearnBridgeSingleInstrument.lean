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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleReference

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local projection and reinitialization of the exposed spin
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

/-- `root` is given by `↑(Real.sqrt 2)`. -/
def root : ℂ := ↑(Real.sqrt 2)

theorem root_sq : ‖root‖^2 = 2 := by
  rw [root,Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.sq_sqrt (by norm_num)]

/-- `branch` is given by `root • reset isY nextY pos`. -/
def branch := root • reset isY nextY pos

theorem mass (x : Space) : ‖branch isY nextY pos x‖^2 = 2 * ‖select isY pos x‖^2 := by
  rw [branch,op_smul,norm_smul,mul_pow,root_sq,prep]

theorem complete :
    effect (branch isY nextY true) + effect (branch isY nextY false) = (2:ℝ) • (1:Op Space) := by
  let A := branch isY nextY true
  let B := branch isY nextY false
  refine ContinuousLinearMap.coe_injective ?_
  refine (ext_inner_map _ _).mp (fun x => ?_)
  change inner ℂ ((effect A + effect B) x) x = inner ℂ ((2:ℝ) • x) x
  rw [op_add,inner_add_left,effect,effect,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,two_smul,inner_add_left]
  simp only [inner_self_eq_norm_sq_to_K]
  have h : ‖A x‖^2 + ‖B x‖^2 = ‖x‖^2 + ‖x‖^2 := by
    unfold A B
    rw [mass,mass,← mul_add,Register.select_norm,two_mul]
  exact_mod_cast h

/-- `instrument` in local projection and reinitialization of the exposed spin. -/
def instrument : Instrument (reference fair) Space Space where
  stack := branch isY nextY
  integrable := Integrable.of_finite
  total := by rw [fair_integral,complete,smul_smul]; norm_num

theorem update_vector (v : Q E) :
    send ((instrument isY nextY).stack pos) (place (1:ℂ) v) =
      atom (root • outcome isY pos v) (state nextY) := by
  change Readout.sendL (root • reset isY nextY pos) (place (1:ℂ) v) = _
  rw [map_smul,smul_apply]
  change root • send (reset isY nextY pos) _ = _
  rw [reset_vector,Joint.smul_atom]


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
