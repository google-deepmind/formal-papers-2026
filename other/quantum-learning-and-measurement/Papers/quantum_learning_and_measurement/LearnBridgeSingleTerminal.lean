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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Final report and homogeneity of the subsequent experiment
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

open Readout (two two_effect)
variable {z : ℂ}

theorem scaled_positive (hz : ‖z‖ = 1) : 0 ≤ coin imag z • (1:Op Space) :=
  smul_nonneg (coin_bounds imag hz).1 zero_le_one

theorem scaled_bound (hz : ‖z‖ = 1) : coin imag z • (1:Op Space) ≤ 1 :=
  (smul_le_smul_of_nonneg_right (coin_bounds imag hz).2
    (zero_le_one (α := Op Space))).trans_eq (one_smul _ _)

/-- `report` is given by `two (scaled_positive imag hz) (scaled_bound imag hz)`. -/
def report (hz : ‖z‖ = 1) := two (scaled_positive imag hz) (scaled_bound imag hz)

theorem report_value (hz : ‖z‖ = 1) (M : Bath E a) (hl : l ≤ r) (v : E) :
    ((report imag hz).localLaw (outgoing M Drive.bare.system l r
      (atom v (state false)))).real {true} = coin imag z * ‖v‖^2 := by
  rw [Measure.real,Detector.local_apply _ _ (measurableSet_singleton true),
    ENNReal.toReal_ofReal (sq_nonneg _),← Readout.reduced_effect,report,two_effect,
    map_smul,Readout.reduced_one,Feedback.outgoing_norm _ _ hl,atom_norm,unit,mul_one]
  rfl

theorem selected_smul (c : ℂ) (v : Q E) :
    outcome isY pos (c • v) = c • outcome isY pos v := by
  rw [← Register.select_outcome,← Register.select_outcome,map_smul]

variable [CompleteSpace E]

theorem homogeneous (L : Plan l r) (M : Bath E a) (c : ℂ) (z : ℂ) (v : E) :
    L.mass M imag z (c • v) = ‖c‖^2 * L.mass M imag z v := by
  induction L generalizing z v with
  | finish hl =>
    rw [Plan.mass,Plan.mass,norm_smul,mul_pow]
    ring
  | step hl C isY f hf tail ih =>
    simp only [Plan.mass,map_smul,selected_smul,ih,mul_add]


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
