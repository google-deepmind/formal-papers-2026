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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliCriterion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realization of the pulsed interaction on just one qubit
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

/-- Abbreviation for `Q ℂ`. -/
abbrev Space := Q ℂ

/-- `state` is given by `prepare isY (1:ℂ)`. -/
def state := prepare isY (1:ℂ)

theorem unit : ‖state isY‖ = 1 := (Register.prepare_unit _ _).trans norm_one

/-- `pulse` in realization of the pulsed interaction on just one qubit. -/
def pulse : Drive ℂ where
  input := state isY
  unit := unit isY
  U t := gate (C.label t).1 (C.label t).2
  strong := C.strong (f := fun j g _ => gate j g) fun _ _ => stronglyMeasurable_const
  left _ := gate_inverse _ _
  right _ := inverse_gate _ _

theorem axis (k : Fin 3) (t : ℝ) :
    (pulse isY C).system.field k t = Register.orientedSpin (C.label t).1 (C.label t).2 k := rfl

variable [CompleteSpace E]

theorem run (M : Bath E a) (hl : l ≤ b) (v : E) :
    outgoing M (pulse isY C).system l b (atom v (state isY)) =
      place (1:ℂ) (C.run M l b (prepare isY v)) := by
  have hh (t) (_ : t ∈ Set.Ico l b) (w : Q E) :
      place (1:ℂ) (C.gen M t w) = interaction (pulse isY C).system M t (place (1:ℂ) w) := by
    simp only [interaction,axis,Clock.gen,Register.dressed_place]
  rw [Clock.run,evolve_intertwine (C.generator M) (interaction_generator _ _) hl _
    hh,Register.place_prepare]
  rfl

/-- `reset` is given by `(prepare nextY).comp (select isY pos)`. -/
def reset : Op Space := (prepare nextY).comp (select isY pos)

omit [CompleteSpace E] in
theorem reset_vector (v : Q E) :
    send (reset isY nextY pos) (place (1:ℂ) v) = atom (outcome isY pos v) (state nextY) := by
  rw [reset,← Feedback.send_comp,Register.select_place,send_atom]
  rfl

theorem prep (v : Space) : ‖reset isY nextY pos v‖ = ‖select isY pos v‖ :=
  Register.prepare_unit _ _


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
