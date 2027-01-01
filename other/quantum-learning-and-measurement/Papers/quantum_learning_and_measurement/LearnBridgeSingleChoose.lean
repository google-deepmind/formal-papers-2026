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

public import Papers.quantum_learning_and_measurement.LearnBridgeSinglePlan

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Initialize a randomly selected schedule at time zero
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

/-- `align` is given by `if isY then rotate 0 else 1`. -/
def align : Op Space := if isY then rotate 0 else 1

theorem align_effect : effect (align isY) = 1 := by
  change star (align isY) * align isY = 1
  cases isY <;> simp [align,star_rotate,rotate_square]

theorem align_state : align isY (state false) = state isY := by
  cases isY
  · rfl
  change (rotate 0) (prepZ (1:ℂ)) = prepX 1
  apply Spin.ext <;> simp [rotate,pauli,fst_X,snd_X,fst_Z,snd_Z,
    (prepZ_apply (1:ℂ)).1,(prepZ_apply (1:ℂ)).2,(prepX_apply (1:ℂ)).1,(prepX_apply (1:ℂ)).2]

/-- `choice` in initialize a randomly selected schedule at time zero. -/
def choice (p : Lottery J) (f : J → Bool) : Instrument (reference p) Space Space where
  stack j := align (f j)
  integrable := Integrable.of_finite
  total := by
    simp_rw [align_effect]
    exact (reference_integral _ _).trans (p.constant _)

theorem at_zero (M : Bath E a) (v : Joint E Space) :
    outgoing M Drive.bare.system 0 0 v = v := by
  rw [Feedback.outgoing,evolve,Series.value,tsum_eq_single 0]
  · rw [pow_zero,one_smul,Volterra.terms,Volterra.iter]
    rfl
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [Volterra.terms,Volterra.iter]

theorem initial (M : Z → Device.{u} a) (p : Lottery J) (f : J → Bool) (j : J) :
    (fun x => send ((choice p f).stack j) (outgoing (M x).bath Drive.bare.system 0 0
      (atom (M x).bath.e (state false)))) = input M (f j) (fun x => (M x).bath.e) := by
  funext x
  rw [at_zero,send_atom]
  change atom _ (align (f j) _) = _
  rw [align_state]
  rfl


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
