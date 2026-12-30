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

public import Papers.quantum_learning_and_measurement.ReceiverSkyDecode

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reconstructing the retarded quadrupole on a source-centred sphere
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Inclination cosine, azimuth of the line of nodes and a polarization basis.
The radius and the orbital elements apart from phase are held fixed. -/
structure Direction where
  /-- `Direction.q` has type `ℝ`. -/
  q : ℝ
  /-- `Direction.bound` has type `|q| ≤ 1`. -/
  bound : |q| ≤ 1
  /-- `Direction.node` has type `ℝ`. -/
  node : ℝ
  /-- `Direction.frame` has type `ℂ`. -/
  frame : ℂ
  /-- `Direction.unit` has type `‖frame‖ = 1`. -/
  unit : ‖frame‖ = 1

/-- `atDirection` in reconstructing the retarded quadrupole on a source-centred sphere. -/
def atDirection (e p : ℝ) (d : Direction) : Orbit :=
  { solar e p with aspect := d.q, phase := p-d.node }

/-- `pattern` is given by `d.frame * (atDirection e p d).incident t`. -/
def pattern (e p : ℝ) (d : Direction) (t : ℝ) :=
  d.frame * (atDirection e p d).incident t

/-- `advance` is given by `2*rate*(t-50000)-2*d.node`. -/
def advance (d : Direction) (t : ℝ) := 2*rate*(t-50000)-2*d.node

/-- `predict` in reconstructing the retarded quadrupole on a source-centred sphere. -/
def predict (r : Bool → ℝ) (d : Direction) (t : ℝ) :=
  let δ := advance d t
  d.frame * ((amplitude:ℂ) *
    (⟨(1+d.q^2)*(cosine r * Real.cos δ - sine r * Real.sin δ),
      2*d.q*(sine r * Real.cos δ + cosine r * Real.sin δ)⟩ : ℂ))

theorem angular_recovery (e p : ℝ) (d : Direction) (t : ℝ) :
    predict (record (middle e p)) d t = pattern e p d t := by
  have h : 2*(atDirection e p d).angle t = middle e p + advance d t := by
    simp only [atDirection,solar,Orbit.angle,middle,advance]
    ring
  simp only [predict,(recover _).1,(recover _).2,pattern,Orbit.retarded,
    Orbit.harmonic,h,Real.cos_add,Real.sin_add]
  rfl

/-- `identified` is given by `∀ p p' : ℝ, record (middle e p) = record (middle e p') → ∀ t,
pattern e p d t = pattern e p' d t`. -/
def identified (e : ℝ) (d : Direction) : Prop := ∀ p p' : ℝ,
  record (middle e p) = record (middle e p') → ∀ t, pattern e p d t = pattern e p' d t

theorem all_directions (e : ℝ) (d : Direction) : identified e d := by
  intro p p' h t
  rw [← angular_recovery, ← angular_recovery,h]

open MeasureTheory

theorem full_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → Direction) (e : ℝ) (hμ : 0 < μ.real univ) :
    100 * μ.real {a | identified e (d a)} / μ.real univ = 100 := by
  have h : {a | identified e (d a)} = univ := Set.eq_univ_of_forall fun _ => all_directions _ _
  rw [h,mul_div_cancel_right₀ _ hμ.ne']

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
