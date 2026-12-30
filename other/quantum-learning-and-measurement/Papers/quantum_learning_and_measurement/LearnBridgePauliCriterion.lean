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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliEvents

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transfer of the five calibration conditions to every allowed transcript family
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

open QuantumLearning.Calibration
variable {D : Device.{u} a → Device.{u} a → ℝ} {R : Rule.{_, 0} Z}

/-- `Refines` is given by `∀ {Ω : Type} [MeasurableSpace Ω] {μ : Z → Measure Ω}, R μ →
Feedback.experiments T M μ`. -/
def Refines (R : Rule.{_, 0} Z) (T : ℝ) (M : Z → Device.{u} a) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Z → Measure Ω}, R μ → Feedback.experiments T M μ

theorem necessary {d : Z → Z → ℝ} (hr : Refines R T M)
    (hc : UniformCalibration R d) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Covered d := by
  refine Feedback.necessary (T := T) (M := M) ?_ hs ht
  intro ε hε
  obtain ⟨Ω,hΩ,μ,out,hp,h,hu⟩ := hc ε hε
  exact ⟨Ω,hΩ,μ,out,hp,hr h,hu⟩

theorem criterion [Nonempty Z] (ha : 0 < a) (hT : 0 < T) (h : Operational T D)
    (hi : Includes R (binary T M)) (hr : Refines R T M) :
    EquivalentConditions ha hT M D R := by
  have hp := Operational.continuous ha hT h
    (Policy.experiments_include T M) (Policy.experiments_regular ha hT.le M)
  obtain ⟨_,h₁,h₂,h₃⟩ := hp
  refine ⟨⟨fun hc => necessary hr hc (fun x y => h.symm _ _) (fun x y z => h.triangle _ _ _),
    ?_⟩,h₁,h₂,h₃⟩
  exact fun hc => hi.sufficient (h₃.mp (h₂.mp (h₁.mp hc)))

theorem qubit_criterion [Nonempty Z] (ha : 0 < a) (hT : 0 < T)
    (hi : Includes R (binary T M)) (hr : Refines R T M) :
    EquivalentConditions ha hT M (distance T id) R :=
  criterion ha hT (operational ha hT.le) hi hr


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
