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

public import Papers.quantum_learning_and_measurement.LearnBridgeSessionCons

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Five equivalent conditions for the actual qubit protocol class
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

open Calibration ProductTest

theorem fresh_cube [Fintype Ω] [MeasurableSingletonClass Ω] (P : Fin n → Z → Law Ω)
    (h : ∀ i, Fresh T M (fun x => record (P i x))) :
    Fresh T M (fun x => record (cube (fun i => P i x))) := by
  induction n with
  | zero =>
    have he (x : Z) : (fun i => P i x) = (Fin.elim0 : Fin 0 → Law Ω) :=
      funext fun i => i.elim0
    simp_rw [he]
    exact .fixed _
  | succ n ih =>
    simp_rw [prepend]
    exact ((h 0).prod (ih (fun i x => P i.succ x) (fun i => h i.succ))).map
      (measurable_of_countable _)

theorem includes (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    Includes (experiments T M) (binary T M) := by
  intro m n tests
  exact (fresh_cube (T := T) (M := M) (fun i x => iid (coin (binary T M (tests i) x)) n)
    (fun i => fresh_cube (fun _ : Fin n => fun x => coin (binary T M (tests i) x))
      (fun _ => (Single.bernoulli hT M (tests i)).fresh))).session

theorem continuous [Nonempty Z] (ha : 0 < a) (hT : 0 < T) (M : Z → Device.{u} a) :
    EquivalentConditions ha hT M (distance T id) (experiments T M) :=
  qubit_criterion ha hT (includes hT.le M) (refines T M)


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
