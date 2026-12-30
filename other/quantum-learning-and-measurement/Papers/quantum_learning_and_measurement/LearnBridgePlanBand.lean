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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanBook

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One parallel pass of the survey, conditional early stopping and the pilot
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

open scoped Classical in
/-- `ref` is given by `Project.estimator R.B R.T R.s (R.tolerance ℓ) ℓ x`. -/
def ref (x : R.Early ℓ) :=
  Project.estimator R.B R.T R.s (R.tolerance ℓ) ℓ x

open scoped Classical in
/-- `verdict` is given by `Gate.final R.B R.T (Gate.scale ι M R.s) (R.tolerance ℓ) (R.ref x a) (y
a)`. -/
def verdict (x : R.Early ℓ) (y : R.Tests ℓ) (a : Project.Index ℓ) :=
  Gate.final R.B R.T (Gate.scale ι M R.s) (R.tolerance ℓ) (R.ref x a) (y a)

open scoped Classical in
/-- `billEarly` is given by `∑ _ : Project.Index ℓ, width ι * Project.trials R.B R.s (R.tolerance
ℓ) ℓ`. -/
def billEarly (ℓ : ℕ) :=
  ∑ _ : Project.Index ℓ, width ι * Project.trials R.B R.s (R.tolerance ℓ) ℓ

open scoped Classical in
/-- `billTests` is given by `∑ a : Project.Index ℓ, Gate.work R.B R.T (Gate.scale ι M R.s)
(R.tolerance ℓ) (R.ref x a) (y a)`. -/
def billTests (x : R.Early ℓ) (y : R.Tests ℓ) :=
  ∑ a : Project.Index ℓ, Gate.work R.B R.T (Gate.scale ι M R.s)
    (R.tolerance ℓ) (R.ref x a) (y a)

open scoped Classical in
/-- `billLate` is given by `∑ a : Project.Index ℓ, (R.D ℓ).price (z a)`. -/
def billLate (z : R.Late ℓ) :=
  ∑ a : Project.Index ℓ, (R.D ℓ).price (z a)

open scoped Classical in
/-- `charge` is given by `R.billEarly ℓ + (R.billTests w.1 w.2.1 + R.billLate w.2.2)`. -/
def charge (w : R.Draw ℓ) := R.billEarly ℓ + (R.billTests w.1 w.2.1 + R.billLate w.2.2)

open scoped Classical in
/-- `recorded` is given by `(w.1,R.verdict w.1 w.2.1,w.2.2)`. -/
def recorded (w : R.Draw ℓ) : R.Transcript ℓ := (w.1,R.verdict w.1 w.2.1,w.2.2)

open scoped Classical in
theorem run_early (ℓ : ℕ) :
    Routine (Hardware ι M G R.B) 1
      (fun P f => (R.early P ℓ).avg fun x => f x (R.billEarly ℓ)) :=
  Routine.stocks (U := fun _ : Project.Index ℓ =>
    Data ι (Project.trials R.B R.s (R.tolerance ℓ) ℓ)) (fun _ _ _ => false)
    (fun i P => observe R.B R.T P i.val (Project.trials R.B R.s (R.tolerance ℓ) ℓ))
    (fun _ => width ι * Project.trials R.B R.s (R.tolerance ℓ) ℓ)
    (fun i => one_batch ι R.B R.T i.val (Project.trials R.B R.s (R.tolerance ℓ) ℓ))

open scoped Classical in
theorem run_tests (ℓ : ℕ) :
    Shared (Hardware ι M G R.B) R.N
      (fun x P f => (R.testing P ℓ).avg fun y =>
        f (R.verdict x y) (R.billTests x y)) := by
  have hu : Shared (Hardware ι M G R.B) (Gate.rounds R.N ℓ)
      (fun x P f => (R.testing P ℓ).avg fun y =>
        f (R.verdict x y) (R.billTests x y)) :=
    Shared.family (U := fun _ : Project.Index ℓ => Sheet ι (R.tests ℓ))
      (V := fun _ => Prop) (fun _ => False)
      (fun i P => screen R.B R.T P i.val (R.tests ℓ))
      (fun x i => Gate.final R.B R.T (Gate.scale ι M R.s) (R.tolerance ℓ) (R.ref x i))
      (fun x i => Gate.work R.B R.T (Gate.scale ι M R.s) (R.tolerance ℓ) (R.ref x i))
      (fun i => Plan.run R.B R.T i.val (Gate.scale ι M R.s) (R.tolerance ℓ)
        (fun x => R.ref x i) (R.tests ℓ))
  obtain ⟨D,Q,ht,he⟩ := hu
  exact ⟨D,Q,fun a y => (ht a y).delay (Gate.rounds_trim R.N ℓ).count,he⟩

variable [Nonempty ι]

open scoped Classical in
theorem run_late (ℓ : ℕ) :
    Routine (Hardware ι M G R.B) (R.N+1)
      (fun P f => (R.late P ℓ).avg fun z => f z (R.billLate z)) :=
  Routine.family (U := fun _ : Project.Index ℓ => (R.D ℓ).Record ι)
    (fun _ => (R.D ℓ).dummy ι)
    (fun i P => (R.D ℓ).law R.B R.T P i.val)
    (fun _ y => (R.D ℓ).price y)
    (fun i => (R.D ℓ).run ι R.B R.T i.val R.N (fun h => by
      rw [D,Gate.reportingRule,h]
      rfl))

open scoped Classical in
/-- `execute` is given by `fun P f => (R.prob P ℓ).avg fun w => f (R.recorded w) (R.charge w)`. -/
def execute (ℓ : ℕ) : Eval (Spectrum ι M) (R.Transcript ℓ) :=
  fun P f => (R.prob P ℓ).avg fun w => f (R.recorded w) (R.charge w)

open scoped Classical in
theorem executed (ℓ : ℕ) :
    Routine (Hardware ι M G R.B) (R.N+1) (R.execute ℓ) := by
  have he := ((R.run_tests ℓ).parallel (Shared.fixed (R.run_late ℓ))).attach (R.run_early ℓ)
  refine Eq.mp (congrArg (Routine (Hardware ι M G R.B) (R.N+1)) ?_) he
  funext P f
  simp only [execute,prob_avg,recorded,Fleet.both,charge]


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
