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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkLiveSweep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Parallel execution of the anchor, screening, pilot and reporting stages
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]
open Fleet

omit [Nonempty ι] in
open scoped Classical in
theorem lo_no_pilot (n : d₀.lo) : (d₀.slot n).pre = 0 := by
  have h : ¬(s = 1 ∧ d₀.r ≠ 0) := fun he => (d₀.lo_mem n).2 (Or.inl he.1.le)
  rw [slot,Issue.order,ite_eq_right h]
  rfl

omit [Nonempty ι] in
open scoped Classical in
theorem single_no_pilot (n : ℤ) (hm : d₀.m = 0) : (d₀.slot n).pre = 0 := by
  have h : ¬(s = 1 ∧ d₀.r ≠ 0) := fun he => d₀.ladder.feedback he.2 hm
  rw [slot,Issue.order,ite_eq_right h]
  rfl

open scoped Classical in
theorem run_low :
    Routine (Hardware ι M G d₀.device) 1
      (fun P f => (d₀.survey P).avg fun x => f x (d₀.billEarly x)) :=
  Routine.family (U := fun i : d₀.lo => (d₀.slot i).Record ι)
    (fun i => (d₀.slot i).dummy ι)
    (fun i P => (d₀.slot i).law d₀.device d₀.tune P i)
    (fun i y => (d₀.slot i).price y)
    (fun i => (d₀.slot i).direct ι d₀.device d₀.tune i (d₀.lo_no_pilot i))

open scoped Classical in
theorem run_late :
    Routine (Hardware ι M G d₀.device) (d₀.m+1)
      (fun P f => (d₀.last P).avg fun z => f z (d₀.billLate z)) :=
  Routine.family (U := fun i : d₀.hi => (d₀.slot i).Record ι)
    (fun i => (d₀.slot i).dummy ι)
    (fun i P => (d₀.slot i).law d₀.device d₀.tune P i)
    (fun i y => (d₀.slot i).price y)
    (fun i => (d₀.slot i).run ι d₀.device d₀.tune i _ (d₀.single_no_pilot i))

open scoped Classical in
/-- Abbreviation for `d₀.hi → Prop`. -/
abbrev Verdict := d₀.hi → Prop

open scoped Classical in
/-- `verdict` is given by `Passed d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i) (y i)`.
-/
def verdict (x : d₀.Early) (y : d₀.Tests) (i : d₀.hi) :=
  Passed d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i) (y i)

omit [Nonempty ι] in
open scoped Classical in
theorem run_tests :
    Shared (Hardware ι M G d₀.device) d₀.m
      (fun x P f => (d₀.testing P).avg fun y => f (d₀.verdict x y) (d₀.billTests x y)) :=
  Shared.family (U := fun i : d₀.hi => Sheet ι (d₀.stages i))
    (V := fun _ => Prop) (fun _ => False)
    (fun i P => screen d₀.device d₀.tune P i (d₀.stages i))
    (fun x i => Passed d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i))
    (fun x i => sweepCost d₀.device d₀.tune (d₀.thresholdAt i) (d₀.reference x i))
    (fun i => Sequence.run d₀.device d₀.tune i (d₀.thresholdAt i)
      (fun x => d₀.reference x i) (d₀.stages i))

open scoped Classical in
/-- Abbreviation for `d₀.Early × d₀.Verdict × d₀.Late`. -/
abbrev Transcript := d₀.Early × d₀.Verdict × d₀.Late

open scoped Classical in
/-- `recorded` is given by `(w.1,d₀.verdict w.1 w.2.1,w.2.2)`. -/
def recorded (w : d₀.Draw) : d₀.Transcript :=
  (w.1,d₀.verdict w.1 w.2.1,w.2.2)

open scoped Classical in
/-- `execute` is given by `fun P f => (d₀.prob P).avg fun w => f (d₀.recorded w) (d₀.total w.1
w.2.1 w.2.2)`. -/
def execute : Eval (Spectrum ι M) d₀.Transcript :=
  fun P f => (d₀.prob P).avg fun w => f (d₀.recorded w) (d₀.total w.1 w.2.1 w.2.2)

open scoped Classical in
theorem executed :
    Routine (Hardware ι M G d₀.device) (d₀.m+1) d₀.execute := by
  have he := (d₀.run_tests.parallel (Shared.fixed d₀.run_late)).attach d₀.run_low
  refine Eq.mp (congrArg (Routine (Hardware ι M G d₀.device) (d₀.m+1)) ?_) he
  funext P f
  simp only [execute,prob_avg,recorded,Fleet.both,total,add_assoc]


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
