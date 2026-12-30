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

public import Papers.quantum_learning_and_measurement.LearnBridgeJointSamples

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A global two-batch survey indexed by its measured frame
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

open scoped Classical in
/-- Fields of `Plan` for A global two-batch survey indexed by its measured frame: `frame`,
`pilots`, `multiplier`. -/
structure Plan where
  /-- `Plan.frame` has type `Finset ℤ`. -/
  frame : Finset ℤ
  /-- `Plan.pilots` has type `ℤ → ℕ`. -/
  pilots : ℤ → ℕ
  /-- `Plan.multiplier` has type `ℤ → ℝ`. -/
  multiplier : ℤ → ℝ

namespace Plan

open scoped Classical in
/-- `dyadic` in A global two-batch survey indexed by its measured frame. -/
def dyadic (σ δ : ℝ) (J : ℕ) : Plan where
  frame := Bands.frame J
  pilots n := countAt σ δ J (level n)
  multiplier n := stretch σ (level n)

variable (U : Plan)

open scoped Classical in
/-- Abbreviation for `Outcomes (U.pilots n)`. -/
abbrev Prelude (n : U.frame) := Outcomes (U.pilots n)
open scoped Classical in
/-- Abbreviation for `Batch ι (repeats (U.multiplier n) w)`. -/
abbrev Stage (ι : Type) (n : U.frame) (w : U.Prelude n) :=
  Batch ι (repeats (U.multiplier n) w)
open scoped Classical in
/-- Abbreviation for `∀ n : U.frame, U.Prelude n`. -/
abbrev First := ∀ n : U.frame, U.Prelude n
open scoped Classical in
/-- Abbreviation for `∀ n : U.frame, U.Stage ι n (w n)`. -/
abbrev Second (ι : Type) (w : U.First) := ∀ n : U.frame, U.Stage ι n (w n)
open scoped Classical in
/-- Abbreviation for `Transcript (U.Stage ι)`. -/
abbrev Record (ι : Type) := Transcript (U.Stage ι)

open scoped Classical in
/-- `initial` is given by `iid (coin (T.rate P n)) (U.pilots n)`. -/
def initial (n : U.frame) : Law (U.Prelude n) :=
  iid (coin (T.rate P n)) (U.pilots n)

open scoped Classical in
/-- `additional` is given by `T.batch P n (repeats (U.multiplier n) w)`. -/
def additional (n : U.frame) (w : U.Prelude n) : Law (U.Stage ι n w) :=
  T.batch P n (repeats (U.multiplier n) w)

open scoped Classical in
/-- `firstLaw` is given by `independent (U.initial T P)`. -/
def firstLaw : Law U.First := independent (U.initial T P)

open scoped Classical in
/-- `secondLaw` is given by `independent (fun n => U.additional T P n (w n))`. -/
def secondLaw (w : U.First) : Law (U.Second ι w) :=
  independent (fun n => U.additional T P n (w n))

open scoped Classical in
/-- `survey` is given by `rounds (U.initial T P) (U.additional T P)`. -/
def survey : Law (U.Record ι) := rounds (U.initial T P) (U.additional T P)

open scoped Classical in
/-- `due` is given by `∑ n : U.frame, tickets ι (U.multiplier n) (w n)`. -/
def due (ι : Type) [Fintype ι] (w : U.First) :=
  ∑ n : U.frame, tickets ι (U.multiplier n) (w n)

open scoped Classical in
/-- `prepaid` is given by `∑ n : U.frame, U.pilots n`. -/
def prepaid := ∑ n : U.frame, U.pilots n

open scoped Classical in
theorem due_eq (ι : Type) [Fintype ι] (w : U.First) :
    U.due ι w = U.prepaid + ∑ n : U.frame,
      Fintype.card (Station ι) * repeats (U.multiplier n) (w n) := by
  simp only [due,tickets,prepaid,sum_add_distrib]

open scoped Classical in
theorem prepaid_le (ι : Type) [Fintype ι] (w : U.First) : U.prepaid ≤ U.due ι w := by
  rw [U.due_eq]
  exact Nat.le_add_right _ _

open scoped Classical in
/-- `amount` is given by `U.due ι w.1`. -/
def amount (w : U.Record ι) := U.due ι w.1

open scoped Classical in
/-- `table` is given by `T.estimate (empirical (w.2 n)) i j`. -/
def table (w : U.Record ι) (n : U.frame) (i j : ι) :=
  T.estimate (empirical (w.2 n)) i j

open scoped Classical in
/-- `loss` is given by `∑ n : U.frame, ∑ i, ∑ j, ‖U.table T w n i j - P.mode i j n‖^4`. -/
def loss (w : U.Record ι) :=
  ∑ n : U.frame, ∑ i, ∑ j, ‖U.table T w n i j - P.mode i j n‖^4

omit [Nonempty ι] in
open scoped Classical in
theorem loss_nonneg (w : U.Record ι) : 0 ≤ U.loss T P w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

open scoped Classical in
theorem survey_avg (f : U.Record ι → ℝ) :
    (U.survey T P).avg f = (U.firstLaw T P).avg
      (fun w => (U.secondLaw T P w).avg (fun y => f ⟨w,y⟩)) :=
  rounds_avg _ _ _


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
