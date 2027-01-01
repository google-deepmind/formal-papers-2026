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

public import Papers.quantum_learning_and_measurement.LearnBridgeSliceSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two conditional amplitudes left by a history of local operations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}

open scoped Classical in
/-- Fields of `Hold` for the two conditional amplitudes left by a history of local operations:
`ket`, `cap`, `nonnegative`, `bounded`, `strong`. -/
structure Hold (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- `Hold.ket` has type `Bool → List (Stamp ι) → H`. -/
  ket : Bool → List (Stamp ι) → H
  /-- `Hold.cap` has type `ℝ`. -/
  cap : ℝ
  /-- `Hold.nonnegative` has type `0 ≤ cap`. -/
  nonnegative : 0 ≤ cap
  /-- `Hold.bounded` has type `∀ d L, ‖ket d L‖ ≤ cap`. -/
  bounded : ∀ d L, ‖ket d L‖ ≤ cap
  /-- `Hold.strong` in the two conditional amplitudes left by a history of local operations. -/
  strong : ∀ {Y : Type} [MeasurableSpace Y] (d : Bool),
    RegularOn (fun _ : Y => ket d)

namespace Hold
variable (R : Hold ι H)

open scoped Classical in
/-- `start` in the two conditional amplitudes left by a history of local operations. -/
def start (x : H) : Hold ι H where
  ket _ _ := x
  cap := ‖x‖
  nonnegative := norm_nonneg _
  bounded _ _ := le_rfl
  strong _ _ := stronglyMeasurable_const

open scoped Classical in
/-- `push` in the two conditional amplitudes left by a history of local operations. -/
def push (A : H →L[ℂ] F) : Hold ι F where
  ket d L := A (R.ket d L)
  cap := ‖A‖ * R.cap
  nonnegative := mul_nonneg (norm_nonneg _) R.nonnegative
  bounded d L := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.bounded d L) (norm_nonneg _))
  strong d l := A.continuous.comp_stronglyMeasurable (R.strong d l)

open scoped Classical in
/-- `advance` in the two conditional amplitudes left by a history of local operations. -/
def advance (S : Program ι H) (a b : ℝ) : Hold ι H where
  ket d L := S.slice d a b L (R.ket d L)
  cap := R.cap
  nonnegative := R.nonnegative
  bounded d L := ((S.slice d a b L).le_of_opNorm_le (S.slice_small d a b L) _).trans
    (by rw [one_mul]; exact R.bounded d L)
  strong d l := (show Continuous (fun z : Operator H × H =>
      z.1 z.2) by fun_prop).comp_stronglyMeasurable
    ((S.slice_regular d a b l).prodMk (R.strong d l))

open scoped Classical in
/-- `terminal` is given by `inner ℂ (R.ket false l) (R.ket true l)`. -/
def terminal (l : List (Stamp ι)) := inner ℂ (R.ket false l) (R.ket true l)
open scoped Classical in
/-- `test` is given by `R.terminal (sorted l)`. -/
def test (l : List (Stamp ι)) := R.terminal (sorted l)

omit [CompleteSpace H] [Fintype ι] in
open scoped Classical in
theorem regular {Y : Type} [MeasurableSpace Y] : RegularOn (fun _ : Y => R.terminal) :=
  fun l => (R.strong false l).inner (R.strong true l)

omit [CompleteSpace H] in
open scoped Classical in
theorem tested : Tested R.test (R.cap^2) := by
  refine ⟨fun {Y} _ => (R.regular (Y := Y)).ordered,
    fun h => congrArg R.terminal (sorted_perm h),fun l => ?_⟩
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (R.bounded _ _) (R.bounded _ _)
    (norm_nonneg _) R.nonnegative).trans_eq (sq _).symm)


end Hold
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
