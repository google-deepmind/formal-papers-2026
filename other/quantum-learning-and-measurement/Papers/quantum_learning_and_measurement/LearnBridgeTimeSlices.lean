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

public import Papers.quantum_learning_and_measurement.LearnBridgeArchiveDetector
public import Papers.quantum_learning_and_measurement.LearnBridgeControlWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# System products on time slices of the forward and backward contours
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
/-- Fields of `Program` for system products on time slices of the forward and backward contours:
`field`, `strong`, `hermitian`, `small`. -/
structure Program (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    where
  /-- `Program.field` has type `ι → ℝ → Operator H`. -/
  field : ι → ℝ → Operator H
  /-- `Program.strong` has type `∀ i, StronglyMeasurable (field i)`. -/
  strong : ∀ i, StronglyMeasurable (field i)
  /-- `Program.hermitian` has type `∀ i t, IsSelfAdjoint (field i t)`. -/
  hermitian : ∀ i t, IsSelfAdjoint (field i t)
  /-- `Program.small` has type `∀ i t, ‖field i t‖ ≤ 1`. -/
  small : ∀ i t, ‖field i t‖ ≤ 1

namespace Program
variable (S : Program ι H) (d : Bool) (a b : ℝ)

open scoped Classical in
/-- `single` is given by `match label with | none => 1 | some (e,i) => if e = d then (if t ∈
Set.Ico a b then -Complex.I • S.field i t else 1) else 1`. -/
def single (label : Tag ι) (t : ℝ) : Operator H :=
  match label with
  | none => 1
  | some (e,i) => if e = d then
      (if t ∈ Set.Ico a b then -Complex.I • S.field i t else 1) else 1

omit [Fintype ι] in
open scoped Classical in
theorem single_bounded (u : Stamp ι) : ‖S.single d a b u.label u.date‖ ≤ 1 := by
  rcases u with ⟨_|⟨e,i⟩,t⟩
  · exact ContinuousLinearMap.norm_id_le
  simp only [single]
  split_ifs
  · simpa [norm_smul] using S.small i t
  all_goals exact ContinuousLinearMap.norm_id_le

omit [Fintype ι] in
open scoped Classical in
theorem single_strong (v : Tag ι) : StronglyMeasurable (S.single d a b v) := by
  rcases v with _ | ⟨e,i⟩
  · exact stronglyMeasurable_const
  change StronglyMeasurable (fun t => S.single d a b (.some (e,i)) t)
  by_cases h : e = d
  · simp only [single,h,↓reduceIte]
    exact StronglyMeasurable.ite measurableSet_Ico
      ((S.strong i).const_smul (-Complex.I)) stronglyMeasurable_const
  simp only [single,h,↓reduceIte]
  exact stronglyMeasurable_const

open scoped Classical in
/-- `slice` in system products on time slices of the forward and backward contours. -/
def slice : List (Stamp ι) → Operator H
  | [] => 1
  | u :: l => if d then S.single d a b u.label u.date * slice l
      else slice l * S.single d a b u.label u.date

omit [Fintype ι] in
open scoped Classical in
theorem slice_small (L : List (Stamp ι)) : ‖S.slice d a b L‖ ≤ 1 := by
  induction L with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons u l ih =>
    rw [slice]
    split
    · exact Receiver.multiply (S.single_bounded _ _ _ _) ih
    exact Receiver.multiply ih (S.single_bounded _ _ _ _)

omit [Fintype ι] in
open scoped Classical in
theorem slice_regular {Y : Type} [MeasurableSpace Y] :
    RegularOn (fun _ : Y => S.slice d a b) := by
  intro l
  induction l with
  | nil => exact stronglyMeasurable_const
  | cons u l ih =>
    simp only [read,List.map_cons,Timer.read,slice]
    have h := (S.single_strong d a b u.label).comp_measurable u.measurable
    cases d
    · exact ih.mul h
    · exact h.mul ih


end Program
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
