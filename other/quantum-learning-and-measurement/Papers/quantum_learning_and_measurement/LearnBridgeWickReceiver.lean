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

public import Papers.quantum_learning_and_measurement.LearnBridgeContourRegular
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interaction-picture receivers and their system word at a list of contour times
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Abbreviation for `H →L[ℂ] H`. -/
abbrev Operator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- Receiver in interaction-picture receivers and their system word at a list of contour times. -/
structure Receiver (ι : Type) [Fintype ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (G : ℝ) where
  /-- `Receiver.input` has type `H`. -/
  input : H
  /-- `Receiver.initial` has type `‖input‖ ≤ 1`. -/
  initial : ‖input‖ ≤ 1
  /-- `Receiver.observe` has type `Operator H`. -/
  observe : Operator H
  /-- `Receiver.contraction` has type `‖observe‖ ≤ 1`. -/
  contraction : ‖observe‖ ≤ 1
  /-- `Receiver.field` has type `ι → ℝ → Operator H`. -/
  field : ι → ℝ → Operator H
  /-- `Receiver.strong` has type `∀ a, StronglyMeasurable (field a)`. -/
  strong : ∀ a, StronglyMeasurable (field a)
  /-- `Receiver.hermitian` has type `∀ a t, IsSelfAdjoint (field a t)`. -/
  hermitian : ∀ a t, IsSelfAdjoint (field a t)
  /-- `Receiver.small` has type `∀ a t, ‖field a t‖ ≤ 1`. -/
  small : ∀ a t, ‖field a t‖ ≤ 1
  /-- `Receiver.strength` has type `ι → ℝ`. -/
  strength : ι → ℝ
  /-- `Receiver.nonneg` has type `∀ a, 0 ≤ strength a`. -/
  nonneg : ∀ a, 0 ≤ strength a
  /-- `Receiver.total` has type `∑ a, strength a ≤ G`. -/
  total : ∑ a, strength a ≤ G

namespace Receiver

variable (R : Receiver ι H G)

/-- `factor` is given by `match a with | none => R.observe | some (false,i) => Complex.I • R.field
i t | some (true,i) => -Complex.I • R.field i t`. -/
def factor (a : Tag ι) (t : ℝ) : Operator H :=
  match a with
  | none => R.observe
  | some (false,i) => Complex.I • R.field i t
  | some (true,i) => -Complex.I • R.field i t

theorem factor_bound (a : Tag ι) (t : ℝ) : ‖R.factor a t‖ ≤ 1 := by
  rcases a with _ | ⟨_|_,i⟩
  · exact R.contraction
  all_goals simpa [factor,norm_smul] using R.small i t

theorem factor_strong (a : Tag ι) : StronglyMeasurable (R.factor a) := by
  rcases a with _ | ⟨_|_,i⟩
  · exact stronglyMeasurable_const
  · exact (show StronglyMeasurable (fun _ : ℝ => Complex.I) from stronglyMeasurable_const).smul
      (R.strong i)
  exact (show StronglyMeasurable (fun _ : ℝ => -Complex.I) from stronglyMeasurable_const).smul
      (R.strong i)

/-- `product` is given by `(l.map (fun u => R.factor u.label u.date)).prod`. -/
def product (l : List (Stamp ι)) : Operator H :=
  (l.map (fun u => R.factor u.label u.date)).prod

theorem product_append (l r : List (Stamp ι)) :
    R.product (l ++ r) = R.product l * R.product r := by
  rw [product,List.map_append,List.prod_append]
  rfl

theorem product_cons (u : Stamp ι) (l : List (Stamp ι)) :
    R.product (u :: l) = R.factor u.label u.date * R.product l := by
  rw [product,List.map_cons,List.prod_cons]
  rfl

theorem product_bound (l : List (Stamp ι)) : ‖R.product l‖ ≤ 1 := by
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons u l ih =>
    rw [product_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (R.factor_bound _ _)).trans ih)

/-- `value` is given by `inner ℂ R.input (R.product l R.input)`. -/
def value (l : List (Stamp ι)) := inner ℂ R.input (R.product l R.input)

/-- `word` is given by `R.value (sorted (l ++ [middle ι]))`. -/
def word (l : List (Stamp ι)) := R.value (sorted (l ++ [middle ι]))

theorem value_bound (l : List (Stamp ι)) : ‖R.value l‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) R.initial).trans
    (((R.product l).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (R.product_bound _)).trans R.initial)))

theorem word_symmetric : Symmetric R.word := fun h =>
  congrArg R.value (sorted_perm (h.append_right _))


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
