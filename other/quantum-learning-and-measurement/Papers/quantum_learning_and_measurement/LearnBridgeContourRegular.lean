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

public import Papers.quantum_learning_and_measurement.LearnBridgeContourMeasurable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint parameter measurability survives sorting a finite word
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {F : Type*} [TopologicalSpace F] {f : Y → List (Stamp ι) → F}

/-- `RegularOn` is given by `∀ l : List (Timer ι Y), StronglyMeasurable (fun y => f y (read l
y))`. -/
def RegularOn (f : Y → List (Stamp ι) → F) :=
  ∀ l : List (Timer ι Y), StronglyMeasurable (fun y => f y (read l y))

omit [Fintype ι] in
theorem RegularOn.cons (hf : RegularOn f) (a : Timer ι Y) :
    RegularOn (fun y l => f y (a.read y :: l)) := fun l => hf (a :: l)

theorem RegularOn.insert (hf : RegularOn f) (a : Timer ι Y) :
    RegularOn (fun y l => f y (l.orderedInsert (· ≤ ·) (a.read y))) := by
  classical
  intro l
  induction l generalizing f with
  | nil => simpa [read] using hf [a]
  | cons b l ih =>
    have h₁ := hf (a :: b :: l)
    have h₂ := ih (hf.cons b)
    have h := @StronglyMeasurable.ite _ _ _ _ _ _ _ (fun y => inferInstanceAs (Decidable (a.read y
        ≤ b.read y))) (a.compare b) h₁ h₂
    simpa only [read,List.map_cons,List.orderedInsert_cons,apply_ite] using h

theorem RegularOn.ordered (hf : RegularOn f) :
    RegularOn (fun y l => f y (sorted l)) := by
  intro l
  induction l generalizing f with
  | nil => simpa [read, sorted] using hf []
  | cons b l ih =>
    simpa only [read, List.map_cons, sorted, List.insertionSort_cons] using ih (hf.insert b)

/-- `Regular` is given by `∀ {Y : Type} [MeasurableSpace Y], RegularOn (fun _ : Y => f)`. -/
def Regular (f : List (Stamp ι) → ℂ) :=
  ∀ {Y : Type} [MeasurableSpace Y], RegularOn (fun _ : Y => f)

/-- `Symmetric` is given by `∀ {l r : List (Stamp ι)}, l.Perm r → f l = f r`. -/
def Symmetric (f : List (Stamp ι) → ℂ) :=
  ∀ {l r : List (Stamp ι)}, l.Perm r → f l = f r

/-- Fields of `Tested` for joint parameter measurability survives sorting a finite word:
`regular`, `symmetric`, `bounded`. -/
structure Tested (f : List (Stamp ι) → ℂ) (B : ℝ) : Prop where
  /-- `Tested.regular` has type `Regular f`. -/
  regular : Regular f
  /-- `Tested.symmetric` has type `Symmetric f`. -/
  symmetric : Symmetric f
  /-- `Tested.bounded` has type `∀ l, ‖f l‖ ≤ B`. -/
  bounded : ∀ l, ‖f l‖ ≤ B


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
