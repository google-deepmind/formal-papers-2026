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

public import Papers.quantum_learning_and_measurement.LearnBridgeContourGap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurability of comparison and insertion on the contour
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Fields of `Timer` for measurability of comparison and insertion on the contour: `label`,
`date`, `measurable`. -/
structure Timer (ι Y : Type) [MeasurableSpace Y] where
  /-- `Timer.label` has type `Tag ι`. -/
  label : Tag ι
  /-- `Timer.date` has type `Y → ℝ`. -/
  date : Y → ℝ
  /-- `Timer.measurable` has type `Measurable date`. -/
  measurable : Measurable date

/-- `Timer.read` is given by `⟨a.label,a.date y⟩`. -/
def Timer.read (a : Timer ι Y) (y : Y) : Stamp ι := ⟨a.label,a.date y⟩

/-- `Timer.fixed` is given by `⟨x.label,fun _ => x.date,measurable_const⟩`. -/
def Timer.fixed (x : Stamp ι) : Timer ι Y := ⟨x.label,fun _ => x.date,measurable_const⟩

/-- `Timer.pull` is given by `⟨a.label, a.date ∘ u,a.measurable.comp hu⟩`. -/
def Timer.pull (a : Timer ι Y) {u : Z → Y} (hu : Measurable u) : Timer ι Z :=
  ⟨a.label, a.date ∘ u,a.measurable.comp hu⟩

/-- `read` is given by `l.map (fun a => a.read y)`. -/
def read (l : List (Timer ι Y)) (y : Y) := l.map (fun a => a.read y)

theorem Timer.compare (a b : Timer ι Y) :
    MeasurableSet {y | a.read y ≤ b.read y} := by
  change MeasurableSet {y | (a.read y).key ≤ (b.read y).key}
  simp only [Stamp.key,Prod.Lex.toLex_le_toLex,Timer.read]
  have ha := (clock_continuous a.label).measurable.comp a.measurable
  have hb := (clock_continuous b.label).measurable.comp b.measurable
  by_cases h : number a.label ≤ number b.label
  · simp only [h,and_true]
    exact (measurableSet_lt ha hb).union (measurableSet_eq_fun ha hb)
  simp only [h,and_false,or_false]
  exact measurableSet_lt ha hb

theorem Timer.cut_measurable (a : Timer ι Y) (l : List (Stamp ι)) :
    Measurable (fun y => cut (a.read y) l) := by
  induction l with
  | nil => exact measurable_const
  | cons b l ih =>
    simp only [cut]
    exact Measurable.ite (a.compare (.fixed b)) measurable_const (ih.add_const 1)

/-- `region` is given by `time ∩ {t | cut (atTime a t) l = k}`. -/
def region (l : List (Stamp ι)) (a : Slot ι) (k : ℕ) :=
  time ∩ {t | cut (atTime a t) l = k}

theorem region_measurable (l : List (Stamp ι)) (a : Slot ι) (k : ℕ) :
    MeasurableSet (region l a k) :=
  measurableSet_Ico.inter (measurableSet_eq_fun
    ((Timer.mk (some a) id measurable_id).cut_measurable l) measurable_const)


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
