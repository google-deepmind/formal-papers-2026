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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous binary tests on arbitrary finite index sets
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Fleet

open Info ProductTest Samples


variable {Z X Y W A I J O : Type} {S : Menu Z} {k r m N : ℕ}

open scoped Classical in
/-- Fields of `Schedule` for simultaneous binary tests on arbitrary finite index sets: `index`,
`finite`, `law`, `allowed`. -/
structure Schedule (S : Menu Z) where
  /-- `Schedule.index` has type `Type`. -/
  index : Type
  /-- `Schedule.finite` has type `Fintype index`. -/
  finite : Fintype index
  /-- `Schedule.law` has type `index → Z → Law Bool`. -/
  law : index → Z → Law Bool
  /-- `Schedule.allowed` has type `∀ i, S Bool (law i)`. -/
  allowed : ∀ i, S Bool (law i)

attribute [instance] Schedule.finite

namespace Schedule
variable (D E : Schedule S)

open scoped Classical in
/-- Abbreviation for `D.index → Bool`. -/
abbrev Record := D.index → Bool
open scoped Classical in
/-- `count` is given by `Fintype.card D.index`. -/
def count := Fintype.card D.index

open scoped Classical in
/-- `run` in simultaneous binary tests on arbitrary finite index sets. -/
def run (z : Z) : Law D.Record :=
  independent (Y := fun _ : D.index => Bool) (fun i => D.law i z)

open scoped Classical in
/-- `pair` in simultaneous binary tests on arbitrary finite index sets. -/
def pair : Schedule S where
  index := D.index ⊕ E.index
  finite := inferInstance
  law := Sum.elim D.law E.law
  allowed := Sum.rec D.allowed E.allowed

open scoped Classical in
theorem pair_count : (D.pair E).count = D.count + E.count :=
  Fintype.card_sum

open scoped Classical in
/-- `undouble` is given by `Equiv.sumArrowEquivProdArrow D.index E.index Bool`. -/
def undouble : (D.pair E).Record ≃ D.Record × E.Record :=
  Equiv.sumArrowEquivProdArrow D.index E.index Bool

open scoped Classical in
theorem pair_run (z : Z) (f : D.Record → E.Record → ℝ) :
    ((D.pair E).run z).avg
      (fun w => f (D.undouble E w).1 (D.undouble E w).2) =
      (D.run z).avg fun y => (E.run z).avg (f y) := by
  rw [Law.avg,← Equiv.sum_comp (D.undouble E).symm,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,Law.avg,mul_sum,← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  congr 1
  exact Fintype.prod_sum_type (fun i => ((D.pair E).law i z).p
    ((D.undouble E).symm (x,y) i))

open scoped Classical in
/-- `number` is given by `Fintype.equivFin _`. -/
def number : D.index ≃ Fin D.count := Fintype.equivFin _

open scoped Classical in
/-- `batch` in simultaneous binary tests on arbitrary finite index sets. -/
def batch : Batch S D.count where
  Ω := fun _ => Bool
  finite := fun _ => inferInstance
  law := fun i => D.law (D.number.symm i)
  allowed := fun i => D.allowed (D.number.symm i)

open scoped Classical in
/-- `convertRecord` is given by `D.number.symm.arrowCongr (Equiv.refl Bool)`. -/
def convertRecord : D.batch.Record ≃ D.Record :=
  D.number.symm.arrowCongr (Equiv.refl Bool)

open scoped Classical in
theorem batch_run (z : Z) (f : D.Record → ℝ) :
    (D.batch.run z).avg (fun w => f (D.convertRecord w)) = (D.run z).avg f := by
  rw [Law.avg,Law.avg,← Equiv.sum_comp D.convertRecord]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  refine Eq.trans ?_ (D.number.symm.prod_comp (fun i => (D.law i z).p (D.convertRecord w i)))
  refine prod_congr (s₁ := univ (α := Fin D.count)) rfl fun i _ => ?_
  change (D.law (D.number.symm i) z).p (w i) =
    (D.law (D.number.symm i) z).p (w (D.number (D.number.symm i)))
  rw [Equiv.apply_symm_apply]


end Schedule
end Fleet
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
