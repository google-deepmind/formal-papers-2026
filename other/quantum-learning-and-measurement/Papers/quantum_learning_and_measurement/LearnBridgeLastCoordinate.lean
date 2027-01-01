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

public import Papers.quantum_learning_and_measurement.LearnBridgeRepresentativeRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transferring the latest time between chronological branches
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}
namespace LastTime

/-- `snoc` in transferring the latest time between chronological branches. -/
abbrev snoc {D : Type*} (x : Fin n → D) (t : D) : Fin (n+1) → D :=
  Fin.snoc (α := fun _ => D) x t

/-- `join` is given by `(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm`. -/
def join (n : ℕ) : ℝ × Times n ≃ᵐ Times (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm

theorem join_preserving (n : ℕ) : MeasurePreserving (join n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm _

theorem join_apply (t : ℝ) (x : Times n) : join n (t,x) = snoc x t := by
  rw [join, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
    Fin.snocEquiv_apply]

/-- `left` is given by `MeasurableEquiv.prodAssoc.symm.trans ((join q).prodCongr
(MeasurableEquiv.refl _))`. -/
def left (q p : ℕ) : ℝ × (Times q × Times p) ≃ᵐ Times (q+1) × Times p :=
  MeasurableEquiv.prodAssoc.symm.trans ((join q).prodCongr (MeasurableEquiv.refl _))

/-- `right` is given by `((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
((left p q).trans MeasurableEquiv.prodComm)`. -/
def right (q p : ℕ) : ℝ × (Times q × Times p) ≃ᵐ Times q × Times (p+1) :=
  ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
    ((left p q).trans MeasurableEquiv.prodComm)

theorem left_preserving (q p : ℕ) : MeasurePreserving (left q p) volume volume :=
  ((join_preserving q).prod (MeasurePreserving.id volume)).comp
    (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc)

theorem right_preserving (q p : ℕ) : MeasurePreserving (right q p) volume volume :=
  (Measure.measurePreserving_swap.comp (left_preserving p q)).comp
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)

theorem left_apply (t : ℝ) (x : Times q) (y : Times p) :
    left q p (t,x,y) = (snoc x t,y) :=
  congrArg (fun z => (z,y)) (join_apply t x)

theorem right_apply (t : ℝ) (x : Times q) (y : Times p) :
    right q p (t,x,y) = (x,snoc y t) :=
  congrArg (fun z => (x,z)) (join_apply t y)


end LastTime
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
