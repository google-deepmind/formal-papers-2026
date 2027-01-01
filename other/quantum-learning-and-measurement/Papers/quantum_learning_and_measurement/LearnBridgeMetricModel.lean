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

public import Papers.quantum_learning_and_measurement.LearnBridgeRecordMeasure
public import Papers.quantum_learning_and_measurement.LearnBridgeRelativeCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Metric quotient of a family with a common pseudodistance
-/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Calibration

/-- Fields of `Geometry` for metric quotient of a family with a common pseudodistance: `d`,
`nonneg`, `self`, `symm`, `triangle`. -/
structure Geometry (X : Type*) where
  /-- `Geometry.d` has type `X → X → ℝ`. -/
  d : X → X → ℝ
  /-- `Geometry.nonneg` has type `∀ x y, 0 ≤ d x y`. -/
  nonneg : ∀ x y, 0 ≤ d x y
  /-- `Geometry.self` has type `∀ x, d x x = 0`. -/
  self : ∀ x, d x x = 0
  /-- `Geometry.symm` has type `∀ x y, d x y = d y x`. -/
  symm : ∀ x y, d x y = d y x
  /-- `Geometry.triangle` has type `∀ x y z, d x z ≤ d x y + d y z`. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace Geometry
variable {X : Type*} (g : Geometry X)

/-- `ident` has type `Setoid X` in metric quotient of a family with a common pseudodistance. -/
def ident : Setoid X where
  r x y := g.d x y = 0
  iseqv := ⟨g.self,fun {x y} h => (g.symm y x).trans h,fun {x y z} h k =>
    le_antisymm ((g.triangle x y z).trans_eq (by rw [h,k,zero_add])) (g.nonneg x z)⟩

/-- `Point` is given by `Quotient g.ident`. -/
def Point := Quotient g.ident

/-- `model` is given by `Quotient.mk g.ident`. -/
def model : X → g.Point := Quotient.mk g.ident

/-- `select` is given by `Quotient.out`. -/
def select : g.Point → X := Quotient.out

theorem model_select (q : g.Point) : g.model (g.select q) = q :=
  Quotient.out_eq q

theorem model_eq {x y : X} : g.model x = g.model y ↔ g.d x y = 0 :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem select_model (x : X) : g.d (g.select (g.model x)) x = 0 :=
  g.model_eq.mp (g.model_select _)

instance [Nonempty X] : Nonempty g.Point := Nonempty.map g.model ‹Nonempty X›

instance : MetricSpace g.Point where
  dist q r := g.d (g.select q) (g.select r)
  dist_self q := g.self _
  dist_comm q r := g.symm _ _
  dist_triangle q r t := g.triangle _ _ _
  eq_of_dist_eq_zero {q r} h := by
    simpa only [g.model_select] using (g.model_eq (x := g.select q) (y := g.select r)).mpr h

theorem dist_model (x y : X) : dist (g.model x) (g.model y) = g.d x y := by
  let x' := g.select (g.model x)
  let y' := g.select (g.model y)
  change g.d x' y' = g.d x y
  have hx : g.d x' x = 0 := g.select_model x
  have hy : g.d y' y = 0 := g.select_model y
  have h₁ := g.triangle x' x y'
  have h₂ := g.triangle x y y'
  have h₃ := g.triangle x x' y
  have h₄ := g.triangle x' y' y
  rw [g.symm y y'] at h₂
  rw [g.symm x x'] at h₃
  linarith

theorem covered : Covered g.d ↔ TotallyBounded (Set.univ : Set g.Point) := by
  have h : Set.range g.model = Set.univ :=
    Set.eq_univ_of_forall fun q => ⟨g.select q,g.model_select q⟩
  simpa only [g.dist_model,h] using covered_iff_totallyBounded g.model


end Geometry
end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
