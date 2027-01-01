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

public import Papers.quantum_learning_and_measurement.StopBridgePoissonQuotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

/-- `distance` is given by `∑ y, ‖B x y z - A y‖^2`. -/
def distance (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :=
  ∑ y, ‖B x y z - A y‖^2

/-- `energy` is given by `∑ y, slopeEnergy (A y) (B x y) z`. -/
def energy (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :=
  ∑ y, slopeEnergy (A y) (B x y) z

/-- Fields of `Assumptions` for the companion construction: `nonneg`, `analytic`, `measurable`,
`anchor`, `bound`. -/
structure Assumptions (μ : Measure X) (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (K : ℝ) : Prop where
  /-- `Assumptions.nonneg` has type `0 ≤ K`. -/
  nonneg : 0 ≤ K
  /-- `Assumptions.analytic` has type `∀ x y, Differentiable ℂ (B x y)`. -/
  analytic : ∀ x y, Differentiable ℂ (B x y)
  /-- `Assumptions.measurable` has type `∀ y z, Measurable fun x => B x y z`. -/
  measurable : ∀ y z, Measurable fun x => B x y z
  /-- `Assumptions.anchor` has type `∀ x y, B x y 1 = A y`. -/
  anchor : ∀ x y, B x y 1 = A y
  /-- `Assumptions.bound` in the companion construction. -/
  bound : ∀ z, ‖z‖ = 1 →
    ∫⁻ x, ENNReal.ofReal (distance A B x z) ∂μ ≤ ENNReal.ofReal (K * ‖z-1‖^2)

namespace Assumptions
variable (h : Assumptions μ A B K)
include h

theorem joint (y : Y) : Measurable fun p : X × ℂ => B p.1 y p.2 := by
  have hh := measurable_uncurry_of_continuous_of_measurable (u:=fun z x => B x y z)
    (fun x => (h.analytic x y).continuous) (h.measurable y)
  exact hh.comp measurable_swap

theorem substitute {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) (y : Y) : Measurable (fun t => B (x t) y (z t)) :=
  (h.joint y).comp (hx.prodMk hz)

theorem distance_measurable {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) : Measurable fun t => distance A B (x t) (z t) :=
  Finset.measurable_sum _ fun y _ =>
    (((h.substitute hx hz y).sub measurable_const).norm.pow_const (2:ℕ))

theorem quotient_measurable {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) (y : Y) :
    Measurable fun t => slopeEnergy (A y) (B (x t) y) (z t) :=
  ((((h.substitute hx hz y).sub measurable_const).norm.pow_const (2:ℕ)).div
    ((hz.sub measurable_const).norm.pow_const (2:ℕ))).ennreal_ofReal

theorem energy_measurable {T : Type*} [MeasurableSpace T] {x : T → X} {z : T → ℂ}
    (hx : Measurable x) (hz : Measurable z) : Measurable fun t => energy A B (x t) (z t) :=
  Finset.measurable_sum _ fun y _ => h.quotient_measurable hx hz y

end Assumptions
end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
