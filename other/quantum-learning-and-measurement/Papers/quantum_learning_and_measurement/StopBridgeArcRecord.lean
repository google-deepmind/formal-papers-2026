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

public import Papers.quantum_learning_and_measurement.StopBridgeArcSchur
public import Papers.quantum_learning_and_measurement.CertOverlap
public import Papers.quantum_learning_and_measurement.UnitaryTester

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

/-- `squareLaw` is given by `‖a y‖ ^ 2`. -/
def squareLaw (a : Y → ℂ) (y : Y) := ‖a y‖ ^ 2

/-- `altLaw` is given by `‖b x y z‖ ^ 2`. -/
def altLaw (b : X → Y → ℂ → ℂ) (x : X) (z : ℂ) (y : Y) := ‖b x y z‖ ^ 2

/-- `affinity` is given by `∑ y, √(P y) * √(Q y)`. -/
def affinity (P Q : Y → ℝ) := ∑ y, √(P y) * √(Q y)

/-- `innerValue` is given by `∑ y, conj (a y) * b x y z`. -/
def innerValue (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :=
  ∑ y, conj (a y) * b x y z

/-- `calls` is given by `∑ y, squareLaw a y * n y`. -/
def calls (a : Y → ℂ) (n : Y → ℕ) := ∑ y, squareLaw a y * n y

/-- Fields of `PolynomialRecord` for the companion construction: `normalize`, `sphere`, `agree`,
`analytic`, `derivative`. -/
structure PolynomialRecord (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (n : Y → ℕ) (h : ℕ) : Prop where
  /-- `PolynomialRecord.normalize` has type `∑ y, ‖a y‖^2 = 1`. -/
  normalize : ∑ y, ‖a y‖^2 = 1
  /-- `PolynomialRecord.sphere` has type `∀ x z, ‖z‖ = 1 → ∑ y, ‖b x y z‖^2 = 1`. -/
  sphere : ∀ x z, ‖z‖ = 1 → ∑ y, ‖b x y z‖^2 = 1
  /-- `PolynomialRecord.agree` has type `∀ x y, b x y 1 = a y`. -/
  agree : ∀ x y, b x y 1 = a y
  /-- `PolynomialRecord.analytic` has type `∀ x y, AnalyticOnNhd ℂ (b x y) (closedBall 0 1)`. -/
  analytic : ∀ x y, AnalyticOnNhd ℂ (b x y) (closedBall 0 1)
  /-- `PolynomialRecord.derivative` has type `∀ y, ∑ x, deriv (fun z => b x y z) 1 = (h:ℂ) * n y
  * a y`. -/
  derivative : ∀ y, ∑ x, deriv (fun z => b x y z) 1 = (h:ℂ) * n y * a y

omit [Fintype X] in
theorem affinity_inner (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :
    ‖innerValue a b x z‖ ≤ affinity (squareLaw a) (altLaw b x z) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [affinity,squareLaw,altLaw,Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_conj]

theorem affinity_bound {P Q : Y → ℝ} (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (h : ∑ i, P i = 1) (g : ∑ i, Q i = 1) : affinity P Q ≤ 1 := by
  refine (Real.sum_sqrt_mul_sqrt_le _ hp hq).trans_eq ?_
  rw [h,g,sqrt_one,one_mul]

theorem affinity_nonneg (P Q : Y → ℝ) : 0 ≤ affinity P Q :=
  sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem block_bound (a c : I → ℂ) :
    ∑ i, √(squareLaw a i) * √(squareLaw c i) ≤
      √(∑ i, squareLaw a i) * √(∑ i, squareLaw c i) :=
  Real.sum_sqrt_mul_sqrt_le _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

theorem grouped (P Q : Y × I → ℝ) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i) :
    affinity P Q ≤ affinity (fun y => ∑ i, P (y,i)) (fun y => ∑ i, Q (y,i)) := by
  rw [affinity,Fintype.sum_prod_type,affinity]
  exact sum_le_sum fun _ _ => Real.sum_sqrt_mul_sqrt_le _ (fun _ => hp _) (fun _ => hq _)

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
