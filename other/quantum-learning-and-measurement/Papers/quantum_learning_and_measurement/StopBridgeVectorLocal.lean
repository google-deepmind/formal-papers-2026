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

public import Papers.quantum_learning_and_measurement.StopBridgeIntegralSum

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

/-- `excess` is given by `ENNReal.ofReal (‖f w - a‖^2)`. -/
def excess (a : ℂ) (f : ℂ → ℂ) (w : ℂ) := ENNReal.ofReal (‖f w - a‖^2)

/-- `squared` is given by `∑ y, ‖F y w - A y‖^2`. -/
def squared (A : Y → ℂ) (F : Y → ℂ → ℂ) (w : ℂ) := ∑ y, ‖F y w - A y‖^2

/-- `deviation` is given by `ENNReal.ofReal (squared A F w)`. -/
def deviation (A : Y → ℂ) (F : Y → ℂ → ℂ) (w : ℂ) := ENNReal.ofReal (squared A F w)

/-- `quotient` is given by `ENNReal.ofReal (squared A F w / ‖w‖^2)`. -/
def quotient (A : Y → ℂ) (F : Y → ℂ → ℂ) (w : ℂ) :=
  ENNReal.ofReal (squared A F w / ‖w‖^2)

theorem penalty_local (u : ℂ) (hf : AnalyticOnNhd ℂ f halfDisk) (he : f 0 = u) :
    targetIntegral (penalty u f) ≤
      ENNReal.ofReal (128/3) * boundaryIntegral (difference u f) + targetIntegral (excess u f) := by
  by_cases hu : u = 0
  · have hh : penalty u f = excess u f := by
      funext w
      simp only [penalty,excess,hu,norm_zero,zero_pow (by norm_num : 2 ≠ 0),klTerm_zero,sub_zero]
    rw [hh]
    exact le_add_left le_rfl
  subst u
  exact (penalty_bound hf hu).trans (le_add_right le_rfl)

theorem excess_sum (A : Y → ℂ) (F : Y → ℂ → ℂ) (w : ℂ) :
    deviation A F w = ∑ y, excess (A y) (F y) w := by
  rw [deviation,squared,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rfl

theorem difference_sum (A : Y → ℂ) (F : Y → ℂ → ℂ) (w : ℂ) :
    quotient A F w = ∑ y, difference (A y) (F y) w := by
  rw [quotient,squared,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rfl

theorem vector_local {F : Y → ℂ → ℂ} (hf : ∀ y, AnalyticOnNhd ℂ (F y) halfDisk)
    (hm : ∀ y, Measurable (F y)) (he : ∀ y, F y 0 = A y) :
    targetIntegral (fun w => divergence (squareLaw A) (fun y => ‖F y w‖^2)) ≤
      ENNReal.ofReal (128/3) * boundaryIntegral (quotient A F) +
        targetIntegral (deviation A F) := by
  have h1 := target_sum (G:=fun y => penalty (A y) (F y)) (fun y => penalty_measurable _ (hm y))
  have h2 := boundary_sum (G:=fun y => difference (A y) (F y))
    (fun y => difference_measurable _ (hm y))
  have h3 := target_sum (G:=fun y => excess (A y) (F y)) (fun y => excess_measurable _ (hm y))
  rw [← show (fun w => ∑ y, difference (A y) (F y) w) = quotient A F from
    (funext (difference_sum A F)).symm]
  rw [← show (fun w => ∑ y, excess (A y) (F y) w) = deviation A F from
    (funext (excess_sum A F)).symm]
  rw [h2,h3,Finset.mul_sum,← sum_add_distrib]
  exact h1.le.trans (sum_le_sum fun y _ => penalty_local (A y) (hf y) (he y))

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
