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

public import Papers.quantum_learning_and_measurement.StopBridgeArcZeros

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {F : ι → ℂ → ℂ}

/-- `charge` is given by `∑ i, p i * -log ‖F i (circle t)‖`. -/
def charge (p : ι → ℝ) (F : ι → ℂ → ℂ) (t : ℝ) :=
  ∑ i, p i * -log ‖F i (circle t)‖

/-- `approach` is given by `∑ i, p i * rate (F i) r`. -/
def approach (p : ι → ℝ) (F : ι → ℂ → ℂ) (r : ℝ) :=
  ∑ i, p i * rate (F i) r

/-- `budget` is given by `∑ i, p i * (deriv (F i) 1).re`. -/
def budget (p : ι → ℝ) (F : ι → ℂ → ℂ) :=
  ∑ i, p i * (deriv (F i) 1).re

/-- Fields of `Family` for the companion construction: `nonnegative`, `analytic`, `positive`. -/
structure Family (p : ι → ℝ) (F : ι → ℂ → ℂ) : Prop where
  /-- `Family.nonnegative` has type `∀ i, 0 ≤ p i`. -/
  nonnegative : ∀ i, 0 ≤ p i
  /-- `Family.analytic` has type `∀ i, Rooted (F i)`. -/
  analytic : ∀ i, Rooted (F i)
  /-- `Family.positive` has type `0 ≤ᵐ[angles] charge p F`. -/
  positive : 0 ≤ᵐ[angles] charge p F

namespace Family
variable (h : Family p F)
include h

theorem measurable : Measurable (charge p F) :=
  Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (h.analytic i).analytic.log_measurable.neg

theorem limit : Tendsto (approach p F) (𝓝[<] 1) (𝓝 (budget p F)) :=
  tendsto_finsetSum _ fun i _ => (Rooted.limit (h.analytic i)).const_mul (p i)

theorem integrable (hr : band r) :
    Integrable (fun t => radial r t * charge p F t) angles := by
  simp only [charge,Finset.mul_sum,mul_left_comm (radial r _) (p _),mul_neg]
  exact integrable_finsetSum _ fun i _ =>
    ((radial_integrable hr (h.analytic i).analytic.log_integrable).const_mul _).neg

theorem integral :
    ∀ᶠ r in 𝓝[<] 1, (∫ t, radial r t * charge p F t ∂angles) ≤ approach p F r := by
  have hh := eventually_all.mpr fun i => (h.analytic i).integral
  filter_upwards [band_eventual,hh] with r hr hi
  have ht (i : ι) : Integrable (fun t => p i * (radial r t * -log ‖F i (circle t)‖))
      angles := by
    simp only [mul_neg]
    exact ((radial_integrable hr (h.analytic i).analytic.log_integrable).const_mul _).neg
  simp only [charge,Finset.mul_sum,mul_left_comm (radial r _) (p _)]
  rw [integral_finsetSum _ (fun i _ => ht i)]
  simp only [integral_const_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (h.nonnegative i)

theorem budget_nonnegative : 0 ≤ budget p F := by
  refine ge_of_tendsto h.limit ?_
  filter_upwards [band_eventual,h.integral] with r hr hi
  refine le_trans (integral_nonneg_of_ae ?_) hi
  filter_upwards [h.positive] with t ht
  exact mul_nonneg (radial_nonneg hr t) ht

theorem inequality :
    weighted (fun t => ENNReal.ofReal (charge p F t)) ≤ ENNReal.ofReal (budget p F) := by
  refine weighted_upper h.measurable.ennreal_ofReal.aemeasurable h.limit ?_
  filter_upwards [band_eventual,h.integral] with r hr hi
  rw [approached_integral hr h.positive (h.integrable hr)]
  exact ENNReal.ofReal_le_ofReal hi

end Family
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
