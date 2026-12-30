/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianReduction

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Reducing prediction loss to a finite test

The decoder chooses the least index among the closest coefficients.
The risk bounds use the nonnegative integral, which allows infinite risk.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

section Decoder

variable {E ι : Type*} [MetricSpace E] [Fintype ι] [LinearOrder ι] [Nonempty ι]

private def coefficientKey (β : ι → E) (b : E) (i : ι) : ℝ ×ₗ ι :=
  toLex (dist b (β i), i)

omit [Fintype ι] in
private theorem exists_least_coefficientKey [Finite ι] (β : ι → E) (b : E) :
    ∃ i, ∀ j, coefficientKey β b i ≤ coefficientKey β b j := by
  let := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (coefficientKey β b) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

/-- Nearest coefficient, choosing the least index in case of a tie. -/
noncomputable def nearestCoefficient (β : ι → E) (b : E) : ι :=
  (exists_least_coefficientKey β b).choose

/-- A coefficient is chosen exactly when its distance and index are lexicographically least. -/
theorem nearestCoefficient_eq_iff (β : ι → E) (b : E) (i : ι) :
    nearestCoefficient β b = i ↔
      ∀ j, dist b (β i) < dist b (β j) ∨ (dist b (β i) = dist b (β j) ∧ i ≤ j) := by
  have hmin (j : ι) : coefficientKey β b (nearestCoefficient β b) ≤ coefficientKey β b j :=
    (exists_least_coefficientKey β b).choose_spec j
  simpa only [coefficientKey, Prod.Lex.toLex_le_toLex] using
    (show nearestCoefficient β b = i ↔ ∀ j, coefficientKey β b i ≤ coefficientKey β b j from by
      constructor
      · rintro rfl
        exact hmin
      · intro hi
        exact congrArg (fun key : ℝ ×ₗ ι => (ofLex key).2)
          (le_antisymm (hmin i) (hi (nearestCoefficient β b))))

theorem dist_nearestCoefficient_le (β : ι → E) (b : E) (j : ι) :
    dist b (β (nearestCoefficient β b)) ≤ dist b (β j) := by
  rcases (nearestCoefficient_eq_iff β b _).mp rfl j with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- Fixed tie breaking makes the finite nearest-coefficient decoder measurable. -/
theorem measurable_nearestCoefficient [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace ι] (β : ι → E) : Measurable (nearestCoefficient β) := by
  apply measurable_to_countable'
  intro i
  have hfiber : (nearestCoefficient β) ⁻¹' {i} =
      ⋂ j, {b | dist b (β i) < dist b (β j) ∨ (dist b (β i) = dist b (β j) ∧ i ≤ j)} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      nearestCoefficient_eq_iff]
  rw [hfiber]
  apply MeasurableSet.iInter
  intro j
  have hi : Measurable (fun b : E => dist b (β i)) :=
    (continuous_id.dist continuous_const).measurable
  have hj : Measurable (fun b : E => dist b (β j)) :=
    (continuous_id.dist continuous_const).measurable
  exact (measurableSet_lt hi hj).union ((measurableSet_eq_fun hi hj).inter (MeasurableSet.const _))

end Decoder

variable {n p : ℕ}

/-- The isotropic measurement variance gives a common lower bound on prediction loss. -/
theorem quadraticLoss_observedCovariance_ge {D : Covariance p} (hD : D.PosSemidef)
    (c : ℝ≥0) (b : Feature p) : (c : ℝ) * ‖b‖ ^ 2 ≤ quadraticLoss (observedCovariance D c) b := by
  have hnorm : b.ofLp ⬝ᵥ b.ofLp = ‖b‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  have hDloss := quadraticLoss_nonneg hD b
  unfold quadraticLoss at hDloss ⊢
  rw [observedCovariance, isotropicCovariance, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hnorm]
  exact le_add_of_nonneg_left hDloss

section Risk

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Misclassifying hypothesis `i` costs at least `c * separationSq / 4` in prediction loss. -/
theorem mul_nearestCoefficientError_le_predictionLoss {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (fit : Ω → Feature p) (hfit : Measurable fit)
    (β : ι → Feature p) (i : ι) {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0)
    {separationSq : ℝ} (hsep : ∀ j, j ≠ i → separationSq ≤ ‖β j - β i‖ ^ 2) :
    ENNReal.ofReal ((c : ℝ) * separationSq / 4) * P {x | nearestCoefficient β (fit x) ≠ i} ≤
      ∫⁻ x, ENNReal.ofReal (quadraticLoss (observedCovariance D c) (fit x - β i)) ∂P := by
  let bad := {x | nearestCoefficient β (fit x) ≠ i}
  have hbad : MeasurableSet bad := by
    change MeasurableSet ((nearestCoefficient β ∘ fit) ⁻¹' ({i}ᶜ))
    exact (measurable_nearestCoefficient β |>.comp hfit) (measurableSet_singleton i).compl
  rw [← lintegral_indicator_const hbad]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ bad
  · rw [Set.indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    let j := nearestCoefficient β (fit x)
    have hji : j ≠ i := hx
    have htri := dist_triangle (β j) (fit x) (β i)
    rw [dist_comm (β j) (fit x)] at htri
    have hdist : dist (β j) (β i) ≤ 2 * dist (fit x) (β i) := by
      linarith [dist_nearestCoefficient_le β (fit x) i]
    have hsq := pow_le_pow_left₀ dist_nonneg hdist 2
    simp only [dist_eq_norm] at hsq
    have hpoint : separationSq / 4 ≤ ‖fit x - β i‖ ^ 2 := by
      nlinarith [hsep j hji]
    calc
      (c : ℝ) * separationSq / 4 = (c : ℝ) * (separationSq / 4) := by ring
      _ ≤ (c : ℝ) * ‖fit x - β i‖ ^ 2 := mul_le_mul_of_nonneg_left hpoint c.coe_nonneg
      _ ≤ _ := quadraticLoss_observedCovariance_ge hD c _
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

end Risk

/-- The mean test error under a uniform prior on a finite hypothesis family. -/
@[expose] noncomputable def averageTestingError {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : ι → Measure Ω) (test : Ω → ι) : ℝ≥0∞ :=
  (∑ i, P i {x | test x ≠ i}) / (Fintype.card ι : ℝ≥0∞)

section AverageRisk

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The nearest-coefficient test lower bounds the average learning risk. -/
theorem mul_averageTestingError_le_averageLearningRisk
    (P : ι → Measure (ObservedTraining n p)) (D : ι → Covariance p) (hD : ∀ i, (D i).PosSemidef)
    (θ : ι → Feature p) (c : ℝ≥0) (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit)
    {separationSq : ℝ}
    (hsep : ∀ i j, j ≠ i → separationSq ≤
      ‖predictiveCoefficient (D j) c (θ j) - predictiveCoefficient (D i) c (θ i)‖ ^ 2) :
    let β := fun i => predictiveCoefficient (D i) c (θ i)
    ENNReal.ofReal ((c : ℝ) * separationSq / 4) *
      averageTestingError P (nearestCoefficient β ∘ fit) ≤
      (∑ i, learningRisk (P i) (D i) c (θ i) fit) / (Fintype.card ι : ℝ≥0∞) := by
  intro β
  unfold averageTestingError
  rw [← mul_div_assoc, Finset.mul_sum]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => ?_) _
  exact mul_nearestCoefficientError_le_predictionLoss (P i) fit hfit β i (hD i) c (hsep i)

/-- A lower bound on every measurable test gives a worst-case learning risk lower bound. -/
theorem mul_testingError_le_iSup_learningRisk
    (P : ι → Measure (ObservedTraining n p)) (D : ι → Covariance p) (hD : ∀ i, (D i).PosSemidef)
    (θ : ι → Feature p) (c : ℝ≥0) (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit)
    {separationSq : ℝ}
    (hsep : ∀ i j, j ≠ i → separationSq ≤
      ‖predictiveCoefficient (D j) c (θ j) - predictiveCoefficient (D i) c (θ i)‖ ^ 2)
    {error : ℝ≥0∞} (herror : ∀ test, Measurable test → error ≤ averageTestingError P test) :
    ENNReal.ofReal ((c : ℝ) * separationSq / 4) * error ≤
      ⨆ i, learningRisk (P i) (D i) c (θ i) fit := by
  let β := fun i => predictiveCoefficient (D i) c (θ i)
  let risk := fun i => learningRisk (P i) (D i) c (θ i) fit
  have htest : Measurable (nearestCoefficient β ∘ fit) :=
    (measurable_nearestCoefficient β).comp hfit
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := ι)))
  calc
    _ ≤ ENNReal.ofReal ((c : ℝ) * separationSq / 4) *
      averageTestingError P (nearestCoefficient β ∘ fit) :=
      mul_le_mul' le_rfl (herror _ htest)
    _ ≤ (∑ i, risk i) / (Fintype.card ι : ℝ≥0∞) :=
      mul_averageTestingError_le_averageLearningRisk P D hD θ c fit hfit hsep
    _ ≤ (∑ _ : ι, ⨆ i, risk i) / (Fintype.card ι : ℝ≥0∞) :=
      ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => le_iSup risk i) _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        ENNReal.mul_div_cancel_right hcard (ENNReal.natCast_ne_top _)]

end AverageRisk

end Papers.arxiv_2612_42617
