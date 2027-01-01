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

public import Papers.arxiv_2612_42617.RotationResponseKL
public import Papers.arxiv_2612_42617.TestingReduction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Coefficient separation for the rotation alternatives
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem single_eq_smul_single_one (k : Fin p) (γ : ℝ) :
    (EuclideanSpace.single k γ : Feature p) = γ • (EuclideanSpace.single k 1 : Feature p) := by
  change WithLp.toLp 2 (Pi.single k γ : Fin p → ℝ) = _
  rw [show (Pi.single k γ : Fin p → ℝ) = γ • (Pi.single k 1 : Fin p → ℝ) by
    simpa only [smul_eq_mul, mul_one] using Pi.single_smul' k γ (1 : ℝ)]
  rfl

/-- The predictive coefficient after rotating the distinguished coordinate toward `v`. -/
theorem rotateFeature_planeRotation_single (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ) (hvk : v k = 0) :
    rotateFeature (planeRotation k v t) (EuclideanSpace.single k γ) =
      γ • (Real.cos t • (EuclideanSpace.single k 1 : Feature p) +
        Real.sin t • WithLp.toLp 2 v) := by
  rw [single_eq_smul_single_one k γ]
  change WithLp.toLp 2 (planeRotation k v t *ᵥ (γ • (Pi.single k 1 : Fin p → ℝ))) = _
  rw [mulVec_smul, planeRotation_mulVec_single k v t hvk]
  rfl

/-- Exact squared separation of coefficients from two rotated alternatives. -/
theorem norm_sq_planeRotation_sub_planeRotation (k : Fin p) (v w : Fin p → ℝ) (t γ : ℝ)
    (hvk : v k = 0) (hwk : w k = 0) :
    let β₀ : Feature p := EuclideanSpace.single k γ
    ‖rotateFeature (planeRotation k v t) β₀ - rotateFeature (planeRotation k w t) β₀‖ ^ 2 =
      γ ^ 2 * Real.sin t ^ 2 * ‖(WithLp.toLp 2 (v - w) : Feature p)‖ ^ 2 := by
  intro β₀
  have hdiff : rotateFeature (planeRotation k v t) β₀ - rotateFeature (planeRotation k w t) β₀ =
      (γ * Real.sin t) • (WithLp.toLp 2 (v - w) : Feature p) := by
    change rotateFeature (planeRotation k v t) (EuclideanSpace.single k γ) -
      rotateFeature (planeRotation k w t) (EuclideanSpace.single k γ) = _
    rw [rotateFeature_planeRotation_single k v t γ hvk,
      rotateFeature_planeRotation_single k w t γ hwk,
      WithLp.toLp_sub]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]

/-- Exact squared separation of a rotated coefficient from the reference coefficient. -/
theorem norm_sq_planeRotation_sub_reference (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ)
    (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) :
    let β₀ : Feature p := EuclideanSpace.single k γ
    ‖rotateFeature (planeRotation k v t) β₀ - β₀‖ ^ 2 = 2 * γ ^ 2 * (1 - Real.cos t) := by
  intro β₀
  let e : Feature p := EuclideanSpace.single k 1
  let u : Feature p := WithLp.toLp 2 v
  have hdiff : rotateFeature (planeRotation k v t) β₀ - β₀ =
      γ • ((Real.cos t - 1) • e + Real.sin t • u) := by
    change rotateFeature (planeRotation k v t) (EuclideanSpace.single k γ) -
      EuclideanSpace.single k γ = _
    rw [rotateFeature_planeRotation_single k v t γ hvk, single_eq_smul_single_one k γ]
    change γ • (Real.cos t • e + Real.sin t • u) - γ • e = _
    module
  have he : ‖e‖ = 1 := by simp [e]
  have hu : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [dotProduct, pow_two] using hvv
  have heu : ⟪e, u⟫ = 0 := by
    simp [e, u, EuclideanSpace.inner_single_left, hvk]
  have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 2 * (1 - Real.cos t) := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  calc
    _ = γ ^ 2 * ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_smul_right, he, hu, heu]
      ring
    _ = _ := by rw [htrig]; ring

private theorem quarter_sq_le_sin_sq {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ^ 2 / 4 ≤ Real.sin t ^ 2 := by
  have hsq : t ^ 2 ≤ 1 := by simpa using (sq_le_sq' (by linarith) ht₁)
  have hcubic : t ^ 3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left hsq ht₀]
  have hsin : t / 2 ≤ Real.sin t := by linarith [Real.sin_ge_sub_cube ht₀]
  have hsin_sq : (t / 2) ^ 2 ≤ Real.sin t ^ 2 := sq_le_sq' (by linarith) hsin
  nlinarith

/-- At angles between zero and one radian, coefficient separation keeps the packing separation. -/
theorem norm_sq_planeRotation_sub_planeRotation_ge (k : Fin p) (v w : Fin p → ℝ) (t γ : ℝ)
    (hvk : v k = 0) (hwk : w k = 0) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let β₀ : Feature p := EuclideanSpace.single k γ
    γ ^ 2 * (t ^ 2 / 4) * ‖(WithLp.toLp 2 (v - w) : Feature p)‖ ^ 2 ≤
      ‖rotateFeature (planeRotation k v t) β₀ - rotateFeature (planeRotation k w t) β₀‖ ^ 2 := by
  intro β₀
  rw [norm_sq_planeRotation_sub_planeRotation k v w t γ hvk hwk]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (quarter_sq_le_sin_sq ht₀ ht₁) (sq_nonneg γ)) (sq_nonneg _)

/-- The reference and one rotated alternative are separated at the same small-angle scale. -/
theorem norm_sq_planeRotation_sub_reference_ge (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ)
    (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let β₀ : Feature p := EuclideanSpace.single k γ
    γ ^ 2 * (t ^ 2 / 4) ≤ ‖rotateFeature (planeRotation k v t) β₀ - β₀‖ ^ 2 := by
  intro β₀
  rw [norm_sq_planeRotation_sub_reference k v t γ hvk hvv]
  have htrig : t ^ 2 / 4 ≤ 2 * (1 - Real.cos t) := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (1 - Real.cos t), quarter_sq_le_sin_sq ht₀ ht₁]
  calc
    _ ≤ γ ^ 2 * (2 * (1 - Real.cos t)) := mul_le_mul_of_nonneg_left htrig (sq_nonneg γ)
    _ = _ := by ring

/-- The actual predictive coefficient in a rotated measurement model. -/
theorem predictiveCoefficient_planeRotation_source_single (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c : ℝ≥0} (hc : 0 < c) (k : Fin p) (hdk : 0 < d k) (v : Fin p → ℝ) (t ν R : ℝ)
    (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) :
    let U := planeRotation k v t
    let θ₀ : Feature p := EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))
    predictiveCoefficient (U * diagonal d * Uᵀ) c (rotateFeature U θ₀) =
      rotateFeature U (EuclideanSpace.single k (R * d k ^ ((ν + 1) / 2) / ((c : ℝ) + d k))) := by
  intro U θ₀
  rw [predictiveCoefficient_rotate _ _ c θ₀ (planeRotation_mul_transpose k v t hvk hvv)]
  exact congrArg (rotateFeature U) (predictiveCoefficient_diagonal_source_single d hd hc k hdk ν R)

private theorem testingAngle_le_one {t ε₀ α c d : ℝ} (ht₀ : 0 ≤ t) (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1)
    (hα : α ≤ 1) (hc : 0 < c) (hd : 0 ≤ d) (ht : t ^ 2 = ε₀ * α * (c / (c + d))) : t ≤ 1 := by
  have hs := add_pos_of_pos_of_nonneg hc hd
  have hprod : ε₀ * α ≤ 1 := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hα hε.1).trans
      (show ε₀ * 1 ≤ 1 by simpa using hε.2)
  have hr : c / (c + d) ≤ 1 := (div_le_iff₀ hs).mpr (by
    simpa only [one_mul] using (show c ≤ c + d from le_add_of_nonneg_right hd))
  have htSq : t ^ 2 ≤ 1 := by
    rw [ht]
    simpa using mul_le_mul hprod hr (div_nonneg hc.le hs.le) (zero_le_one : (0 : ℝ) ≤ 1)
  exact (sq_le_sq₀ ht₀ zero_le_one).mp (by simpa using htSq)

private theorem testingAngle_predictionScale_eq {t ε₀ α c d ν R packingSq : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : t ^ 2 = ε₀ * α * (c / (c + d))) :
    c * ((R * d ^ ((ν + 1) / 2) / (c + d)) ^ 2 * (t ^ 2 / 4) * packingSq) / 4 =
      ε₀ * α * (R ^ 2 * c ^ 2 * d ^ (ν + 1) / (c + d) ^ 3) * packingSq / 16 := by
  have hpow : (d ^ ((ν + 1) / 2)) ^ 2 = d ^ (ν + 1) := by
    rw [← Real.rpow_two (d ^ ((ν + 1) / 2)), ← Real.rpow_mul hd.le,
      show (ν + 1) / 2 * 2 = ν + 1 by ring]
  rw [ht, div_pow, mul_pow, hpow]
  field_simp [(add_pos hc hd).ne']
  ring

/-- A testing error lower bound gives the rotation contribution to worst-case learning risk. -/
theorem mul_testingError_le_iSup_planeRotation_learningRisk {ι : Type*}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : ι → Measure (ObservedTraining n p)) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (k : Fin p) (hdk : 0 < d k) {c : ℝ≥0} (hc : 0 < c) (ν R t : ℝ) (ht₀ : 0 ≤ t)
    (T : Finset (Fin p)) (hk : k ∉ T) (v : ι → Fin p → ℝ)
    (hv : ∀ i j, j ∉ T → v i j = 0) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    {ε₀ packingSq : ℝ} (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1)
    (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * ((c : ℝ) / ((c : ℝ) + d k)))
    (hpack : ∀ i j, j ≠ i → packingSq ≤ ‖(WithLp.toLp 2 (v j - v i) : Feature p)‖ ^ 2)
    (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit)
    {error : ℝ≥0∞} (herror : ∀ test, Measurable test → error ≤ averageTestingError P test) :
    let θ₀ : Feature p := EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))
    let U := fun i => planeRotation k (v i) t
    ENNReal.ofReal (ε₀ * min 1 ((T.card : ℝ) / n) *
      (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) * packingSq / 16) * error ≤
      ⨆ i, learningRisk (P i) (U i * diagonal d * (U i)ᵀ) c (rotateFeature (U i) θ₀) fit := by
  intro θ₀ U
  let D := fun i => U i * diagonal d * (U i)ᵀ
  let θ := fun i => rotateFeature (U i) θ₀
  let γ := R * d k ^ ((ν + 1) / 2) / ((c : ℝ) + d k)
  have hbase : (diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  have hD (i : ι) : (D i).PosSemidef := by
    simpa only [D, conjTranspose_eq_transpose_of_trivial] using
      hbase.mul_mul_conjTranspose_same (U i)
  have hβ (i : ι) : predictiveCoefficient (D i) c (θ i) =
      rotateFeature (U i) (EuclideanSpace.single k γ) :=
    predictiveCoefficient_planeRotation_source_single d hd hc k hdk
      (v i) t ν R (hv i k hk) (hunit i)
  have ht₁ : t ≤ 1 := testingAngle_le_one ht₀ hε (min_le_left 1 _) hc (hd k) ht
  have hsep (i j : ι) (hji : j ≠ i) : γ ^ 2 * (t ^ 2 / 4) * packingSq ≤
      ‖predictiveCoefficient (D j) c (θ j) - predictiveCoefficient (D i) c (θ i)‖ ^ 2 := by
    rw [hβ j, hβ i]
    calc
      _ ≤ γ ^ 2 * (t ^ 2 / 4) * ‖(WithLp.toLp 2 (v j - v i) : Feature p)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hpack i j hji) (by positivity)
      _ ≤ _ := norm_sq_planeRotation_sub_planeRotation_ge k (v j) (v i) t γ
        (hv j k hk) (hv i k hk) ht₀ ht₁
  have hscale : (c : ℝ) * (γ ^ 2 * (t ^ 2 / 4) * packingSq) / 4 = _ :=
    testingAngle_predictionScale_eq hc hdk ht
  rw [← hscale]
  exact mul_testingError_le_iSup_learningRisk P D hD θ c fit hfit hsep herror

/-- The two-point version compares one rotated experiment with the reference experiment. -/
theorem mul_testingError_le_max_planeRotationPair_learningRisk
    (P₀ Pv : Measure (ObservedTraining n p)) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (k : Fin p) (hdk : 0 < d k) {c : ℝ≥0} (hc : 0 < c) (ν R t : ℝ) (ht₀ : 0 ≤ t)
    (T : Finset (Fin p)) (hk : k ∉ T) (v : Fin p → ℝ) (hv : ∀ j, j ∉ T → v j = 0)
    (hunit : v ⬝ᵥ v = 1) {ε₀ : ℝ} (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1)
    (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * ((c : ℝ) / ((c : ℝ) + d k)))
    (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit) {error : ℝ≥0∞}
    (herror : ∀ test : ObservedTraining n p → Fin 2, Measurable test →
      error ≤ averageTestingError ![P₀, Pv] test) :
    let θ₀ : Feature p := EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))
    let U := planeRotation k v t
    ENNReal.ofReal (ε₀ * min 1 ((T.card : ℝ) / n) *
      (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) / 16) * error ≤
      max (learningRisk P₀ (diagonal d) c θ₀ fit)
        (learningRisk Pv (U * diagonal d * Uᵀ) c (rotateFeature U θ₀) fit) := by
  intro θ₀ U
  let Dv := U * diagonal d * Uᵀ
  let θv := rotateFeature U θ₀
  let γ := R * d k ^ ((ν + 1) / 2) / ((c : ℝ) + d k)
  let D : Fin 2 → Covariance p := ![diagonal d, Dv]
  let θ : Fin 2 → Feature p := ![θ₀, θv]
  let P : Fin 2 → Measure (ObservedTraining n p) := ![P₀, Pv]
  have hbase : (diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  have hDv : Dv.PosSemidef := by
    simpa only [Dv, conjTranspose_eq_transpose_of_trivial] using hbase.mul_mul_conjTranspose_same U
  have hD (i : Fin 2) : (D i).PosSemidef := by
    fin_cases i
    · exact hbase
    · exact hDv
  have hβ₀ : predictiveCoefficient (diagonal d) c θ₀ = EuclideanSpace.single k γ :=
    predictiveCoefficient_diagonal_source_single d hd hc k hdk ν R
  have hβv : predictiveCoefficient Dv c θv = rotateFeature U (EuclideanSpace.single k γ) :=
    predictiveCoefficient_planeRotation_source_single d hd hc k hdk v t ν R (hv k hk) hunit
  have ht₁ : t ≤ 1 := testingAngle_le_one ht₀ hε (min_le_left 1 _) hc (hd k) ht
  have hpair : γ ^ 2 * (t ^ 2 / 4) ≤
      ‖predictiveCoefficient Dv c θv - predictiveCoefficient (diagonal d) c θ₀‖ ^ 2 := by
    rw [hβ₀, hβv]
    exact norm_sq_planeRotation_sub_reference_ge k v t γ (hv k hk) hunit ht₀ ht₁
  have hsep (i j : Fin 2) (hji : j ≠ i) : γ ^ 2 * (t ^ 2 / 4) ≤
      ‖predictiveCoefficient (D j) c (θ j) - predictiveCoefficient (D i) c (θ i)‖ ^ 2 := by
    fin_cases i <;> fin_cases j
    · exact (hji rfl).elim
    · exact hpair
    · change γ ^ 2 * (t ^ 2 / 4) ≤
        ‖predictiveCoefficient (diagonal d) c θ₀ - predictiveCoefficient Dv c θv‖ ^ 2
      rw [norm_sub_rev]
      exact hpair
    · exact (hji rfl).elim
  have hscale : (c : ℝ) * (γ ^ 2 * (t ^ 2 / 4)) / 4 =
      ε₀ * min 1 ((T.card : ℝ) / n) *
        (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) / 16 := calc
    _ = (c : ℝ) * (γ ^ 2 * (t ^ 2 / 4) * 1) / 4 := by rw [mul_one]
    _ = ε₀ * min 1 ((T.card : ℝ) / n) *
        (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) * 1 / 16 :=
      testingAngle_predictionScale_eq hc hdk ht
    _ = _ := by rw [mul_one]
  rw [← hscale]
  refine (mul_testingError_le_iSup_learningRisk P D hD θ c fit hfit hsep herror).trans (iSup_le ?_)
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

end Papers.arxiv_2612_42617
