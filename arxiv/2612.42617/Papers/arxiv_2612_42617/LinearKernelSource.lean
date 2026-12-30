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

public import Papers.arxiv_2612_42617.CriticalSmoothness
public import Papers.arxiv_2612_42617.SourceSumBounds
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Linear kernel source conditions in the latent eigenbasis (Appendix B.1) -/

@[expose] public section

open Matrix MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In L² the vectors Z are the latent coordinates in an orthonormal eigenbasis.
The Gram identity expresses their second moments, with zero eigenvalues allowed. -/
def HasScoreCovariance (d : Fin p → ℝ) (Z : Fin p → E) : Prop :=
  ∀ i j, ⟪Z i, Z j⟫ = if i = j then d i else 0

/-- The linear combination of the features Z with coefficients θ. -/
noncomputable def linearScore (Z : Fin p → E) (θ : Feature p) : E :=
  ∑ i, θ i • Z i

/-- The zero extension lets us use the full coordinate set for every spectrum. -/
noncomputable def scoreMode (d : Fin p → ℝ) (Z : Fin p → E) (i : Fin p) : E :=
  (Real.sqrt (d i))⁻¹ • Z i

/-- Positive spectral powers act by the indicated scalars on the positive modes
and annihilate their orthogonal complement. -/
noncomputable def linearKernelPower (d : Fin p → ℝ) (Z : Fin p → E) (r : ℝ) (g : E) : E :=
  ∑ i, (d i ^ r * ⟪scoreMode d Z i, g⟫) • scoreMode d Z i

namespace HasScoreCovariance

variable {d : Fin p → ℝ} {Z : Fin p → E} (h : HasScoreCovariance d Z)

include h

theorem nonneg (i : Fin p) : 0 ≤ d i := by
  have hi := h i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at hi
  exact hi ▸ sq_nonneg ‖Z i‖

theorem null (i : Fin p) (hi : d i = 0) : Z i = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [h i i, ite_eq_left rfl, hi]

theorem score_eq (i : Fin p) : Z i = Real.sqrt (d i) • scoreMode d Z i := by
  by_cases hi : d i = 0
  · simp [hi, h.null i hi]
  have hi' := Real.sqrt_pos.2 (lt_of_le_of_ne (h.nonneg i) (Ne.symm hi))
  rw [scoreMode, smul_smul, mul_inv_cancel₀ hi'.ne', one_smul]

theorem gram (i j : Fin p) :
    ⟪scoreMode d Z i, scoreMode d Z j⟫ =
      if i = j then (if d i = 0 then 0 else 1) else 0 := by
  rw [scoreMode, scoreMode, real_inner_smul_left, real_inner_smul_right, h i j]
  by_cases hij : i = j
  · subst j
    by_cases hi : d i = 0
    · simp [hi]
    rw [ite_eq_left rfl, ite_eq_right hi, ite_eq_left rfl, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt (h.nonneg i),
      inv_mul_cancel₀ hi]
  · simp [hij]

theorem mode_inner_sum (i : Fin p) (a : Fin p → ℝ) :
    ⟪scoreMode d Z i, ∑ j, a j • scoreMode d Z j⟫ = if d i = 0 then 0 else a i := by
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, h.gram, ite_eq_left rfl]
    split <;> simp
  · intro j _ hj
    simp [real_inner_smul_right, h.gram, Ne.symm hj]
  · simp

theorem mode_inner_score (i : Fin p) (θ : Feature p) :
    ⟪scoreMode d Z i, linearScore Z θ⟫ = Real.sqrt (d i) * θ i := by
  have he : linearScore Z θ = ∑ j, (Real.sqrt (d j) * θ j) • scoreMode d Z j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.score_eq j, smul_smul, mul_comm]
  rw [he, h.mode_inner_sum]
  split
  · rename_i hi
    simp [hi]
  · rfl

theorem power_one (g : E) :
    linearKernelPower d Z 1 g = ∑ i, ⟪Z i, g⟫ • Z i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_one, h.score_eq i, real_inner_smul_left, smul_smul,
    mul_right_comm, Real.mul_self_sqrt (h.nonneg i)]

theorem power_mode (i : Fin p) (r : ℝ) :
    linearKernelPower d Z r (scoreMode d Z i) = d i ^ r • scoreMode d Z i := by
  rw [linearKernelPower, Finset.sum_eq_single i]
  · rw [h.gram, ite_eq_left rfl]
    by_cases hi : d i = 0
    · simp [scoreMode, hi]
    · simp [hi]
  · intro j _ hj
    simp [h.gram, hj]
  · simp

theorem power_orthogonal (g : E) (r : ℝ)
    (hg : ∀ i, 0 < d i → ⟪scoreMode d Z i, g⟫ = 0) :
    linearKernelPower d Z r g = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (h.nonneg i).eq_or_lt with hi | hi
  · simp [scoreMode, ← hi]
  · simp [hg i hi]

theorem score_projected (θ : Feature p) :
    linearScore Z (noiselessCoefficient (diagonal d) θ) = linearScore Z θ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [noiselessCoefficient_diagonal_apply d h.nonneg]
  split
  · rename_i hi
    simp [h.null i hi]
  · rfl

theorem weighted_identity (θ : Feature p) (ν : ℝ) :
    (∑ i with 0 < d i, ⟪scoreMode d Z i, linearScore Z θ⟫ ^ 2 / d i ^ ν) =
      ∑ i with 0 < d i, (θ i)^2 / d i ^ (ν - 1) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp := (Finset.mem_filter.mp hi).2
  rw [h.mode_inner_score, mul_pow, Real.sq_sqrt hp.le, Real.rpow_sub_one hp.ne', div_div_eq_mul_div,
    mul_comm]

theorem mode_norm_sq (a : Fin p → ℝ) :
    ‖∑ i, a i • scoreMode d Z i‖ ^ 2 = ∑ i with 0 < d i, (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, h.mode_inner_sum]
  rcases (h.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · simp [hi, hi.ne', sq]

theorem bessel (g : E) :
    (∑ i with 0 < d i, ⟪scoreMode d Z i, g⟫ ^ 2) ≤ ‖g‖ ^ 2 := by
  let a := fun i => ⟪scoreMode d Z i, g⟫
  have he : ⟪∑ i, a i • scoreMode d Z i, g⟫ = ∑ i with 0 < d i, (a i)^2 := by
    rw [sum_inner, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    rcases (h.nonneg i).eq_or_lt with hi | hi
    · simp [a, scoreMode, ← hi]
    · simp [a, hi, sq]
  have hnn := sq_nonneg ‖(∑ i, a i • scoreMode d Z i) - g‖
  rw [norm_sub_sq_real, he, h.mode_norm_sq] at hnn
  change (∑ i with 0 < d i, (a i)^2) ≤ _
  linarith

/-- Equality of the two source classes via their shared weighted radius. -/
theorem weighted_iff_kernel (θ : Feature p) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∑ i with 0 < d i, (θ i)^2 / d i ^ (ν - 1)) ≤ R^2 ↔
      ∃ g : E, ‖g‖ ≤ R ∧ linearScore Z θ = linearKernelPower d Z (ν / 2) g := by
  constructor
  · intro hw
    let a := fun i => θ i / d i ^ ((ν-1)/2)
    refine ⟨∑ i, a i • scoreMode d Z i, le_of_sq_le_sq ?_ hR, ?_⟩
    · rw [h.mode_norm_sq]
      refine le_trans (le_of_eq ?_) hw
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [a]
      rw [div_pow, ← Real.rpow_natCast (d i ^ _), ← Real.rpow_mul (h.nonneg i)]
      norm_num
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.mode_inner_sum, h.score_eq i, smul_smul]
      rcases (h.nonneg i).eq_or_lt with hi | hi
      · simp [← hi]
      rw [ite_eq_right hi.ne', Real.sqrt_eq_rpow]
      have hp : d i ^ (ν / 2) = d i ^ (1/2 : ℝ) * d i ^ ((ν-1)/2) := by
        rw [← Real.rpow_add hi]; congr 1; ring
      dsimp [a]
      rw [hp, mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hi ((ν-1)/2)).ne', mul_comm]
  · rintro ⟨g, hg, he⟩
    rw [← h.weighted_identity, he]
    refine le_trans (le_of_eq ?_) ((h.bessel g).trans (pow_le_pow_left₀ (norm_nonneg g) hg 2))
    refine Finset.sum_congr rfl fun i hi => ?_
    have hp := (Finset.mem_filter.mp hi).2
    rw [linearKernelPower, h.mode_inner_sum, ite_eq_right hp.ne', mul_pow]
    have hs : (d i ^ (ν/2))^2 = d i ^ ν := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num
    rw [hs, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hp ν).ne']

/-- In any orthonormal eigenbasis, projection discards the unidentifiable coordinates.
This includes the exponent one where a null coordinate otherwise contributes to the norm. -/
theorem projected_iff_weighted {S : Set (Fin p → ℝ)} (hdS : d ∈ S)
    (θ : Feature p) (U : Covariance p) (hU : U * Uᵀ = 1) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    InOrientedSourceBall S ν R (U * diagonal d * Uᵀ)
        (noiselessCoefficient (U * diagonal d * Uᵀ) (rotateFeature U θ)) ↔
      (∑ i with 0 < d i, (θ i)^2 / d i ^ (ν - 1)) ≤ R^2 := by
  have he := congrArg (rotateFeature U)
    (canonicalPredictiveCoefficient_in_eigenbasis d h.nonneg U hU 0 θ)
  have hc (w : Feature p) : rotateFeature U (rotateFeature Uᵀ w) = w := by
    simp [rotateFeature, mulVec_mulVec, hU]
  simp only [canonicalPredictiveCoefficient, ite_true, hc] at he
  have hsupp (i : Fin p) (hi : d i = 0) : noiselessCoefficient (diagonal d) θ i = 0 := by
    rw [noiselessCoefficient_diagonal_apply d h.nonneg, ite_eq_left hi]
  rw [he, inOrientedSourceBall_iff_sourceRadiusSq_of_supported hdS h.nonneg _ hsupp U hU ν hR,
    sourceRadiusSq, Finset.sum_filter]
  apply iff_of_eq
  refine congrArg (fun x : ℝ => x ≤ R^2) (Finset.sum_congr rfl fun i _ => ?_)
  rw [noiselessCoefficient_diagonal_apply d h.nonneg]
  rcases (h.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · simp [hi, hi.ne']

/-- Appendix B.1. The source ball of the projected coefficient corresponds exactly
to the image of the Hilbert ball by the spectral power with exponent ν / 2. -/
theorem projected_iff_kernel {S : Set (Fin p → ℝ)} (hdS : d ∈ S)
    (θ : Feature p) (U : Covariance p) (hU : U * Uᵀ = 1) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    InOrientedSourceBall S ν R (U * diagonal d * Uᵀ)
        (noiselessCoefficient (U * diagonal d * Uᵀ) (rotateFeature U θ)) ↔
      ∃ g : E, ‖g‖ ≤ R ∧ linearScore Z θ = linearKernelPower d Z (ν / 2) g :=
  (h.projected_iff_weighted hdS θ U hU ν hR).trans (h.weighted_iff_kernel θ ν hR)

/-- At exponent one, there is a Euclidean representative in the ball.
An arbitrary representative may have larger norm. -/
theorem half_power_iff_ball (θ : Feature p) {R : ℝ} (hR : 0 ≤ R) :
    (∃ g : E, ‖g‖ ≤ R ∧ linearScore Z θ = linearKernelPower d Z (1 / 2) g) ↔
      ∃ w : Feature p, ‖w‖ ≤ R ∧ linearScore Z θ = linearScore Z w := by
  rw [← h.weighted_iff_kernel θ 1 hR]
  constructor
  · intro hw
    refine ⟨noiselessCoefficient (diagonal d) θ, le_of_sq_le_sq ?_ hR, (h.score_projected θ).symm⟩
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (le_of_eq ?_) hw
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [noiselessCoefficient_diagonal_apply d h.nonneg]
    rcases (h.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    · simp [hi, hi.ne']
  · rintro ⟨w, hw, he⟩
    rw [← h.weighted_identity, he, h.weighted_identity]
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · simp
    · exact sq_nonneg _

end HasScoreCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

/-- The Gram hypothesis in L² is exactly the diagonal second moment identity. -/
theorem hasScoreCovariance_iff_integral (d : Fin p → ℝ) (Z : Fin p → Lp ℝ 2 ρ) :
    HasScoreCovariance d Z ↔
      ∀ i j, (∫ z, Z i z * Z j z ∂ρ) = if i = j then d i else 0 := by
  simp only [HasScoreCovariance, L2.inner_def, RCLike.inner_apply', conj_trivial]

/-- The abstract sum of L² coordinates represents the pointwise score almost everywhere. -/
theorem linearScore_ae (Z : Fin p → Lp ℝ 2 ρ) (θ : Feature p) :
    ∀ᵐ z ∂ρ, linearScore Z θ z = ∑ i, θ i * Z i z := by
  have hs : ∀ᵐ z ∂ρ, ∀ i, (θ i • Z i : Lp ℝ 2 ρ) z = θ i * Z i z :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (θ i) (Z i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => θ i • Z i), hs] with z hz h
  rw [linearScore, hz, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The first power is the integral operator for the linear kernel in the chosen basis. -/
theorem linearKernelPower_one_ae {d : Fin p → ℝ} {Z : Fin p → Lp ℝ 2 ρ}
    (h : HasScoreCovariance d Z) (g : Lp ℝ 2 ρ) :
    ∀ᵐ z ∂ρ, linearKernelPower d Z 1 g z =
      ∫ z', (∑ i, Z i z * Z i z') * g z' ∂ρ := by
  let a : Feature p := WithLp.toLp 2 (fun i => ⟪Z i, g⟫)
  rw [h.power_one]
  filter_upwards [linearScore_ae Z a] with z hz
  change linearScore Z a z = _
  rw [hz]
  simp_rw [Finset.sum_mul, mul_assoc]
  have hint (i : Fin p) : Integrable (fun z' => Z i z * (Z i z' * g z')) ρ :=
    ((Lp.memLp (Z i)).integrable_mul (Lp.memLp g)).const_mul (Z i z)
  rw [integral_finsetSum _ (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪Z i, g⟫ * Z i z = _
  rw [integral_const_mul, mul_comm, L2.inner_def]
  simp only [RCLike.inner_apply', conj_trivial]

/-- The Appendix B.1 equivalence in L² for the original coefficient θ.
The columns of U give the latent eigenbasis and Z contains its scalar scores. -/
theorem linearKernel_source_iff {S : Set (Fin p → ℝ)} {d : Fin p → ℝ} (hdS : d ∈ S)
    (Z : Fin p → Lp ℝ 2 ρ)
    (hm : ∀ i j, (∫ z, Z i z * Z j z ∂ρ) = if i = j then d i else 0)
    (θ : Feature p) (U : Covariance p) (hU : U * Uᵀ = 1) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    InOrientedSourceBall S ν R (U * diagonal d * Uᵀ)
        (noiselessCoefficient (U * diagonal d * Uᵀ) θ) ↔
      ∃ g : Lp ℝ 2 ρ, ‖g‖ ≤ R ∧
        ∀ᵐ z ∂ρ, (∑ i, rotateFeature Uᵀ θ i * Z i z) = linearKernelPower d Z (ν / 2) g z := by
  have h := (hasScoreCovariance_iff_integral d Z).mpr hm
  have he := h.projected_iff_kernel hdS (rotateFeature Uᵀ θ) U hU ν hR
  have hc : rotateFeature U (rotateFeature Uᵀ θ) = θ := by
    simp [rotateFeature, mulVec_mulVec, hU]
  rw [hc] at he
  rw [he]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  constructor
  · intro hg
    filter_upwards [linearScore_ae Z (rotateFeature Uᵀ θ)] with z hz
    rw [← hz, hg]
  · intro hg
    apply Lp.ext
    filter_upwards [linearScore_ae Z (rotateFeature Uᵀ θ), hg] with z hz hg'
    exact hz.trans hg'

end Papers.arxiv_2612_42617
