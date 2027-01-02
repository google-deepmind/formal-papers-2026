/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCompactTraceCorrection
public import Papers.arxiv_2612_50207.FittedCovariancePenalty
public import Papers.arxiv_2612_50207.CovarianceCongruencePerturbation
public import Papers.arxiv_2612_50207.CompactUniformError
public import Papers.arxiv_2612_50207.PointwiseScoreCovariance
import Mathlib.Tactic

/-! # Uniform covariance consistency for known means under a leading gap -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {pDim qDim : ℕ → ℕ}
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem pairwise_bound {C : ℝ} {F : (ℝ × ℝ) → Two} {K : Set (ℝ × ℝ)}
    (hC : 0 ≤ C) (h : LipschitzOnWith C.toNNReal F K) {z w} (hz : z ∈ K) (hw : w ∈ K) :
    ‖F z-F w‖ ≤ C*dist z w := by
  simpa only [dist_eq_norm (F z), Real.coe_toNNReal C hC] using h.dist_le_mul z hz w hw

private theorem covariance_error_le (F G F' G' : Two) :
    ‖F-G‖ ≤ ‖F'-G'‖ + ‖F-F'‖ + ‖G-G'‖ := by
  calc
    _ = ‖(F'-G') + (F-F') - (G-G')‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- The ordinary covariance correction in Theorem 6.1 with known means and divisor n.
At every positive accuracy, the probability of exceeding it anywhere in K tends to zero. -/
theorem gaussian_compact_covariance_uniform_tail (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      δ < ‖traceCorrectedScoreCovariance (dim n) z.1 z.2 (fun i ↦ R n i ω) -
        fittedScorePopulation (S n) (dim n) z.1 z.2 (fun i ↦ R n i ω)‖}) atTop (𝓝 0) := by
  obtain ⟨B, C, hB, hC, E, hm, hp, hE⟩ := gaussian_traceCorrection_uniform_controls P R S hS hi
    hlaw dim K hK hk hℓ hσ hM hg hD hd hgap
  let M₀ := (gaussianDesignBound D (σ^2))^2
  let J := coefficientOuterLipschitzBound M₀ ℓ g
  have hM₀ : 0 ≤ M₀ := sq_nonneg _
  have hJ : 0 ≤ J := by dsimp [J, coefficientOuterLipschitzBound]; positivity
  let L₀ := 2*B*C + B^2*(4*M₀*J) + 4*σ^2*J
  apply compact_uniform_error_of_lipschitz P K hK _ E hm hp (C := L₀) (by dsimp [L₀]; positivity)
  · intro n ω he z hz w hw
    let r := fun i ↦ R n i ω
    let Z := rowData (R n) ω
    let A := fun t : ℝ × ℝ ↦ (traceCorrectionMatrix (dim n) t.1 t.2 Z)⁻¹
    let V := fun t : ℝ × ℝ ↦ trainingScoreCovariance (dim n) t.1 t.2 Z
    let M := fun t : ℝ × ℝ ↦ fittedScorePopulation (S n) (dim n) t.1 t.2 r
    let F := fun t : ℝ × ℝ ↦ traceCorrectedScoreCovariance (dim n) t.1 t.2 r
    obtain ⟨hgram, hgapK, hA, hLA⟩ := hE n ω he
    have hs (t) (ht : t ∈ K) := hgapK t ht
    have hV (t) (ht : t ∈ K) : ‖V t‖ ≤ 1 :=
      trainingScoreCovariance_opNorm_le_one (dim n) (hℓ.trans_le (hk t ht).1.1)
        (hℓ.trans_le (hk t ht).2.1) Z
    have hF (t) (ht : t ∈ K) : F t = A t * V t * (A t)ᵀ := by
      exact ite_eq_left (hg.trans_le (hs t ht))
    obtain ⟨hLV, hLM⟩ := fittedScoreCovariances_lipschitzOnWith r (S n) (hS n).isHermitian
      (dim n) hgram hg hℓ K (fun t ht ↦ ⟨(hk t ht).1.1, (hk t ht).2.1, hs t ht⟩)
    have h₁ : ‖A z-A w‖ ≤ C*dist z w := pairwise_bound hC hLA hz hw
    have h₂ : ‖V z-V w‖ ≤ (4*M₀*J)*dist z w := pairwise_bound (by positivity) hLV hz hw
    have h₃ : ‖M z-M w‖ ≤ (4*σ^2*J)*dist z w :=
      (pairwise_bound (show 0 ≤ 4*‖S n‖*J by positivity) hLM hz hw).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM n) (by norm_num : (0:ℝ) ≤ 4)) hJ) dist_nonneg)
    have hdif : ‖F z-F w‖ ≤ ((2*B)*C + B^2*(4*M₀*J))*dist z w := by
      rw [hF z hz, hF w hw]
      exact (covarianceCongruence_sub_opNorm_le _ _ _ _ (hA z hz).2 (hA w hw).2 (hV z hz)
        (hV w hw)).trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (mul_le_mul_of_nonneg_left h₂ (sq_nonneg B))).trans_eq (by ring))
    exact (covariance_error_le (F z) (M z) (F w) (M w)).trans
      ((add_le_add (add_le_add le_rfl hdif) h₃).trans_eq (by dsimp [L₀]; ring))
  · intro z hz
    have hpoint : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) z.1 z.2
        (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hgap tendsto_const_nhds
      · exact fun _ ↦ measureReal_mono (fun _ hω ↦ hω z hz)
      · exact fun _ ↦ measureReal_le_one
    exact gaussian_traceCorrectedScoreCovariance_consistent P R S hS hi hlaw dim (fun _ ↦ z.1)
      (fun _ ↦ z.2) (fun _ ↦ (hk z hz).1) (fun _ ↦ (hk z hz).2) hℓ hσ hM hg hD hd hpoint

/-- Uniform convergence in probability of the operator-norm error in the ordinary covariance
estimator, written using the supremum in the first conclusion of Theorem 6.1. -/
theorem gaussian_compact_covariance_consistent (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      ‖traceCorrectedScoreCovariance (dim n) z.val.1 z.val.2 (fun i ↦ R n i ω) -
        fittedScorePopulation (S n) (dim n) z.val.1 z.val.2 (fun i ↦ R n i ω)‖) := by
  let e (n : ℕ) (ω : Ω n) (z : ℝ × ℝ) :=
    ‖traceCorrectedScoreCovariance (dim n) z.1 z.2 (fun i ↦ R n i ω) -
      fittedScorePopulation (S n) (dim n) z.1 z.2 (fun i ↦ R n i ω)‖
  exact iSup_error_tendsToZero_of_uniform_tail P K e (fun _ _ _ _ ↦ norm_nonneg _)
    (gaussian_compact_covariance_uniform_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM hg hD hd hgap)

end Papers.arxiv_2612_50207
