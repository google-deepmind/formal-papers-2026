/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredRidgePencil
public import Papers.arxiv_2612_50207.PointwiseScoreCorrelation
public import Papers.arxiv_2612_50207.ReducedInverseRepresentation
public import Papers.arxiv_2612_50207.LeadingProjectorPerturbation
import Mathlib.Tactic

/-! # The ordinary trace correction after sample centering (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n m p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "rows[" A "]" => (fun i ↦ toLp 2 (A i))
local notation "c[" m "]" => ((m : ℝ)/(m+1 : ℕ))

private theorem whitening_smul (S : M) (hS : S.PosSemidef) {x y c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    ridgeWhitening (c • S).toBlocks₁₁ (c • S).toBlocks₂₂ (c*x) (c*y) =
      (√c)⁻¹ • ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y := by
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  obtain ⟨F, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hB : B.PosDef := F.metric_pos
  let : Invertible c := invertibleOfNonzero hc.ne'
  have hinv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    simpa only [invOf_eq_inv] using B.inv_smul c (B.isUnit_iff_isUnit_det.mp hB.isUnit)
  unfold ridgeWhitening
  rw [(ridgePencil_smul S x y c).2]
  change CFC.sqrt ((c • B)⁻¹) = _
  rw [hinv]
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow, sq_sqrt hc.le,
      CFC.sqrt_mul_sqrt_self _ hB.inv.posSemidef.nonneg]
  · exact ((CFC.sqrt_nonneg B⁻¹).posSemidef.smul (inv_nonneg.mpr (sqrt_nonneg _))).nonneg

/-- Common scaling of the pencil divides the ordinary reduced inverse by the scale.
Only the leading root has to be simple. -/
theorem reducedRidgeInverse_smul (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N) {x y c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hg : 0 < leadingRidgeGap dim x y S) :
    reducedRidgeInverse dim (c*x) (c*y) (c • S) = c⁻¹ • reducedRidgeInverse dim x y S := by
  have hr := selectedRidgeRoot_smul S hS hx hy hc
  have hgc : 0 < leadingRidgeGap dim (c*x) (c*y) (c • S) := by
    simpa only [leadingRidgeGap, hr] using hg
  have hw := whitening_smul S hS hx hy hc
  have hh : whitenedRidgePencil (c • S) (c*x) (c*y) = whitenedRidgePencil S x y := by
    simp only [whitenedRidgePencil, hw, (ridgePencil_smul S x y c).1, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have hs : (√c)⁻¹*(c*(√c)⁻¹) = 1 := by
      rw [show (√c)⁻¹*(c*(√c)⁻¹) = c*((√c)⁻¹)^2 by ring, inv_pow, sq_sqrt hc.le,
        mul_inv_cancel₀ hc.ne']
    rw [hs, one_smul]
  have hSc := hS.smul hc.le
  have hx' := mul_pos hc hx
  have hy' := mul_pos hc hy
  obtain ⟨F, hFr, hFu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  obtain ⟨G, _, hGu⟩ := exists_selectedWhitenedBasis (c • S) hSc dim hx' hy'
  have hp := F.leadingProjector_sub_opNorm_le G dim hg
    (by simp only [leadingRidgeGap, hFr, le_refl])
  have hp₀ := hp.trans_eq (show 2 * ‖whitenedRidgePencil S x y -
      whitenedRidgePencil (c • S) (c*x) (c*y)‖ / leadingRidgeGap dim x y S = 0 by rw [hh]; simp)
  have hP : ridgeLeadingProjector (c • S) dim (c*x) (c*y) = ridgeLeadingProjector S dim x y := by
    simpa only [ridgeLeadingProjector, ← hFu, ← hGu] using (sub_eq_zero.mp
      (norm_le_zero_iff.mp hp₀)).symm
  have hT : ridgeShiftedLeadingMatrix (c • S) dim (c*x) (c*y) =
      ridgeShiftedLeadingMatrix S dim x y := by
    simp only [ridgeShiftedLeadingMatrix, hh, hr, hP]
  rw [reducedRidgeInverse_eq_whitened_sandwich _ hSc dim hx' hy' hgc,
    reducedRidgeInverse_eq_whitened_sandwich S hS dim hx hy hg, hT, hP, hw]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow, sq_sqrt hc.le]

/-- In each normalized block trace, the reciprocal scales of R and S cancel. -/
theorem normalizedTraceMatrix_inv_smul_smul (ν : ℕ) (R S : M) {c : ℝ} (hc : c ≠ 0) :
    normalizedTraceMatrix ν (c⁻¹ • R) (c • S) = normalizedTraceMatrix ν R S := by
  unfold normalizedTraceMatrix
  change _ • !![trace ((c⁻¹ • R.toBlocks₁₁) * (c • S.toBlocks₁₁)),
    trace ((c⁻¹ • R.toBlocks₁₂) * (c • S.toBlocks₂₁));
    trace ((c⁻¹ • R.toBlocks₂₁) * (c • S.toBlocks₁₂)),
    trace ((c⁻¹ • R.toBlocks₂₂) * (c • S.toBlocks₂₂))] = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Reduced inverse and normalized trace matrix for the centered fit and the contrast fit.
The empirical covariances use their respective row counts; both traces use m. -/
theorem IsCenteringContrast.reducedInverse_trace_eq {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) (Z : Matrix (Fin (m+1)) I ℝ)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < leadingRidgeGap dim x y (empiricalGram (sampleCenter (m+1) * Z))) :
    let c := c[m]
    let S := empiricalGram (sampleCenter (m+1) * Z)
    let S' := empiricalGram (Oᵀ*Z)
    let R := reducedRidgeInverse dim x y S
    let R' := reducedRidgeInverse dim (x/c) (y/c) S'
    R = c⁻¹ • R' ∧ normalizedTraceMatrix m R S = normalizedTraceMatrix m R' S' := by
  intro c S S' R R'
  have hc : 0 < c := by dsimp [c]; positivity
  have hS : S = c • S' := hO.empiricalGram_eq hm Z
  have hr := (hO.ridgePencil_eq hm Z hx hy).2.2
  have hg' : 0 < leadingRidgeGap dim (x/c) (y/c) S' := by
    simpa only [leadingRidgeGap, hr] using hg
  have hcancel (a : ℝ) : c*(a/c) = a := by field_simp
  have hR : R = c⁻¹ • R' := by
    dsimp only [R]
    rw [hS]
    simpa only [hcancel] using reducedRidgeInverse_smul S' (empiricalGram_posSemidef _)
      dim (div_pos hx hc) (div_pos hy hc) hc hg'
  exact ⟨hR, by rw [hR, hS, normalizedTraceMatrix_inv_smul_smul _ _ _ hc.ne']⟩

/-- The ordinary corrected covariance for a data matrix with specified trace divisor ν.
The empirical Gram matrix always uses the row count. -/
noncomputable def traceCovarianceWithDivisor (ν : ℕ) (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) : Two :=
  let S := empiricalGram Z
  let G := normalizedTraceMatrix ν (reducedRidgeInverse dim x y S) S
  let t := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S
  let A := (1 + G * deletionScoreMatrix t)⁻¹
  if 0 < leadingRidgeGap dim x y S then A * trainingScoreCovariance dim x y Z * Aᵀ else 0

/-- Squared correlation reported with the supplied trace divisor and the ordinary
estimator's zero convention. -/
noncomputable def traceCorrSqWithDivisor (ν : ℕ) (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) : ℝ :=
  let H := traceCovarianceWithDivisor ν dim x y Z
  let t := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z)
  if 0 < t ∧ 0 < H 0 0 ∧ 0 < H 1 1 then covarianceCorrSq H else 0

/-- Using the row count as trace divisor recovers the existing known-means estimators. -/
theorem traceEstimatesWithDivisor_eq_knownMeans (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) :
    traceCovarianceWithDivisor n dim x y Z = traceCorrectedScoreCovariance dim x y (rows[Z]) ∧
    traceCorrSqWithDivisor n dim x y Z = traceCorrectedScoreCorrSq dim x y (rows[Z]) :=
  ⟨rfl, rfl⟩

/-- Equation (centering-correction) for the ordinary estimator, including the zero
output at a tied leading root or a singular correction. -/
theorem IsCenteringContrast.traceEstimates_eq {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) (Z : Matrix (Fin (m+1)) I ℝ)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let c := c[m]
    let Z₀ := sampleCenter (m+1) * Z
    let Z' := Oᵀ*Z
    traceCovarianceWithDivisor m dim x y Z₀ =
      traceCorrectedScoreCovariance dim (x/c) (y/c) (rows[Z']) ∧
    traceCorrSqWithDivisor m dim x y Z₀ =
      traceCorrectedScoreCorrSq dim (x/c) (y/c) (rows[Z']) := by
  intro c Z₀ Z'
  obtain ⟨hM, hQ⟩ := traceEstimatesWithDivisor_eq_knownMeans dim (x/c) (y/c) Z'
  rw [← hM, ← hQ]
  have hr (j) : selectedRidgeRoot x y j (empiricalGram Z₀) =
      selectedRidgeRoot (x/c) (y/c) j (empiricalGram Z') := (hO.ridgePencil_eq hm Z hx hy).2.2 j
  have hgap : leadingRidgeGap dim x y (empiricalGram Z₀) =
      leadingRidgeGap dim (x/c) (y/c) (empiricalGram Z') := by simp only [leadingRidgeGap, hr]
  have hcov : traceCovarianceWithDivisor m dim x y Z₀ =
      traceCovarianceWithDivisor m dim (x/c) (y/c) Z' := by
    by_cases hg : 0 < leadingRidgeGap dim x y (empiricalGram Z₀)
    · have hG := (hO.reducedInverse_trace_eq hm Z dim hx hy hg).2
      have hV := (hO.fittedScoreCovariances_eq hm Z (0 : M) dim hx hy hg).1
      have hg' : 0 < leadingRidgeGap dim (x/c) (y/c) (empiricalGram Z') := hgap ▸ hg
      unfold traceCovarianceWithDivisor
      rw [ite_eq_left hg, ite_eq_left hg', hr, hG, hV]
    · simp only [traceCovarianceWithDivisor, ← hgap, ite_eq_right hg]
  exact ⟨hcov, by simp only [traceCorrSqWithDivisor, hcov, hr]⟩

end Papers.arxiv_2612_50207
