/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeRoots
public import Papers.arxiv_2612_50207.OmittedGaussianScore
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-! # Change in the generalized Rayleigh quotient after deletion (Appendix B.1)

With known means and a common divisor n, removing one row changes the two
pencil matrices by UJUᵀ and UUᵀ. Passing these changes through the quadratic
forms leaves only the two scores Uᵀv. Positive ridge penalties ensure that
the full and retained denominators are positive for every nonzero v.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

/-- Generalized Rayleigh quotient of the pencil C − tB at v. -/
noncomputable def generalizedRayleighQuotient {ι : Type*} [Fintype ι]
    (C B : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (B *ᵥ v))

/-- The matrix J that exchanges the coordinates of a pair of scores. -/
def scoreExchange : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The two-dimensional matrix Eₜ = tI − J from Section 5. -/
noncomputable def deletionScoreMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  t • 1 - scoreExchange

/-- Algebraic identity for the update (C − UJUᵀ, B − UUᵀ) at any admissible v. -/
theorem generalizedRayleighQuotient_sub_update {ι : Type*} [Fintype ι]
    (C B : Matrix ι ι ℝ) (U : Matrix ι (Fin 2) ℝ) (v : ι → ℝ)
    (hb : v ⬝ᵥ (B *ᵥ v) ≠ 0) (hd : v ⬝ᵥ ((B - U * Uᵀ) *ᵥ v) ≠ 0) :
    let t := generalizedRayleighQuotient C B v
    let h := Uᵀ *ᵥ v
    generalizedRayleighQuotient (C - U * scoreExchange * Uᵀ) (B - U * Uᵀ) v - t =
      (h ⬝ᵥ (deletionScoreMatrix t *ᵥ h)) / (v ⬝ᵥ ((B - U * Uᵀ) *ᵥ v)) := by
  let t := generalizedRayleighQuotient C B v
  have ht : t * (v ⬝ᵥ (B *ᵥ v)) = v ⬝ᵥ (C *ᵥ v) := div_mul_cancel₀ _ hb
  have hu (z : Fin 2 → ℝ) : v ⬝ᵥ (U *ᵥ z) = (Uᵀ *ᵥ v) ⬝ᵥ z := by
    rw [← dotProduct_transpose_mulVec U z v, dotProduct_comm]
  apply (eq_div_iff hd).2
  change (_ / _ - t) * _ = _ ⬝ᵥ (deletionScoreMatrix t *ᵥ _)
  rw [sub_mul, div_mul_cancel₀ _ hd]
  simp only [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, hu, deletionScoreMatrix,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_sub, ht]
  ring

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

private theorem ridge_denominator_pos (A : Matrix I I ℝ)
    (ha : A.toBlocks₁₁.PosSemidef) (hb : A.toBlocks₂₂.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {v : I → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (ridgeMatrix A.toBlocks₁₁ A.toBlocks₂₂ x y *ᵥ v) := by
  have h := (posDef_and_inverse_norm_of_lower_bound _ (lt_min hx hy)
    (ridgeMatrix_lower_bound _ _ ha hb (min_le_left x y) (min_le_right x y))).1
  simpa only [star_trivial] using h.dotProduct_mulVec_pos hv

/-- The joint Gram matrix recomputed after omitting i, with the original divisor n. -/
noncomputable def leaveOneOutGram {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i : Fin n) :=
  retainedGram (Finset.univ.erase i) (fun j ↦ Z j.val) id

/-- Recomputing a covariance entry removes exactly the product contributed by row i. -/
theorem leaveOneOutGram_apply {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i : Fin n) (a b : κ) :
    leaveOneOutGram Z i a b = empiricalGram Z a b - (n : ℝ)⁻¹ * (Z i a * Z i b) := by
  change (n : ℝ)⁻¹ * (∑ j : ↥(Finset.univ.erase i), Z j.val a * Z j.val b) =
    (n : ℝ)⁻¹ * (∑ j, Z j a * Z j b) - _
  rw [Finset.sum_coe_sort (Finset.univ.erase i) (fun j ↦ Z j a * Z j b),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), mul_sub]

/-- Both matrices obtained from the retained observations agree with the rank-two updates. -/
theorem leaveOneOut_pencil_eq_sub (Z : Matrix (Fin n) I ℝ) (i : Fin n) (x y : ℝ) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    ridgeCrossMatrix S' = ridgeCrossMatrix S - U * scoreExchange * Uᵀ ∧
      ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y =
        ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - U * Uᵀ := by
  have hscale (a b : ℝ) : ((Real.sqrt n)⁻¹ * a) * ((Real.sqrt n)⁻¹ * b) =
      (n : ℝ)⁻¹ * (a*b) := by
    calc
      _ = (Real.sqrt n)⁻¹ ^ 2 * (a*b) := by ring
      _ = _ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hU (a : I) (k : Fin 2) :
      rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i a k =
        (Real.sqrt n)⁻¹ * scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr) k a := rfl
  constructor <;> ext (a|a) (b|b) <;>
    simp [ridgeCrossMatrix, ridgeMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
      hU, scoreMap, Matrix.mul_apply, Fin.sum_univ_two, scoreExchange, leaveOneOutGram_apply,
      hscale] <;> ring

/-- Appendix B.1, immediately before eq:deleted-roots. For every residual data matrix,
positive penalty pair and nonzero v, the difference is the score quadratic form over vᵀBᵢv. -/
theorem leaveOneOut_rayleighQuotient_sub (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : I → ℝ) (hv : v ≠ 0) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
    let t := generalizedRayleighQuotient (ridgeCrossMatrix S) B v
    let h := ofLp (rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i)
    generalizedRayleighQuotient (ridgeCrossMatrix S') B' v - t =
      (h ⬝ᵥ (deletionScoreMatrix t *ᵥ h)) / (v ⬝ᵥ (B' *ᵥ v)) := by
  let S := empiricalGram Z
  let S' := leaveOneOutGram Z i
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  have hfull := ridge_denominator_pos S (empiricalGram_posSemidef (Z.submatrix id Sum.inl))
    (empiricalGram_posSemidef (Z.submatrix id Sum.inr)) hx hy hv
  have hdel := ridge_denominator_pos S' (retainedGram_posSemidef _ (fun j ↦ Z j.val) Sum.inl)
    (retainedGram_posSemidef _ (fun j ↦ Z j.val) Sum.inr) hx hy hv
  obtain ⟨hC, hB⟩ := leaveOneOut_pencil_eq_sub Z i x y
  dsimp only
  rw [hC, hB]
  exact generalizedRayleighQuotient_sub_update _ _ U v hfull.ne' (hB ▸ hdel.ne')

/-- Every nonzero test direction has ridge Rayleigh quotient strictly between −1 and 1. -/
theorem ridgeRayleighQuotient_abs_lt_one (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : I → ℝ) (hv : v ≠ 0) :
    |generalizedRayleighQuotient (ridgeCrossMatrix S)
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) v| < 1 := by
  obtain ⟨hplus, hminus⟩ := ridgeMatrix_add_sub_cross_posDef S hS hx hy
  have hp := hplus.dotProduct_mulVec_pos hv
  have hm := hminus.dotProduct_mulVec_pos hv
  simp only [star_trivial, add_mulVec, dotProduct_add] at hp
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at hm
  have hb : 0 < v ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ v) := by
    linarith only [hp, hm]
  rw [generalizedRayleighQuotient, abs_div, abs_of_pos hb, div_lt_iff₀ hb, one_mul, abs_lt]
  constructor <;> linarith only [hp, hm]

private theorem abs_quadratic_le_opNorm (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → ℝ) :
    |h ⬝ᵥ (A *ᵥ h)| ≤ ‖A‖ * ‖toLp 2 h‖ ^ 2 := by
  refine abs_le.mpr ⟨?_, quadratic_le_opNorm A h⟩
  have hneg := quadratic_le_opNorm (-A) h
  simp only [neg_mulVec, dotProduct_neg, norm_neg] at hneg
  linarith only [hneg]

/-- The Euclidean operator norm of Eₜ is 1 + |t|, for every real t. -/
theorem deletionScoreMatrix_opNorm (t : ℝ) : ‖deletionScoreMatrix t‖ = 1 + |t| := by
  have hJ : scoreExchangeᴴ * scoreExchange = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [scoreExchange, Matrix.mul_apply, Fin.sum_univ_two]
  have hJsq := l2_opNorm_conjTranspose_mul_self scoreExchange
  rw [hJ, norm_one] at hJsq
  have hnorm : ‖scoreExchange‖ = 1 := by nlinarith [norm_nonneg scoreExchange]
  refine le_antisymm ?_ ?_
  · calc
      ‖deletionScoreMatrix t‖ ≤ ‖t • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖scoreExchange‖ :=
        norm_sub_le _ _
      _ = 1 + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one, hnorm, add_comm]
  · -- The directions (1,1) and (1,−1) are the two eigenvectors of the exchange matrix.
    have test (s : ℝ) :
        |t * (1 + s^2) - 2*s| ≤ ‖deletionScoreMatrix t‖ * (1 + s^2) := by
      let h : Fin 2 → ℝ := ![1, s]
      have hlen : h ⬝ᵥ h = 1 + s^2 := by simp [h, dotProduct, Fin.sum_univ_two, sq]
      have hswap : h ⬝ᵥ (scoreExchange *ᵥ h) = 2*s := by
        simp [h, scoreExchange, dotProduct, mulVec, Fin.sum_univ_two, two_mul]
      have htest := abs_quadratic_le_opNorm (deletionScoreMatrix t) h
      rw [← dot_self_eq_normSq, hlen] at htest
      convert htest using 2
      rw [deletionScoreMatrix, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, hlen, hswap]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      have h := (le_abs_self _).trans (test (-1))
      linarith only [h]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      have h := (neg_le_abs _).trans (test 1)
      linarith only [h]

/-- Deterministic pointwise bound used before eq:deleted-roots in Appendix B.1.
The score has the Euclidean norm, and the denominator uses the actual retained rows. -/
theorem leaveOneOut_abs_rayleighQuotient_sub_le (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : I → ℝ) (hv : v ≠ 0) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
    let h := rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i
    |generalizedRayleighQuotient (ridgeCrossMatrix S') B' v -
      generalizedRayleighQuotient (ridgeCrossMatrix S) B v| ≤ 2 * ‖h‖^2 / (v ⬝ᵥ (B' *ᵥ v)) := by
  let S := empiricalGram Z
  let S' := leaveOneOutGram Z i
  let t := generalizedRayleighQuotient (ridgeCrossMatrix S)
    (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) v
  let h := rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i
  have hd := ridge_denominator_pos S' (retainedGram_posSemidef _ (fun j ↦ Z j.val) Sum.inl)
    (retainedGram_posSemidef _ (fun j ↦ Z j.val) Sum.inr) hx hy hv
  have ht : |t| < 1 := ridgeRayleighQuotient_abs_lt_one S (empiricalGram_posSemidef Z) hx hy v hv
  have hE : ‖deletionScoreMatrix t‖ ≤ 2 := by rw [deletionScoreMatrix_opNorm]; linarith
  dsimp only
  rw [leaveOneOut_rayleighQuotient_sub Z i hx hy v hv, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (abs_quadratic_le_opNorm (deletionScoreMatrix t) (ofLp h)).trans
    (mul_le_mul_of_nonneg_right hE (sq_nonneg ‖h‖))

section Subspaces

/-- For v in the span of a B-orthonormal family, ‖Av‖² is at most vᵀBv
times the sum of the squared lengths of the basis images. -/
theorem score_normSq_le_on_orthonormal_span {d : Type*} [Fintype d] {j r : ℕ}
    (B : Matrix d d ℝ) (A : Matrix (Fin r) d ℝ) (w : Fin j → d → ℝ)
    (hw : ∀ k l, w k ⬝ᵥ (B *ᵥ w l) = if k = l then 1 else 0)
    (v : d → ℝ) (hv : v ∈ Submodule.span ℝ (Set.range w)) :
    ‖toLp 2 (A *ᵥ v)‖^2 ≤ (v ⬝ᵥ (B *ᵥ v)) * ∑ k, ‖toLp 2 (A *ᵥ w k)‖^2 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  let u := ∑ k, c k • w k
  let g (k : Fin j) := toLp 2 (A *ᵥ w k)
  have hlen : u ⬝ᵥ (B *ᵥ u) = ∑ k, (c k)^2 := by
    simp [u, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, hw, mul_ite, sq]
  have htri : ‖toLp 2 (A *ᵥ u)‖ ≤ ∑ k, |c k| * ‖g k‖ := by
    calc
      _ = ‖∑ k, c k • g k‖ := by simp only [u, g, mulVec_sum, mulVec_smul, toLp_sum, toLp_smul]
      _ ≤ ∑ k, ‖c k • g k‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
  change ‖toLp 2 (A *ᵥ u)‖^2 ≤ (u ⬝ᵥ (B *ᵥ u)) * ∑ k, ‖g k‖^2
  rw [hlen]
  calc
    _ ≤ (∑ k, |c k| * ‖g k‖)^2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans htri)).2 htri
    _ ≤ _ := by
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ |c k|) (fun k ↦ ‖g k‖)

/-- Removing row i subtracts exactly its squared score from the ridge denominator. -/
theorem leaveOneOut_denominator_eq_sub_score (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (v : I → ℝ) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
    v ⬝ᵥ (B' *ᵥ v) = v ⬝ᵥ (B *ᵥ v) -
      ‖rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i‖^2 := by
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  dsimp only
  rw [(leaveOneOut_pencil_eq_sub Z i x y).2, sub_mulVec, dotProduct_sub, ← mulVec_mulVec]
  congr 1
  rw [← dotProduct_transpose_mulVec U (Uᵀ *ᵥ v) v]
  exact dot_self_eq_normSq (Uᵀ *ᵥ v)

/-- Uniform bound on a full-sample subspace. The same δ works for every
nonzero vector in the span, with no normalization or eigenvector hypothesis on v. -/
theorem leaveOneOut_rayleigh_on_full_span {j : ℕ} (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : Fin j → I → ℝ) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
    let score := fun u ↦ rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) u i
    let δ := ∑ k, ‖score (w k)‖^2
    (∀ k l, w k ⬝ᵥ (B *ᵥ w l) = if k = l then 1 else 0) →
    δ < 1 → ∀ v ∈ Submodule.span ℝ (Set.range w), v ≠ 0 →
      |generalizedRayleighQuotient (ridgeCrossMatrix S') B' v -
        generalizedRayleighQuotient (ridgeCrossMatrix S) B v| ≤ 2*δ/(1-δ) := by
  intro S S' B B' score δ hw hδ v hspan hv
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  let b := v ⬝ᵥ (B *ᵥ v)
  have hb : 0 < b := ridge_denominator_pos S
    (empiricalGram_posSemidef (Z.submatrix id Sum.inl))
    (empiricalGram_posSemidef (Z.submatrix id Sum.inr)) hx hy hv
  have hs : ‖score v‖^2 ≤ b * δ := score_normSq_le_on_orthonormal_span B Uᵀ w hw v hspan
  have hdel : v ⬝ᵥ (B' *ᵥ v) = b - ‖score v‖^2 := leaveOneOut_denominator_eq_sub_score Z i v
  have hd : b * (1-δ) ≤ v ⬝ᵥ (B' *ᵥ v) := by
    rw [hdel, mul_sub, mul_one]
    exact sub_le_sub_left hs b
  refine (leaveOneOut_abs_rayleighQuotient_sub_le Z i hx hy v hv).trans ?_
  calc
    _ ≤ 2*(b*δ)/(b*(1-δ)) := div_le_div₀ (mul_nonneg zero_le_two ((sq_nonneg _).trans hs))
      (mul_le_mul_of_nonneg_left hs zero_le_two) (mul_pos hb (sub_pos.mpr hδ)) hd
    _ = 2*δ/(1-δ) := by
      rw [mul_comm b δ, ← mul_assoc, mul_comm b (1-δ), mul_div_mul_right _ _ hb.ne']

/-- Uniform bound on a deleted-sample subspace. Its basis is orthonormal for Bᵢ,
so the normalization cancels directly, for any value of the sum of squared scores. -/
theorem leaveOneOut_rayleigh_on_deleted_span {j : ℕ} (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : Fin j → I → ℝ) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
    let score := fun u ↦ rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) u i
    let δ := ∑ k, ‖score (w k)‖^2
    (∀ k l, w k ⬝ᵥ (B' *ᵥ w l) = if k = l then 1 else 0) →
    ∀ v ∈ Submodule.span ℝ (Set.range w), v ≠ 0 →
      |generalizedRayleighQuotient (ridgeCrossMatrix S') B' v -
        generalizedRayleighQuotient (ridgeCrossMatrix S) B v| ≤ 2*δ := by
  intro S S' B B' score δ hw v hspan hv
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
  let b := v ⬝ᵥ (B' *ᵥ v)
  have hb : 0 < b := ridge_denominator_pos S'
    (retainedGram_posSemidef _ (fun k ↦ Z k.val) Sum.inl)
    (retainedGram_posSemidef _ (fun k ↦ Z k.val) Sum.inr) hx hy hv
  have hs : ‖score v‖^2 ≤ b * δ := score_normSq_le_on_orthonormal_span B' Uᵀ w hw v hspan
  refine (leaveOneOut_abs_rayleighQuotient_sub_le Z i hx hy v hv).trans ((div_le_iff₀ hb).2 ?_)
  change 2 * ‖score v‖^2 ≤ 2*δ*b
  rw [mul_assoc, mul_comm δ b]
  exact mul_le_mul_of_nonneg_left hs zero_le_two

end Subspaces

end Papers.arxiv_2612_50207
