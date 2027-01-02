/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLinearForm
public import Papers.arxiv_2612_50207.RowScores
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Gaussian scores for a fixed direction fitted after deletion

The retained covariance uses the original divisor n. Ridge normalization controls
the sum of the two squared block lengths. Applying a scalar tail at each block's
own length gives a bound for the Euclidean norm of the pair, even for dependent views.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

variable {p q n : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ J

/-- Covariance on the retained rows and selected columns, with the full divisor n. -/
noncomputable def retainedGram {I K : Type*} (s : Finset (Fin n)) (z : s → I → ℝ)
    (f : K → I) : Matrix K K ℝ :=
  let Z : Matrix s K ℝ := Matrix.of fun i k ↦ z i (f k)
  (n : ℝ)⁻¹ • (Zᵀ * Z)

theorem retainedGram_posSemidef {I K : Type*} (s : Finset (Fin n)) (z : s → I → ℝ) (f : K → I) :
    (retainedGram s z f).PosSemidef := by
  let Z : Matrix s K ℝ := Matrix.of fun i k ↦ z i (f k)
  have h := posSemidef_conjTranspose_mul_self Z
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (by positivity : 0 ≤ (n : ℝ)⁻¹)

/-- The deleted pencil's normalization matrix, computed only from the retained observations. -/
noncomputable def retainedRidgeMatrix (s : Finset (Fin n)) (z : s → E) (x y : ℝ) :=
  ridgeMatrix (retainedGram s (fun i ↦ ofLp (z i)) Sum.inl)
    (retainedGram s (fun i ↦ ofLp (z i)) Sum.inr) x y

/-- The scaled pair of held-out scores for direction w and residual observation r. -/
noncomputable def omittedScore (n : ℕ) (w : J → ℝ) (r : E) : EuclideanSpace ℝ (Fin 2) :=
  (√n)⁻¹ • toLp 2 (scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr) *ᵥ ofLp r)

/-- With the same rows and direction this is exactly the manuscript's Uᵢᵀw. -/
theorem omittedScore_eq_rowScore (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (w : J → ℝ) (i : Fin n) :
    omittedScore n w (toLp 2 (Sum.elim (X i) (Y i))) = rowScore X Y w i := by
  rw [rowScore_eq]
  ext k
  fin_cases k <;> simp [omittedScore, scoreMap, mulVec, dotProduct_block, dotProduct_comm]

/-- Only the sum normalization wᵀB₋w = 1 is needed, including when one block is zero. -/
theorem retained_direction_normSq_bound (s : Finset (Fin n)) (z : s → E) (w : J → ℝ)
    {ℓ x y : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hw : w ⬝ᵥ (retainedRidgeMatrix s z x y *ᵥ w) = 1) : ℓ * ‖toLp 2 w‖^2 ≤ 1 := by
  have hlo : ℓ • 1 ≤ retainedRidgeMatrix s z x y := ridgeMatrix_lower_bound _ _
    (retainedGram_posSemidef _ _ _) (retainedGram_posSemidef _ _ _) hx hy
  have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg w
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq, hw, sub_nonneg] using h

private theorem projection_abs_tail {I : Type*} [Fintype I] [DecidableEq I] (S : Matrix I I ℝ)
    (hS : S.PosSemidef) (u : EuclideanSpace ℝ I) {σ t : ℝ} (hσ : 0 < σ)
    (hM : ‖S‖ ≤ σ^2) (ht : 0 ≤ t) :
    (multivariateGaussian 0 S).real {r | σ * t * ‖u‖ < |⟪u,r⟫|} ≤ 2*exp (-t^2/2) := by
  let μ := multivariateGaussian 0 S
  by_cases hzero : u = 0
  · subst u
    simp [exp_nonneg]
  let d := σ*‖u‖
  have hd : 0 < d := mul_pos hσ (norm_pos_iff.mpr hzero)
  let X (r : EuclideanSpace ℝ I) := ⟪u,r⟫
  have h := gaussian_projection_mgf (P := μ) hS HasLaw.id u
  have hmg : HasSubgaussianMGF X (d.toNNReal^2) μ := by
    refine ⟨h.integrable_exp_mul, fun s ↦ (h.mgf_le s).trans ?_⟩
    apply exp_le_exp.mpr
    simp only [NNReal.coe_pow, Real.coe_toNNReal _ hd.le, NNReal.coe_mul, coe_nnNorm]
    dsimp only [d]
    rw [mul_pow]
    gcongr
  have hp := hmg.measure_ge_le (mul_nonneg hd.le ht)
  have hm := hmg.neg.measure_ge_le (mul_nonneg hd.le ht)
  have he : -(d*t)^2 / (2 * ((d.toNNReal^2 : ℝ≥0) : ℝ)) = -t^2/2 := by
    rw [NNReal.coe_pow, Real.coe_toNNReal _ hd.le]
    field_simp [hd.ne']
  rw [he] at hp hm
  have hsub : {r | σ*t*‖u‖ < |⟪u,r⟫|} ⊆ {r | d*t ≤ X r} ∪ {r | d*t ≤ -X r} := by
    intro r hr
    change σ*t*‖u‖ < |X r| at hr
    rw [show σ*t*‖u‖ = d*t by dsimp [d]; ring, lt_abs] at hr
    change d*t ≤ X r ∨ d*t ≤ -X r
    exact hr.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr (by linarith))
  exact ((measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hp hm).trans_eq (by ring))

/-- Fixed-direction Gaussian tail for the Euclidean norm of the omitted score. -/
theorem omittedScore_fixed_tail (S : Matrix J J ℝ) (hS : S.PosSemidef) (w : J → ℝ)
    {σ ℓ t : ℝ} (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hℓ : 0 < ℓ) (ht : 0 ≤ t)
    (hw : ℓ * ‖toLp 2 w‖^2 ≤ 1) :
    (multivariateGaussian 0 S).real {r | (σ/√ℓ)*t/√n < ‖omittedScore n w r‖}
      ≤ 4*exp (-t^2/2) := by
  let A := scoreMap (w ∘ Sum.inl) (w ∘ Sum.inr)
  let u (k : Fin 2) := toLp 2 (A k)
  let bad (k : Fin 2) := {r : E | σ*t*‖u k‖ < |⟪u k,r⟫|}
  have hsum : ‖u 0‖^2 + ‖u 1‖^2 = ‖toLp 2 w‖^2 := by
    simp only [u, ← dot_self_eq_normSq, A, scoreMap, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct_block]
    simp
  have hsub : {r | (σ/√ℓ)*t/√n < ‖omittedScore n w r‖} ⊆ bad 0 ∪ bad 1 := by
    intro r hr
    by_contra hbad
    have ha (k : Fin 2) : |⟪u k,r⟫| ≤ σ*t*‖u k‖ := by
      fin_cases k
      · exact le_of_not_gt fun h ↦ hbad (Or.inl h)
      · exact le_of_not_gt fun h ↦ hbad (Or.inr h)
    have hcoord (k : Fin 2) : (A *ᵥ ofLp r) k = ⟪u k,r⟫ := by
      simp [mulVec, dotProduct, u, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hvec : ‖toLp 2 (A *ᵥ ofLp r)‖^2 ≤ (σ*t)^2 * ‖toLp 2 w‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← hsum]
      have hsq k := sq_le_sq₀ (abs_nonneg ⟪u k,r⟫) (mul_nonneg (mul_nonneg hσ.le ht) (norm_nonneg (u k)))
      have h₀ := (hsq 0).2 (ha 0)
      have h₁ := (hsq 1).2 (ha 1)
      simp only [sq_abs, mul_pow] at h₀ h₁
      change ((A *ᵥ ofLp r) 0)^2 + ((A *ᵥ ofLp r) 1)^2 ≤ _
      rw [hcoord, hcoord, mul_add]
      simpa only [mul_pow] using add_le_add h₀ h₁
    have hlen : ‖toLp 2 w‖ ≤ 1/√ℓ := by
      rw [le_div_iff₀ (sqrt_pos.mpr hℓ)]
      apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (sqrt_nonneg _)) zero_le_one).mp
      simpa only [mul_pow, sq_sqrt hℓ.le, one_pow, mul_comm] using hw
    have hnorm := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hσ.le ht)
      (norm_nonneg (toLp 2 w)))).mp (by simpa only [mul_pow] using hvec)
    have hfin : ‖toLp 2 (A *ᵥ ofLp r)‖ ≤ (σ/√ℓ)*t := by
      exact (hnorm.trans (mul_le_mul_of_nonneg_left hlen (mul_nonneg hσ.le ht))).trans_eq (by ring)
    change (σ/√ℓ)*t/√n < ‖omittedScore n w r‖ at hr
    apply (not_lt_of_ge ?_) hr
    simpa [omittedScore, A, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul] using
      mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr (sqrt_nonneg (n:ℝ)))
  have h₀ := projection_abs_tail S hS (u 0) hσ hM ht
  have h₁ := projection_abs_tail S hS (u 1) hσ hM ht
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add h₀ h₁).trans_eq (by ring))

end Papers.arxiv_2612_50207
