/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreCovarianceNorm
import Mathlib.Tactic

/-! # Deterministic perturbation of pooled score moments -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- The sum of the outer products of the scores. The scores already contain the
factor 1/√n from the row deletion matrix. -/
noncomputable def pooledScoreMoment {n : ℕ} (h : Fin n → E) : M :=
  ∑ i, vecMulVec (ofLp (h i)) (ofLp (h i))

/-- The trace of the pooled moment is the total squared score norm. -/
theorem trace_pooledScoreMoment {n : ℕ} (h : Fin n → E) :
    (pooledScoreMoment h).trace = ∑ i, ‖h i‖^2 := by
  simp only [pooledScoreMoment, Matrix.trace_sum, trace_vecMulVec, dot_self_eq_normSq]

private theorem norm_score_outer (u v : E) :
    ‖vecMulVec (ofLp u) (ofLp v)‖ = ‖u‖ * ‖v‖ := by
  have h : toEuclideanLin (vecMulVec (ofLp u) (ofLp v)) =
      (InnerProductSpace.rankOne ℝ u v).toLinearMap := by
    have hs := InnerProductSpace.symm_toEuclideanLin_rankOne u v
    simpa only [star_trivial, LinearEquiv.apply_symm_apply] using
      (congrArg (toEuclideanLin (𝕜 := ℝ)) hs).symm
  rw [l2_opNorm_def]
  change ‖LinearMap.toContinuousLinearMap (toEuclideanLin (vecMulVec (ofLp u) (ofLp v)))‖ = _
  rw [h]
  exact InnerProductSpace.norm_rankOne u v

/-- A common linear transformation acts on the pooled moment by matrix congruence. -/
theorem pooledScoreMoment_mulVec {n : ℕ} (h : Fin n → E) (A : M) :
    pooledScoreMoment (fun i ↦ toLp 2 (A *ᵥ ofLp (h i))) = A * pooledScoreMoment h * Aᵀ := by
  simp only [pooledScoreMoment, Matrix.mul_sum, Matrix.sum_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

private theorem score_outer_sub_bound (u v : E) :
    ‖vecMulVec (ofLp u) (ofLp u) - vecMulVec (ofLp v) (ofLp v)‖ ≤
      ‖u-v‖ * (‖u‖+‖v‖) := by
  have h : vecMulVec (ofLp u) (ofLp u) - vecMulVec (ofLp v) (ofLp v) =
      vecMulVec (ofLp (u-v)) (ofLp u) + vecMulVec (ofLp v) (ofLp (u-v)) := by
    ext i j
    change u i * u j - v i * v j = (u i-v i) * u j + v i * (u j-v j)
    ring
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [norm_score_outer, norm_score_outer]; ring)

/-- Pooled score and matrix errors under a uniform relative row error and a bound
on the total squared score norm. The estimates are independent of the number of rows. -/
theorem pooledScore_error_bounds {n : ℕ} (h q : Fin n → E) (A : M) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hA : ‖A‖ ≤ B)
    (herr : ∀ i, ‖q i - toLp 2 (A *ᵥ ofLp (h i))‖ ≤ ε*‖h i‖)
    (henergy : ∑ i, ‖h i‖^2 ≤ 1) :
    (∑ i, ‖q i - toLp 2 (A *ᵥ ofLp (h i))‖^2) ≤ ε^2 ∧
      ‖pooledScoreMoment q - A * pooledScoreMoment h * Aᵀ‖ ≤ ε*(2*B+ε) := by
  let v := fun i ↦ toLp 2 (A *ᵥ ofLp (h i))
  have hv (i : Fin n) : ‖v i‖ ≤ B*‖h i‖ := (A.l2_opNorm_mulVec (h i)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hs (i : Fin n) : ‖q i‖ + ‖v i‖ ≤ (2*B+ε)*‖h i‖ := by
    have ht := norm_add_le (q i-v i) (v i)
    rw [sub_add_cancel] at ht
    have he : ‖q i-v i‖ ≤ ε*‖h i‖ := herr i
    nlinarith only [ht,he,hv i]
  have total {c : ℝ} (hc : 0 ≤ c) : (∑ i, c*‖h i‖^2) ≤ c := by
    rw [← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left henergy hc
  constructor
  · apply le_trans _ (total (sq_nonneg ε))
    exact Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (herr i) 2).trans_eq
      (mul_pow _ _ _)
  · rw [← pooledScoreMoment_mulVec]
    change ‖(∑ i, vecMulVec (ofLp (q i)) (ofLp (q i))) -
      ∑ i, vecMulVec (ofLp (v i)) (ofLp (v i))‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (total (by positivity : 0 ≤ ε*(2*B+ε)))
    apply Finset.sum_le_sum
    intro i _
    apply (score_outer_sub_bound (q i) (v i)).trans
    exact (mul_le_mul (herr i) (hs i) (by positivity) (by positivity)).trans_eq (by ring)

end Papers.arxiv_2612_50207
