/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeNormalization
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! # Rank-one orthogonal projectors in Euclidean space -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d]

/-- For a unit vector u, the outer product uuᵀ projects onto its span. -/
def unitVectorProjector (u : d → ℝ) : Matrix d d ℝ := vecMulVec u u

theorem unitVectorProjector_mulVec (u w : d → ℝ) :
    unitVectorProjector u *ᵥ w = (u ⬝ᵥ w) • u := by
  rw [unitVectorProjector, vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

omit [Fintype d] in
theorem unitVectorProjector_isHermitian (u : d → ℝ) : (unitVectorProjector u).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, unitVectorProjector, transpose_vecMulVec]

theorem unitVectorProjector_mul_self (u : d → ℝ) (hu : u ⬝ᵥ u = 1) :
    unitVectorProjector u * unitVectorProjector u = unitVectorProjector u := by
  simp [unitVectorProjector, vecMulVec_mul_vecMulVec, hu]

omit [Fintype d] in
/-- Changing the sign of the vector preserves the projector. -/
theorem unitVectorProjector_neg (u : d → ℝ) : unitVectorProjector (-u) = unitVectorProjector u := by
  ext i j
  simp [unitVectorProjector]

/-- A difference of two outer products factors through a two-dimensional space. -/
theorem rank_unitVectorProjector_sub_le_two (u v : d → ℝ) :
    (unitVectorProjector u - unitVectorProjector v).rank ≤ 2 := by
  let A : Matrix d (Fin 2) ℝ := fun i ↦ ![u i, v i]
  let B : Matrix (Fin 2) d ℝ := ![u, -v]
  have h : unitVectorProjector u - unitVectorProjector v = A * B := by
    ext i j
    change u i * u j - v i * v j = ∑ k : Fin 2, A i k * B k j
    simp [A, B, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h]
  exact (rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

private theorem projector_sandwich (u v : d → ℝ) :
    unitVectorProjector u * unitVectorProjector v * unitVectorProjector u =
      (u ⬝ᵥ v)^2 • unitVectorProjector u := by
  simp only [unitVectorProjector, vecMulVec_mul_vecMulVec, vecMulVec_smul, Matrix.smul_mul,
    dotProduct_comm v u, smul_smul, sq]

private theorem norm_sq_perpendicular (u v : d → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ‖toLp 2 (v - (u ⬝ᵥ v) • u)‖^2 = 1 - (u ⬝ᵥ v)^2 := by
  rw [← dot_self_eq_normSq]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hu, hv, dotProduct_comm v u]
  ring

variable [DecidableEq d]

/-- The norm of the projector difference is bounded by the length of the component
of v perpendicular to u. The cubic identity for the difference yields constant one. -/
theorem unitVectorProjector_sub_opNorm_le (u v : d → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ‖unitVectorProjector u - unitVectorProjector v‖ ≤ ‖toLp 2 (v - (u ⬝ᵥ v) • u)‖ := by
  classical
  let P := unitVectorProjector u
  let Q := unitVectorProjector v
  let T := P-Q
  let c := u ⬝ᵥ v
  let s := ‖toLp 2 (v-c • u)‖
  have hP : P*P = P := unitVectorProjector_mul_self u hu
  have hQ : Q*Q = Q := unitVectorProjector_mul_self v hv
  have hpq : P*Q*P = c^2 • P := projector_sandwich u v
  have hqp : Q*P*Q = c^2 • Q := by simpa [c, dotProduct_comm v u] using projector_sandwich v u
  have hsq : s^2 = 1-c^2 := norm_sq_perpendicular u v hu hv
  have hcube : T*T*T = s^2 • T := by
    have h₁ : P*Q*Q = P*Q := by rw [Matrix.mul_assoc, hQ]
    have h₂ : Q*P*P = Q*P := by rw [Matrix.mul_assoc, hP]
    simp only [T, Matrix.sub_mul, Matrix.mul_sub, hP, hQ, h₁, h₂, hpq, hqp, hsq, sub_smul,
      smul_sub, one_smul]
    abel
  have hs : T.IsHermitian :=
    (unitVectorProjector_isHermitian u).sub (unitVectorProjector_isHermitian v)
  have hs₂ : (T*T).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hs.eq]
  have hnorm (A : Matrix d d ℝ) (hA : A.IsHermitian) : ‖A*A‖ = ‖A‖*‖A‖ := by
    simpa only [hA.eq] using l2_opNorm_conjTranspose_mul_self A
  have hfour : (T*T)*(T*T) = s^2 • (T*T) := by
    rw [← Matrix.mul_assoc (T*T) T T, hcube, Matrix.smul_mul]
  have hscalar := congrArg norm hfour
  rw [hnorm _ hs₂, norm_smul, Real.norm_of_nonneg (sq_nonneg s), hnorm _ hs] at hscalar
  change ‖T‖ ≤ s
  by_cases hz : ‖T‖ = 0
  · exact hz ▸ norm_nonneg _
  · have hp : 0 < ‖T‖*‖T‖ := mul_pos (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hz))
        (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hz))
    have h := mul_right_cancel₀ hp.ne' hscalar
    exact (sq_le_sq₀ (norm_nonneg T) (norm_nonneg _)).mp (by simpa only [sq] using h.le)

/-- The length of the perpendicular component is exactly the operator-norm change:
applying the difference of the projectors to the unit vector v attains the norm. -/
theorem unitVectorProjector_sub_opNorm_eq (u v : d → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ‖unitVectorProjector u - unitVectorProjector v‖ = ‖toLp 2 (v - (u ⬝ᵥ v) • u)‖ := by
  apply le_antisymm (unitVectorProjector_sub_opNorm_le u v hu hv)
  have hn : ‖toLp 2 v‖ = 1 := by
    have h := (dot_self_eq_normSq v).symm.trans hv
    nlinarith [norm_nonneg (toLp 2 v)]
  have hzero : (unitVectorProjector u - unitVectorProjector v) *ᵥ v =
      -(v - (u ⬝ᵥ v) • u) := by
    rw [sub_mulVec, unitVectorProjector_mulVec, unitVectorProjector_mulVec, hv, one_smul, neg_sub]
  have h : ‖toLp 2 ((unitVectorProjector u - unitVectorProjector v) *ᵥ v)‖ ≤
      ‖unitVectorProjector u - unitVectorProjector v‖ * ‖toLp 2 v‖ :=
    (unitVectorProjector u - unitVectorProjector v).l2_opNorm_mulVec (toLp 2 v)
  simpa only [hzero, toLp_neg, norm_neg, hn, mul_one] using h

end Papers.arxiv_2612_50207
