/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BlockNormalization
public import Papers.arxiv_2612_50207.RankOneProjector
import Mathlib.Tactic

/-! # Recovering coefficient directions from their outer products -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem outer_sum_diff_bound (u v : d → ℝ) :
    ‖toLp 2 (u - v)‖ * ‖toLp 2 (u + v)‖ ≤ 2 * ‖vecMulVec u u - vecMulVec v v‖ := by
  let b := u + v
  let z := u - v
  let A := vecMulVec u u - vecMulVec v v
  have hAb : (2 : ℝ) • (A *ᵥ b) = (b ⬝ᵥ b) • z + (z ⬝ᵥ b) • b := by
    change (2 : ℝ) • ((unitVectorProjector u - unitVectorProjector v) *ᵥ b) = _
    rw [sub_mulVec, unitVectorProjector_mulVec, unitVectorProjector_mulVec]
    simp only [b, z, add_dotProduct, sub_dotProduct, dotProduct_add]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hsq : ‖toLp 2 ((2 : ℝ) • (A *ᵥ b))‖ ^ 2 =
      (b ⬝ᵥ b)^2 * (z ⬝ᵥ z) + 3 * (b ⬝ᵥ b) * (z ⬝ᵥ b)^2 := by
    rw [hAb, ← dot_self_eq_normSq]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm b z]
    ring
  have hn : ‖toLp 2 z‖ * ‖toLp 2 b‖ ^ 2 ≤ ‖toLp 2 ((2 : ℝ) • (A *ᵥ b))‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [hsq, dot_self_eq_normSq, dot_self_eq_normSq, mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg ‖toLp 2 b‖) (sq_nonneg (z ⬝ᵥ b))]
  have hop : ‖toLp 2 (A *ᵥ b)‖ ≤ ‖A‖ * ‖toLp 2 b‖ := A.l2_opNorm_mulVec (toLp 2 b)
  rw [toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  by_cases hb : ‖toLp 2 b‖ = 0
  · change _ * ‖toLp 2 b‖ ≤ _
    rw [hb, mul_zero]
    positivity
  · have hb' := lt_of_le_of_ne (norm_nonneg (toLp 2 b)) (Ne.symm hb)
    apply le_of_mul_le_mul_right _ hb'
    change ‖toLp 2 z‖ * ‖toLp 2 b‖ * ‖toLp 2 b‖ ≤ 2 * ‖A‖ * ‖toLp 2 b‖
    nlinarith only [hn, hop]

/-- A positive lower bound on the reference length converts an outer-product error into
a Euclidean error up to sign. Only the reference vector needs a lower bound. -/
theorem sign_distance_le_of_outer_bound (v w : d → ℝ) {m δ : ℝ}
    (hm : 0 < m) (hw : m ≤ ‖toLp 2 w‖) (houter : ‖vecMulVec w w - vecMulVec v v‖ ≤ δ) :
    min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤ (2/m)*δ := by
  let a := ‖toLp 2 (v-w)‖
  let b := ‖toLp 2 (v+w)‖
  have hp : a*b ≤ 2*δ := by
    have h := outer_sum_diff_bound v w
    rw [norm_sub_rev (vecMulVec v v)] at h
    exact h.trans (mul_le_mul_of_nonneg_left houter (by norm_num))
  have he : (2 : ℝ) • w = (v+w)-(v-w) := by ext i; simp; ring
  have hab : m ≤ max a b := by
    have h := norm_sub_le (toLp 2 (v+w)) (toLp 2 (v-w))
    change ‖toLp 2 ((v+w)-(v-w))‖ ≤ b+a at h
    rw [← he, toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [hw, h, le_max_left a b, le_max_right a b]
  have hmin : 0 ≤ min a b := le_min (norm_nonneg _) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hab hmin
  rw [min_mul_max] at hmul
  calc
    _ ≤ (2*δ)/m := (le_div_iff₀ hm).2 (hmul.trans hp)
    _ = _ := by ring

/-- A single choice of sign controls both block-normalized directions whenever the
outer-product error is small relative to the two reference block lengths. -/
theorem commonSignDirectionsWithin_of_outer_bound {p q : ℕ} (v w : Fin p ⊕ Fin q → ℝ)
    {m δ : ℝ} (hm : 0 < m) (hsmall : (2/m)*δ < m)
    (hL : m ≤ ‖toLp 2 (w ∘ Sum.inl)‖) (hR : m ≤ ‖toLp 2 (w ∘ Sum.inr)‖)
    (houter : ‖vecMulVec w w - vecMulVec v v‖ ≤ δ) :
    commonSignDirectionsWithin v w ((2/m)*δ) ((2/m)*((2/m)*δ)) := by
  have hw : ‖toLp 2 (w ∘ Sum.inl)‖ ≤ ‖toLp 2 w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← dot_self_eq_normSq, ← dot_self_eq_normSq, dotProduct_block w w]
    apply le_add_of_nonneg_right
    rw [dot_self_eq_normSq]
    exact sq_nonneg _
  exact commonSignDirectionsWithin_of_distance v w hm hsmall hL hR
    (sign_distance_le_of_outer_bound v w hm (hL.trans hw) houter)

end Papers.arxiv_2612_50207
