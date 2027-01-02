/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedGap
public import Papers.arxiv_2612_50207.ScoreCovarianceNorm
import Mathlib.Tactic

/-! # Trial directions for the leading ridge root (Appendix B) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I

theorem form_le_top {C B : Matrix I I ℝ} (F : OrderedPencilBasis C B)
    (dim : 2 ≤ N) (v : I → ℝ) :
    v ⬝ᵥ (C *ᵥ v) ≤ F.root ((0 : Fin 2).castLE dim) * (v ⬝ᵥ (B *ᵥ v)) := by
  classical
  let c := F.basis.repr v
  let w := ∑ j, c j • F.basis j
  have hw : w = v := F.basis.sum_repr v
  rw [← hw]
  have hB : w ⬝ᵥ (B *ᵥ w) = ∑ j, (c j)^2 := by
    simp [w, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, F.orth, mul_ite, sq]
  have hC : w ⬝ᵥ (C *ᵥ w) = ∑ j, F.root j * (c j)^2 := by
    simp [w, mulVec_sum, mulVec_smul, F.eigen, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, F.orth, sq, mul_comm, mul_left_comm]
  rw [hB, hC, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (F.decreasing (show (0 : Fin 2).castLE dim ≤ j from Nat.zero_le _)) (sq_nonneg _)

theorem ridge_trial_form {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → ℝ) (x : ℝ) :
    a ⬝ᵥ ((A + x • 1) *ᵥ a) = a ⬝ᵥ (A *ᵥ a) + x * ‖toLp 2 a‖^2 := by
  simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dot_self_eq_normSq]

/-- The absolute sample ridge objective at any nonzero trial pair is bounded by
the largest signed root of the joint pencil. -/
theorem trialObjective_le_leadingRidgeRoot (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b)| /
      (Real.sqrt (a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) + x * ‖toLp 2 a‖^2) *
       Real.sqrt (b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) + y * ‖toLp 2 b‖^2)) ≤
      selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S := by
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  let A := a ⬝ᵥ ((S.toBlocks₁₁ + x • 1) *ᵥ a)
  let B := b ⬝ᵥ ((S.toBlocks₂₂ + y • 1) *ᵥ b)
  have pA : 0 < A := by
    simpa [A, ridgeMatrix, fromBlocks_mulVec] using F.metric_pos.dotProduct_mulVec_pos
      (show Sum.elim a (0 : Fin q → ℝ) ≠ 0 from fun h ↦ ha (funext fun i ↦ congrFun h (.inl i)))
  have pB : 0 < B := by
    simpa [B, ridgeMatrix, fromBlocks_mulVec] using F.metric_pos.dotProduct_mulVec_pos
      (show Sum.elim (0 : Fin p → ℝ) b ≠ 0 from fun h ↦ hb (funext fun i ↦ congrFun h (.inr i)))
  let u := Real.sqrt A
  let v := Real.sqrt B
  have hu : 0 < u := Real.sqrt_pos.2 pA
  have hv : 0 < v := Real.sqrt_pos.2 pB
  have hu2 : u^2 = A := Real.sq_sqrt pA.le
  have hv2 : v^2 = B := Real.sq_sqrt pB.le
  let d := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S
  let c := a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b)
  have ht : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.isHermitian.apply (.inr i) (.inl j)).symm
  have hf (r s : ℝ) : 2*r*s*c ≤ d*(r^2*A + s^2*B) := by
    have h := form_le_top F dim (Sum.elim (r • a) (s • b))
    rw [hr] at h
    simp [ridgeMatrix, ridgeCrossMatrix, fromBlocks_mulVec, mulVec_smul, dotProduct_smul,
      smul_dotProduct, ht, dotProduct_transpose_mulVec] at h
    dsimp only [A, B, c, d]
    linarith only [h]
  rw [← ridge_trial_form, ← ridge_trial_form]
  change |c| / (u*v) ≤ d
  rw [div_le_iff₀ (mul_pos hu hv)]
  apply abs_le.mpr
  have hp : 0 < 2*u*v := by positivity
  constructor
  · have h := hf (-v) u
    rw [← hu2, ← hv2] at h
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [h]
  · have h := hf v u
    rw [← hu2, ← hv2] at h
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [h]

/-- Replacing both penalties by their upper bounds gives a single sample lower
bound valid simultaneously at every positive penalty pair in the rectangle. -/
theorem cappedTrialObjective_le_leadingRidgeRoot (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y cx cy : ℝ} (hx : 0 < x) (hy : 0 < y) (hcx : x ≤ cx) (hcy : y ≤ cy)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b)| /
      (Real.sqrt (a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) + cx * ‖toLp 2 a‖^2) *
       Real.sqrt (b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) + cy * ‖toLp 2 b‖^2)) ≤
      selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S := by
  refine le_trans ?_ (trialObjective_le_leadingRidgeRoot S hS dim hx hy ha hb)
  apply div_le_div_of_nonneg_left (abs_nonneg _)
  · have h₁ : 0 ≤ a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) := by
      simpa only [star_trivial] using (show S.toBlocks₁₁.PosSemidef from hS.submatrix Sum.inl).dotProduct_mulVec_nonneg a
    have h₂ : 0 ≤ b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) := by
      simpa only [star_trivial] using (show S.toBlocks₂₂.PosSemidef from hS.submatrix Sum.inr).dotProduct_mulVec_nonneg b
    have pa : 0 < ‖toLp 2 a‖ := norm_pos_iff.mpr (by simpa using ha)
    have pb : 0 < ‖toLp 2 b‖ := norm_pos_iff.mpr (by simpa using hb)
    positivity
  · gcongr

end Papers.arxiv_2612_50207
