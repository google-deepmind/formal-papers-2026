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

public import Papers.arxiv_2612_42617.EllipsoidDeviation

/-! # Recombining covariance errors across spectral blocks

Cauchy–Schwarz on the block norms charges the sum of block variances and the
trace. The number of blocks does not enter the operator norm bound.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {k p : ℕ}

/-- The tensor of coefficients needed in the block estimates is the sum of
three rank-one arrays. -/
private theorem block_sum_factor (a h r : Fin k → ℝ) :
    (∑ i, ∑ j, (r i + r j + r i * r j) * (h i * a i) * (h j * a j)) =
    2 * (∑ i, h i * a i) * (∑ i, (h i * r i) * a i) +
      (∑ i, (h i * r i) * a i) ^ 2 := by
  have he (i j : Fin k) : (r i + r j + r i * r j) * (h i * a i) * (h j * a j) =
      ((h i * r i) * a i) * (h j * a j) + (h i * a i) * ((h j * r j) * a j) +
        ((h i * r i) * a i) * ((h j * r j) * a j) := by ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem block_cauchy (h a : Fin k → ℝ) (ha : (∑ i, a i ^ 2) ≤ 1) :
    (∑ i, h i * a i) ≤ Real.sqrt (∑ i, h i ^ 2) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ h a).trans ?_
  apply le_of_le_of_eq (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ha) (Real.sqrt_nonneg _))
  simp

/-- Coordinate restriction in the ambient Euclidean space. -/
noncomputable def blockRestriction (I : Finset (Fin p)) (v : Feature p) : Feature p :=
  WithLp.toLp 2 (fun l => if l ∈ I then v l else 0)

theorem norm_sq_blockRestriction (I : Finset (Fin p)) (x : Feature p) :
    ‖blockRestriction I x‖ ^ 2 = ∑ l ∈ I, (x l) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [blockRestriction, WithLp.ofLp_toLp, apply_ite (fun t : ℝ =>
    t ^ 2), zero_pow (by decide : 2 ≠ 0)]
  rw [← Finset.sum_filter]
  simp

theorem sum_norm_sq_blockRestriction_le (I : Fin k → Finset (Fin p))
    (hdis : Pairwise fun i j => Disjoint (I i) (I j)) (x : Feature p) :
    ∑ i, ‖blockRestriction (I i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp only [norm_sq_blockRestriction]
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_biUnion (fun i _ j _ hij => hdis hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Diagonal square-root scaling, allowing zero eigenvalues. -/
noncomputable def blockScaledFeature (d : Fin p → ℝ) (v : Feature p) : Feature p :=
  WithLp.toLp 2 (fun l => Real.sqrt (d l) * v l)

private theorem scaled_block_norm_le {d : Fin p → ℝ} (hd : ∀ l, 0 ≤ d l)
    {b : ℝ} (hb : 0 ≤ b) (I : Finset (Fin p)) (hI : ∀ l ∈ I, d l ≤ b) (v : Feature p) :
    ‖blockScaledFeature d (blockRestriction I v)‖ ≤ Real.sqrt b * ‖blockRestriction I v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hb, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : l ∈ I
  · simp only [blockScaledFeature, blockRestriction, WithLp.ofLp_toLp, hl,
      ↓reduceIte, mul_pow, Real.sq_sqrt (hd l)]
    exact mul_le_mul_of_nonneg_right (hI l hl) (sq_nonneg _)
  · simp [blockScaledFeature, blockRestriction, hl]

theorem diagonal_quadratic_block_bound {E : Covariance p} (I : Fin k → Finset (Fin p))
    (hdis : Pairwise fun i j => Disjoint (I i) (I j))
    (d : Fin p → ℝ) (hd : ∀ l, 0 ≤ d l) (hcover : ∀ l, 0 < d l → ∃ i, l ∈ I i)
    (b r : Fin k → ℝ) (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i)
    (hdom : ∀ i l, l ∈ I i → d l ≤ b i) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ i j (x y : Feature p), (∀ l, l ∉ I i → x l = 0) →
      (∀ l, l ∉ I j → y l = 0) →
      |x.ofLp ⬝ᵥ (E *ᵥ y.ofLp)| ≤ C * (r i + r j + r i * r j) * ‖x‖ * ‖y‖)
    (v : Feature p) (hv : ‖v‖ ≤ 1) :
    |quadraticLoss E (blockScaledFeature d v)| ≤ C *
      (2 * Real.sqrt (∑ i, b i) * Real.sqrt (∑ i, b i * r i^2) + (∑ i, b i * r i^2)) := by
  classical
  let w i := blockScaledFeature d (blockRestriction (I i) v)
  let a i := ‖blockRestriction (I i) v‖
  let h i := Real.sqrt (b i)
  let R := ∑ i, b i * r i^2
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (sq_nonneg _)
  have ha i : 0 ≤ a i := norm_nonneg _
  have hn i : ‖w i‖ ≤ h i * a i := scaled_block_norm_le hd (hb i) _ (hdom i) v
  have hsupp i l (hl : l ∉ I i) : w i l = 0 := by simp [w, blockScaledFeature, blockRestriction, hl]
  have hsum : (blockScaledFeature d v).ofLp = ∑ i, (w i).ofLp := by
    ext l
    rw [Finset.sum_apply]
    by_cases hl : d l = 0
    · simp [w, blockScaledFeature, hl]
    obtain ⟨j,hj⟩ := hcover l (lt_of_le_of_ne (hd l) (Ne.symm hl))
    rw [Finset.sum_eq_single j]
    · simp [w, blockScaledFeature, blockRestriction, hj]
    · intro i _ hij
      exact hsupp i l (fun hm => (Finset.disjoint_left.mp (hdis hij)) hm hj)
    · simp
  have hq : quadraticLoss E (blockScaledFeature d v) =
      ∑ i, ∑ j, (w i).ofLp ⬝ᵥ (E *ᵥ (w j).ofLp) := by
    unfold quadraticLoss
    simp only [hsum, ← Matrix.mulVecLin_apply, map_sum, sum_dotProduct, dotProduct_sum]
    exact Finset.sum_comm
  have hsum₂ := (sum_norm_sq_blockRestriction_le I hdis v).trans (show ‖v‖^2 ≤
    1 by nlinarith [norm_nonneg v])
  have hlin : (∑ i, h i * a i) ≤ Real.sqrt (∑ i, b i) := by
    simpa only [h, Real.sq_sqrt (hb _)] using block_cauchy h a hsum₂
  have hquad : (∑ i, (h i * r i) * a i) ≤ Real.sqrt R := by
    simpa only [h, R, mul_pow, Real.sq_sqrt (hb _)] using
      block_cauchy (fun i => h i * r i) a hsum₂
  have hlin₀ : 0 ≤ ∑ i, h i * a i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.sqrt_nonneg _) (ha i)
  have hquad₀ : 0 ≤ ∑ i, (h i * r i) * a i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hr i)) (ha i)
  rw [hq]
  calc
    _ ≤ ∑ i, ∑ j, |(w i).ofLp ⬝ᵥ (E *ᵥ (w j).ofLp)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, C * ((r i + r j + r i*r j) * (h i * a i) * (h j * a j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      refine (hpair i j _ _ (hsupp i) (hsupp j)).trans ?_
      have hcoeff := mul_nonneg hC (add_nonneg (add_nonneg (hr i)
        (hr j)) (mul_nonneg (hr i) (hr j)))
      have hz := mul_le_mul (mul_le_mul_of_nonneg_left (hn i) hcoeff) (hn j)
        (norm_nonneg _) (mul_nonneg hcoeff (mul_nonneg (Real.sqrt_nonneg _) (ha i)))
      linarith only [hz]
    _ = C * (2 * (∑ i, h i * a i) * (∑ i, (h i * r i) * a i) + (∑ i, (h i * r i) * a i)^2) := by
      simp only [← Finset.mul_sum, block_sum_factor]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add
      · gcongr
      · exact (pow_le_pow_left₀ hquad₀ hquad 2).trans_eq (Real.sq_sqrt hR)

end Papers.arxiv_2612_42617
