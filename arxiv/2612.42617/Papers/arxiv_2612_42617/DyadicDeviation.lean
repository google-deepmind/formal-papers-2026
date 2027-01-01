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

public import Papers.arxiv_2612_42617.BlockRecombination
public import Papers.arxiv_2612_42617.DyadicCovariance

/-! # From blockwise covariance fluctuations to effective rank -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Quadratic block radii pay a trace term for the dimensions and a geometric
sum for the simultaneous failure probabilities, even for a nearly singular spectrum. -/
theorem dyadic_radius_budget {b : ℝ} (hb : 0 < b) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdb : ∀ i, d i ≤ b) (hn : 0 < n) {u : ℝ} (hu : 1 ≤ u) :
    (∑ j : Fin (dyadicLevelCount b d), dyadicUpper b j *
      (Real.sqrt (((dyadicBlock b d j).card + u + (j : ℕ) + 4) / n))^2) ≤
      12 * b * (((∑ i, d i)/b + u)/n) := by
  let k := dyadicLevelCount b d
  let m (j : Fin k) : ℝ := (dyadicBlock b d j).card
  let h (j : Fin k) := dyadicUpper b j
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu' : 0 ≤ u := by linarith
  have he (j : Fin k) : h j * (Real.sqrt ((m j + u + (j : ℕ) + 4)/n))^2 =
      (h j * m j + ((j : ℝ)+(u+4))*h j)/n := by
    rw [Real.sq_sqrt (by dsimp [m]; positivity)]
    ring
  have hm := sum_dyadicUpper_mul_card_le hd hdb
  have hw := sum_weighted_dyadicUpper_le k (a := u + 4) (by positivity) hb.le
  have htr : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd i
  change (∑ j, h j * (Real.sqrt ((m j + u + (j : ℕ) + 4)/n))^2) ≤ _
  simp only [he, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn']
  change (∑ j, h j * m j) ≤ _ at hm
  change (∑ j : Fin k, ((j : ℝ)+(u+4))*h j) ≤ _ at hw
  rw [mul_add, show 12*b*((∑ i, d i)/b) = 12*(∑ i, d i) by field_simp]
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hu)]

/-- Explicit recombination of the standardized diagonal errors into the
centered operator norm at the manuscript's trace-effective-rank scale. -/
theorem diagonalDeviation_le_of_blocks {E : Covariance p} (hE : E.IsHermitian)
    {b : ℝ} (hb : 0 < b) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (hdb : ∀ i, d i ≤ b)
    (hn : 0 < n) {u : ℝ} (hu : 1 ≤ u) {C : ℝ} (hC : 0 ≤ C) :
    let k := dyadicLevelCount b d
    let I (j : Fin k) := dyadicBlock b d j
    let r (j : Fin k) := Real.sqrt (((I j).card + u + (j : ℕ) + 4)/n)
    (∀ i j (x y : Feature p), (∀ l, l ∉ I i → x l = 0) →
      (∀ l, l ∉ I j → y l = 0) →
      |x.ofLp ⬝ᵥ (E *ᵥ y.ofLp)| ≤ C * (r i + r j + r i*r j) * ‖x‖ * ‖y‖) →
    ‖diagonal (fun i => Real.sqrt (d i)) * E * diagonal (fun i => Real.sqrt (d i))‖ ≤
      covarianceThreshold ((24*C)*b) ((∑ i, d i)/b) n u := by
  intro k I r hpair
  let T : Covariance p := diagonal fun i => Real.sqrt (d i)
  let h (i : Fin k) := dyadicUpper b i
  let R := ∑ i, h i * r i^2
  let H := ∑ i, h i
  let x := ((∑ i, d i)/b + u)/n
  have hp i : 0 ≤ h i := by dsimp [h, dyadicUpper]; positivity
  have hR₀ : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hH₀ : 0 ≤ H := Finset.sum_nonneg fun i _ => hp i
  have hx : 0 ≤ x := by
    dsimp [x]; exact div_nonneg (add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hd i) hb.le)
      (by linarith)) (Nat.cast_nonneg n)
  have hR : R ≤ 12 * b * x := dyadic_radius_budget hb d hd hdb hn hu
  have hH : H ≤ 2*b := sum_dyadicUpper_le k hb.le
  have hsqrt : Real.sqrt H * Real.sqrt R ≤ 5*b*Real.sqrt x := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hH₀, Real.sq_sqrt hR₀, mul_pow, Real.sq_sqrt hx]
    have hz := mul_le_mul hH hR hR₀ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg b) hx]
  have hT : T.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  have hM : (T * E * T).IsHermitian := by
    change (T*E*T)ᴴ = T*E*T
    rw [conjTranspose_mul, conjTranspose_mul, hT.eq, hE.eq, Matrix.mul_assoc]
  apply norm_le_of_quadraticLoss_bound hM (by unfold covarianceThreshold; positivity)
  intro v hv
  have hTv : (blockScaledFeature d v).ofLp = T *ᵥ v.ofLp := by
    ext l
    simp [blockScaledFeature, T, mulVec_diagonal]
  have he : quadraticLoss (T * E * T) v = quadraticLoss E (blockScaledFeature d v) := by
    unfold quadraticLoss
    rw [hTv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v.ofLp T,
      ← mulVec_transpose, hT.isSymm.eq]
  rw [he]
  have hh := diagonal_quadratic_block_bound (E := E) I (fun _ _ hij => dyadicBlock_disjoint
      (fun heq => hij (Fin.ext heq))) d hd (fun _ hi => (mem_dyadicBlock_unique (b := b) hi).exists)
    h r hp (fun _ => Real.sqrt_nonneg _) (fun _ _ hi => (dyadicBlock_bounds hdb hi).2) hC hpair v hv
  apply hh.trans
  change C * (2 * Real.sqrt H * Real.sqrt R + R) ≤ ((24*C)*b) * max (Real.sqrt x) x
  have hs := mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt x) x) (mul_nonneg (by norm_num :
    (0:ℝ) ≤ 10) hb.le)
  have hl := mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt x) x) (mul_nonneg (by norm_num :
    (0:ℝ) ≤ 12) hb.le)
  have hm : 0 ≤ b * max (Real.sqrt x) x := mul_nonneg hb.le (le_max_of_le_right hx)
  calc _ ≤ C * (24 * b * max (Real.sqrt x) x) := by
         apply mul_le_mul_of_nonneg_left _ hC
         linarith only [hsqrt, hR, hs, hl, hm]
       _ = _ := by ring

end Papers.arxiv_2612_42617
