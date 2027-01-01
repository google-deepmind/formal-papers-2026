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

public import Papers.arxiv_2612_42617.GaussianCovarianceMoment
public import Papers.arxiv_2612_42617.GoodEventBias
public import Papers.arxiv_2612_42617.EllipsoidDeviation
import Mathlib.Algebra.Order.Chebyshev

/-! # Mean square of the first-order sample resolvent perturbation -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem word_rotate_mul (U V : Covariance p) (w : Feature p) :
    rotateFeature (U*V) w = rotateFeature U (rotateFeature V w) := by
  simp [rotateFeature, mulVec_mulVec]

private theorem word_rotate_one (w : Feature p) : rotateFeature (1 : Covariance p) w = w := by
  simp [rotateFeature]

private theorem word_conjugate (B U : Covariance p) (w : Feature p) :
    quadraticLoss (Uᵀ*B*U) w = quadraticLoss B (rotateFeature U w) := by
  simp only [quadraticLoss, rotateFeature, WithLp.ofLp_toLp]
  rw [← mulVec_mulVec _ (Uᵀ*B), ← mulVec_mulVec _ Uᵀ, dotProduct_mulVec, vecMul_transpose]

private theorem word_quadraticLoss_le (B : Covariance p) (w : Feature p) :
    quadraticLoss B w ≤ ‖B‖ * ‖w‖^2 := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) B
  rw [quadraticLoss, ← Matrix.inner_toEuclideanCLM]
  calc
    _ ≤ ‖w‖ * ‖T w‖ := real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg _)
    _ = ‖B‖ * ‖w‖^2 := by
      change ‖w‖ * (‖B‖ * ‖w‖) = _; ring
private theorem word_contract_pow {L : Covariance p} (hL : ‖L‖ ≤ 1) (k : ℕ) (w : Feature p) :
    ‖rotateFeature (L^k) w‖ ≤ ‖w‖ := by
  induction k with
  | zero => simp [word_rotate_one]
  | succ k ih =>
    rw [pow_succ', word_rotate_mul]
    exact (Matrix.l2_opNorm_mulVec _ _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
      (by simpa using ih))

/-- The two population shrinkages add to the identity at positive regularization. -/
theorem whitenedPopulation_add_populationResolvent {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) :
    whitenedPopulation K r + r • (regularizedPopulation K r)⁻¹ = 1 := by
  let T := CFC.sqrt (regularizedPopulation K r)
  have hs : T * T = regularizedPopulation K r :=
    CFC.sqrt_mul_sqrt_self _ (regularizedPopulation_posDef hK hr).posSemidef.nonneg
  have ht : regularizedWhitener K r * regularizedWhitener K r = (regularizedPopulation K r)⁻¹ := by
    change T⁻¹ * T⁻¹ = _
    rw [← Matrix.mul_inv_rev, hs]
  have h := regularizedWhitener_conjugate hK hr
  simpa only [regularizedPopulation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ht, whitenedPopulation] using h

private theorem word_sqrt_commute {K : Covariance p} {r : ℝ} (hK : K.PosSemidef) (hr : 0 < r) :
    Commute (CFC.sqrt (whitenedPopulation K r)) (r • (regularizedPopulation K r)⁻¹) := by
  let B := whitenedPopulation K r
  let T := CFC.sqrt B
  have h : T*T = B := CFC.sqrt_mul_sqrt_self B (whitenedPopulation_posSemidef hK r).nonneg
  have hL : r • (regularizedPopulation K r)⁻¹ = 1-B := by
    have he := whitenedPopulation_add_populationResolvent hK hr
    change B + _ = _ at he
    rw [← he]; abel
  rw [hL]
  exact (Commute.one_right T).sub_right (show Commute T B from h ▸
    (Commute.refl T).mul_right (.refl T))

/-- One whitened fluctuation acting on a fixed vector. The coefficient involves
the trace of the *square* of the whitened covariance, even for singular designs. -/
theorem expected_weightedDeviation_bound (hn : 0 < n) {K : Covariance p}
    (hK : K.PosSemidef) {r : ℝ} (hr : 0 < r) (w : Feature p) :
    let B := whitenedPopulation K r
    let F := fun X : Design n p => quadraticLoss B (rotateFeature (regularizedDeviation K r X) w)
    Integrable F (gaussianRows n K) ∧
      (∫ X, F X ∂gaussianRows n K) ≤ (n : ℝ)⁻¹ * (2 * (B*B).trace) * ‖w‖^2 := by
  let B := whitenedPopulation K r
  let Δ := regularizedDeviation (n := n) K r
  let F := fun X : Design n p => quadraticLoss B (rotateFeature (Δ X) w)
  change Integrable F _ ∧ (∫ X, F X ∂_) ≤ _
  have hB := whitenedPopulation_posSemidef hK r
  have hnorm : ‖B‖ ≤ 1 := whitenedPopulation_norm_le_one hK hr
  have htr : 0 ≤ (B*B).trace := by simpa using trace_mul_mono_psd hB hB.nonneg
  let φ : Covariance p →ₗ[ℝ] ℝ :=
    { toFun := fun D => quadraticLoss D w
      map_add' := fun D G => by simp [quadraticLoss, add_mulVec, dotProduct_add]
      map_smul' := fun c D => by simp [quadraticLoss, smul_mulVec, dotProduct_smul] }
  let ψ := φ.toContinuousLinearMap
  have heq (X : Design n p) : F X = ψ (Δ X*B*Δ X) := by
    change _ = quadraticLoss (Δ X*B*Δ X) w
    have hsym : (Δ X)ᵀ = Δ X := (regularizedDeviation_isHermitian X hK r).isSymm.eq
    simpa only [hsym] using (word_conjugate B (Δ X) w).symm
  constructor
  · exact (ψ.integrable_comp (regularizedDeviation_sandwich_moment hn hK hB.isHermitian r).1).congr
      (Filter.Eventually.of_forall fun X => (heq X).symm)
  · have hh := regularizedDeviation_projected_moment hn hK r (1 : Covariance p) w
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, word_rotate_one] at hh
    change (∫ X, F X ∂gaussianRows n K) = (n : ℝ)⁻¹ * quadraticLoss (B*B*B +
      (B*B).trace • B) w at hh
    rw [hh, mul_assoc (n : ℝ)⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hBB : (B*B).PosSemidef := by
      have hself : Bᴴ = B := hB.isHermitian
      simpa only [hself] using Matrix.posSemidef_conjTranspose_mul_self B
    have h3 : ‖B*B*B‖ ≤ (B*B).trace := by
      calc ‖B*B*B‖ ≤ ‖B*B‖ * ‖B‖ := norm_mul_le ..
           _ ≤ ‖B*B‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
           _ ≤ _ := by simpa using covariance_norm_le_trace hBB
    have hq3 := (word_quadraticLoss_le (B*B*B) w).trans
      (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    have hq := (word_quadraticLoss_le B w).trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
    change quadraticLoss (B*B*B + (B*B).trace • B) w ≤ (2 * (B*B).trace) * ‖w‖^2
    simp only [quadraticLoss, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hq3 hq ⊢
    nlinarith [mul_le_mul_of_nonneg_left hq htr]

private theorem linearWord_loss_le_sum {B L : Covariance p} (hB : B.PosSemidef)
    (hL : ‖L‖ ≤ 1) (hcomm : Commute (CFC.sqrt B) L) (k : ℕ) (E : Covariance p) (w : Feature p) :
    quadraticLoss B (rotateFeature (resolventLinearWord L E k) w) ≤
      (k+1 : ℝ) * ∑ j ∈ Finset.range (k+1), quadraticLoss B (rotateFeature E
        (rotateFeature (L^j) w)) := by
  let s := Finset.range (k+1)
  let T := CFC.sqrt B
  let v (j : ℕ) := rotateFeature E (rotateFeature (L^j) w)
  let y (j : ℕ) := rotateFeature (L^(k-j)) (rotateFeature T (v j))
  have hsum : ellipsoidImage B (rotateFeature (resolventLinearWord L E k) w) = ∑ j ∈ s, y j := by
    rw [resolventLinearWord_eq_sum]
    change rotateFeature T (rotateFeature _ w) = _
    rw [← word_rotate_mul, Finset.mul_sum]
    simp only [rotateFeature, sum_mulVec, WithLp.toLp_sum]
    apply Finset.sum_congr rfl
    intro j _
    change rotateFeature (T*(L^(k-j)*E*L^j)) w = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hcomm.pow_right (k-j)).eq]
    simp only [Matrix.mul_assoc, word_rotate_mul, y, v, T]
  have hj (j : ℕ) : ‖y j‖^2 ≤ quadraticLoss B (v j) := by
    rw [← norm_sq_ellipsoidImage hB]
    apply sq_le_sq' (by linarith [norm_nonneg (y j), norm_nonneg (ellipsoidImage B (v j))])
    exact word_contract_pow hL _ _
  rw [← norm_sq_ellipsoidImage hB, hsum]
  calc ‖∑ j ∈ s, y j‖^2 ≤ (∑ j ∈ s, ‖y j‖)^2 := by
         gcongr; exact norm_sum_le _ _
       _ ≤ (s.card : ℝ) * ∑ j ∈ s, ‖y j‖^2 := sq_sum_le_card_mul_sum_sq
       _ ≤ (s.card : ℝ) * ∑ j ∈ s, quadraticLoss B (v j) := by gcongr with j; exact hj j
       _ = _ := by simp [s,v]

/-- Integrated linear resolvent fluctuation with its fixed-vector localization.
The covariance contribution is the sum of the squared eigenvalues of B. -/
theorem expected_resolventLinearWord_bound (hn : 0 < n) {K : Covariance p}
    (hK : K.PosSemidef) {r : ℝ} (hr : 0 < r) (k : ℕ) (w : Feature p) :
    let B := whitenedPopulation K r
    let L := r • (regularizedPopulation K r)⁻¹
    let F := fun X : Design n p => quadraticLoss B (rotateFeature (resolventLinearWord L
      (regularizedDeviation K r X) k) w)
    Integrable F (gaussianRows n K) ∧
      (∫ X, F X ∂gaussianRows n K) ≤ ((k+1 : ℝ)^2 / n) * (2 * (B*B).trace) * ‖w‖^2 := by
  intro B L F
  let μ := gaussianRows n K
  let s := Finset.range (k+1)
  let f (j : ℕ) (X : Design n p) := quadraticLoss B (rotateFeature (regularizedDeviation K r X)
    (rotateFeature (L^j) w))
  let H (X : Design n p) := (k+1 : ℝ) * ∑ j ∈ s, f j X
  have hB := whitenedPopulation_posSemidef hK r
  have htr : 0 ≤ (B*B).trace := by simpa using trace_mul_mono_psd hB hB.nonneg
  have hL := populationResolvent_norm_le_one hK hr
  have hpoint (X) : F X ≤ H X :=
    linearWord_loss_le_sum hB hL (word_sqrt_commute hK hr) k _ w
  have hj (j : ℕ) := expected_weightedDeviation_bound hn hK hr (rotateFeature (L^j) w)
  have hI : Integrable H μ := (integrable_finsetSum s (fun j _ => (hj j).1)).const_mul _
  have hmE : Continuous (regularizedDeviation (n := n) K r) := continuous_regularizedDeviation K r
  have hmW (m : ℕ) : Continuous (fun X : Design n p =>
    resolventLinearWord L (regularizedDeviation K r X) m) := by
    induction m with
    | zero => exact hmE
    | succ k ih => exact (continuous_const.matrix_mul ih).add (hmE.matrix_mul continuous_const)
  have hm : Measurable F := by
    change Measurable (fun X : Design n p => quadraticLoss B (rotateFeature
      (resolventLinearWord L (regularizedDeviation K r X) k) w))
    unfold quadraticLoss rotateFeature mulVec dotProduct
    fun_prop
  have hi : Integrable F μ := hI.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by
    rw [Real.norm_of_nonneg (quadraticLoss_nonneg hB _ : 0 ≤ F X)]
    apply hpoint)
  refine ⟨hi, (integral_mono hi hI hpoint).trans ?_⟩
  have hscalar : 0 ≤ (n:ℝ)⁻¹ * (2 * (B*B).trace) := by positivity
  have hterm (j : ℕ) : (∫ X, f j X ∂μ) ≤ (n:ℝ)⁻¹ * (2 * (B*B).trace) * ‖w‖^2 := by
    apply (hj j).2.trans
    apply mul_le_mul_of_nonneg_left _ hscalar
    exact sq_le_sq' (by
      linarith [norm_nonneg (rotateFeature (L^j) w), norm_nonneg w]) (word_contract_pow hL j w)
  dsimp only [H]
  rw [integral_const_mul, integral_finsetSum s fun j _ => (hj j).1]
  calc
    _ ≤ (k+1 : ℝ) * ∑ _j ∈ s, ((n:ℝ)⁻¹ * (2 * (B*B).trace) *
      ‖w‖^2) := by gcongr with j; exact hterm j
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, s, Finset.card_range,
        Nat.cast_add, Nat.cast_one]; ring

end Papers.arxiv_2612_42617
