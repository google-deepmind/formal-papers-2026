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

public import Papers.arxiv_2612_42617.SpectralEstimator
public import Papers.arxiv_2612_42617.RegularizedOrder

/-! # Bias of thresholded iterated Tikhonov on the covariance comparison event

All matrix inequalities use the Loewner order and the Euclidean operator norm.
The population and sample covariance matrices may have different eigenspaces.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- Part of the unthresholded response discarded by the strict lower cutoff. -/
noncomputable def cutoffIncrement (q : ℕ) (r cutoff t : ℝ) : ℝ :=
  if t < cutoff then iteratedTikhonovResponse q r t else 0

theorem iteratedTikhonovResponse_mem_unit (q : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    0 ≤ iteratedTikhonovResponse q r t ∧ iteratedTikhonovResponse q r t ≤ 1 := by
  have ha : 0 ≤ r / (t + r) := by positivity
  have hb : r / (t + r) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ ha hb), sub_le_self _ (pow_nonneg ha q)⟩

/-- Decompose the thresholded residual into the resolvent power and the discarded response. -/
theorem tikhonovResidual_split (q : ℕ) {r : ℝ} (hr : 0 < r) (cutoff : ℝ)
    {S : Covariance p} (hs : S.PosSemidef) :
    1 - cfc (fun t => t * thresholdTikhonov q r cutoff t) S =
      (r • (regularizedPopulation S r)⁻¹) ^ q + cfc (cutoffIncrement q r cutoff) S := by
  rw [← regularizedPopulation_inv_cfc S hs hr, ← cfc_const_mul _ _ _
    (continuousOn_matrixSpectrum _ _),
    ← cfc_pow _ _ _ (continuousOn_matrixSpectrum _ _) hs.isHermitian.isSelfAdjoint,
    ← cfc_add _ _ _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _),
    ← cfc_const_one ℝ S hs.isHermitian.isSelfAdjoint,
    ← cfc_sub _ _ _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)]
  apply cfc_congr
  intro t _
  dsimp only
  rw [thresholdTikhonov_response q hr]
  by_cases ht : t < cutoff
  · simp [ht, not_le.mpr ht, cutoffIncrement, iteratedTikhonovResponse, div_eq_mul_inv]
  · simp [ht, not_lt.mp ht, cutoffIncrement, iteratedTikhonovResponse, div_eq_mul_inv]

/-- A bounded multiplier supported below the cutoff satisfies the localized
resolvent bound in the sample eigenbasis. -/
theorem cutoffIncrement_sample_bound (q : ℕ) {r δ a : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {S : Covariance p} (hs : S.PosSemidef) :
    let H := cfc (cutoffIncrement q r a) S
    H * regularizedPopulation S δ * H ≤ (a + δ)^2 • (regularizedPopulation S δ)⁻¹ := by
  dsimp only
  rw [← regularizedPopulation_inv_cfc S hs hδ, ← regularizedPopulation_cfc S hs.isHermitian δ,
    ← cfc_mul _ _ _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _),
    ← cfc_mul _ _ _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _),
    ← cfc_const_mul _ _ _ (continuousOn_matrixSpectrum _ _)]
  apply cfc_mono _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)
  intro t ht
  have ht₀ := spectrum_nonneg_of_nonneg hs.nonneg ht
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith : 0 < t + δ)]
  by_cases hta : t < a
  · have hh := iteratedTikhonovResponse_mem_unit q hr ht₀
    simp only [cutoffIncrement, hta, ↓reduceIte]
    have h₁ := mul_le_mul hh.2 (show t+δ ≤ a+δ by linarith)
      (by linarith : 0 ≤ t+δ) zero_le_one
    have h₂ : 0 ≤ iteratedTikhonovResponse q r t * (t+δ) := mul_nonneg hh.1 (by linarith)
    nlinarith [sq_le_sq' (by linarith : -(a+δ) ≤ iteratedTikhonovResponse q r t * (t+δ))
      (by simpa using h₁ : iteratedTikhonovResponse q r t * (t+δ) ≤ a+δ)]
  · simp [cutoffIncrement, hta, sq_nonneg]

/-- The cutoff cost is bounded in population inverse geometry on the
comparison event at scale δ. The cutoff and the Tikhonov scale are independent. -/
theorem cutoffIncrement_goodEvent (q : ℕ) {r δ a : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {K : Covariance p} (hK : K.PosDef) (X : Design n p)
    (hgood : ‖regularizedDeviation K δ X‖ ≤ 1 / 2) :
    let H := cfc (cutoffIncrement q r a) (sampleCovariance X)
    H * K * H ≤ (4 * (a + δ)^2) • K⁻¹ := by
  let S := sampleCovariance X
  let P := regularizedPopulation K δ
  let Q := regularizedPopulation S δ
  let H := cfc (cutoffIncrement q r a) S
  have hS : S.PosSemidef := sampleCovariance_posSemidef X
  have hshift : K ≤ P := le_add_of_nonneg_right ((Matrix.PosSemidef.one (n :=
    Fin p) (R := ℝ)).smul hδ.le).nonneg
  have hhalf : (1/2 : ℝ) • K ≤ Q :=
    (smul_le_smul_of_nonneg_left hshift (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (regularizedSample_sandwich_half X hK.posSemidef hδ hgood).1
  have hu := smul_le_smul_of_nonneg_left hhalf (by norm_num : (0:ℝ) ≤ 2)
  have hKQ : K ≤ (2:ℝ) • Q := by simpa [smul_smul] using hu
  have hH : star H = H := (show IsSelfAdjoint H from cfc_predicate _ _).star_eq
  have hfirst := star_left_conjugate_le_conjugate hKQ H
  rw [hH, Matrix.mul_smul, Matrix.smul_mul] at hfirst
  have hsecond := cutoffIncrement_sample_bound (a := a) q hr hδ hS
  have hlast := inv_le_two_smul_inv hK (regularizedPopulation_posDef hS hδ) hhalf
  change H * K * H ≤ _
  calc
    _ ≤ (2:ℝ) • (H * Q * H) := hfirst
    _ ≤ (2:ℝ) • ((a+δ)^2 • Q⁻¹) := smul_le_smul_of_nonneg_left hsecond (by norm_num)
    _ ≤ (2:ℝ) • ((a+δ)^2 • ((2:ℝ) • K⁻¹)) := smul_le_smul_of_nonneg_left
      (smul_le_smul_of_nonneg_left hlast (sq_nonneg _)) (by norm_num)
    _ = _ := by
      rw [smul_smul, smul_smul]; congr 1; ring
/-- Bernoulli's inequality bounds the response uniformly on the discarded band. -/
theorem iteratedTikhonovResponse_le_linear (q : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    iteratedTikhonovResponse q r t ≤ q * (t / (t+r)) := by
  let u := r / (t+r)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have heq : 1-u = t/(t+r) := by dsimp [u]; field_simp; ring
  change 1-u^q ≤ _
  rw [← heq]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hu hu₁ : u^q ≤ 1)) (sub_nonneg.mpr hu₁)]

theorem cutoffIncrement_norm_le (q : ℕ) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    {S : Covariance p} (hs : S.PosSemidef) :
    ‖cfc (cutoffIncrement q r a) S‖ ≤ min 1 (q * (a/r)) := by
  apply norm_cfc_le (le_min zero_le_one (by positivity))
  intro t ht
  have ht₀ := spectrum_nonneg_of_nonneg hs.nonneg ht
  by_cases hta : t < a
  · simp only [cutoffIncrement, hta, ↓reduceIte, Real.norm_of_nonneg
      (iteratedTikhonovResponse_mem_unit q hr ht₀).1]
    refine le_min (iteratedTikhonovResponse_mem_unit q hr ht₀).2
      ((iteratedTikhonovResponse_le_linear q hr ht₀).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact (div_le_div_of_nonneg_left ht₀ hr
      (by linarith)).trans (div_le_div_of_nonneg_right hta.le hr.le)
  · rw [cutoffIncrement, ite_eq_right hta, norm_zero]
    exact le_min zero_le_one (by positivity)

/-- The coefficient of the first-order perturbation, with the common rightmost
factor L removed. For the (k+1)-st power its words are Lʳ E Lᵏ⁻ʳ, r=0,…,k. -/
def resolventLinearWord (L E : Covariance p) : ℕ → Covariance p
  | 0 => E
  | k+1 => L * resolventLinearWord L E k + E * L^(k+1)

theorem resolventLinearWord_eq_sum (L E : Covariance p) (k : ℕ) :
    resolventLinearWord L E k = ∑ j ∈ Finset.range (k+1), L^(k-j) * E * L^j := by
  induction k with
  | zero => simp [resolventLinearWord]
  | succ k ih =>
    rw [resolventLinearWord, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show k+1-j = (k-j)+1 by have := Finset.mem_range.mp hj; omega, pow_succ' L]
    simp only [Matrix.mul_assoc]

private theorem opNorm_one_le : ‖(1 : Covariance p)‖ ≤ 1 := by
  rw [← cfc_const_one ℝ (0 : Covariance p) (by simp)]
  exact norm_cfc_le zero_le_one fun _ _ => by
    simp
private theorem norm_power_le_one {L : Covariance p} (hL : ‖L‖ ≤ 1) (k : ℕ) : ‖L^k‖ ≤ 1 := by
  cases k with
  | zero => simpa using (opNorm_one_le (p := p))
  | succ k => exact (norm_pow_le' L (Nat.succ_pos _)).trans (pow_le_one₀ (norm_nonneg _) hL)

theorem norm_resolventLinearWord {L E : Covariance p} (hL : ‖L‖ ≤ 1) (k : ℕ) :
    ‖resolventLinearWord L E k‖ ≤ (k+1 : ℝ) * ‖E‖ := by
  induction k with
  | zero => simp [resolventLinearWord]
  | succ k ih =>
    rw [resolventLinearWord]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    push_cast
    nlinarith [mul_le_mul hL ih (norm_nonneg _) zero_le_one,
      mul_le_mul_of_nonneg_left (norm_power_le_one hL (k+1)) (norm_nonneg E)]

/-- The size of the quadratic remainder depends only on the fixed iteration count. -/
def resolventRemainderConstant : ℕ → ℝ
  | 0 => 2
  | k+1 => 2 * resolventRemainderConstant k + 2 * (k + 2)

private theorem inverse_deviation_estimates {E : Covariance p} (hE : ‖E‖ ≤ 1 / 2) :
    let M := (1+E)⁻¹
    ‖M‖ ≤ 2 ∧ ‖M-1‖ ≤ 2 * ‖E‖ ∧ ‖M-1+E‖ ≤ 2 * ‖E‖^2 := by
  let M := (1+E)⁻¹
  have hlt : ‖-E‖ < 1 := by rw [norm_neg]; linarith
  have hu : IsUnit (1+E) := by
    simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub (-E) hlt).isUnit
  have hinv : (1+E)*M = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [Matrix.add_mul, Matrix.one_mul] at hinv
  have hdiff : M - 1 = -(E*M) := by rw [← hinv]; abel
  have hM : ‖M‖ ≤ 2 := by
    have heq : M = 1 - E*M := by rw [← hinv]; abel
    have h := norm_sub_le (1 : Covariance p) (E*M)
    rw [← heq] at h
    nlinarith [opNorm_one_le (p := p), norm_mul_le E M,
      mul_le_mul_of_nonneg_right hE (norm_nonneg M)]
  have h₁ : ‖M-1‖ ≤ 2*‖E‖ := by
    rw [hdiff, norm_neg]
    exact (norm_mul_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hM (norm_nonneg E)])
  refine ⟨hM, h₁, ?_⟩
  change ‖M-1+E‖ ≤ _
  rw [show M-1+E = -(E*(M-1)) by rw [Matrix.mul_sub, Matrix.mul_one, hdiff]; abel, norm_neg]
  exact (norm_mul_le _ _).trans
    (by nlinarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg E)])
/-- Second-order remainder for a noncommutative resolvent power. Removing
the final L before taking the norm preserves the vector factor ‖Lz‖ in the paper. -/
theorem resolventPower_quadraticRemainder {E L : Covariance p} (hE : ‖E‖ ≤ 1 / 2)
    (hL : ‖L‖ ≤ 1) (k : ℕ) :
    let M := (1+E)⁻¹
    ‖(M*L)^k * M - L^k + resolventLinearWord L E k‖ ≤
      resolventRemainderConstant k * ‖E‖^2 := by
  let M := (1+E)⁻¹
  obtain ⟨hM, hm, hquad⟩ := inverse_deviation_estimates hE
  let A := M*L
  have hA : ‖A‖ ≤ 2 := (norm_mul_le M L).trans
    (by nlinarith [mul_le_mul hM hL (norm_nonneg L) (by norm_num : (0:ℝ) ≤ 2)])
  change ‖A^k * M - L^k + resolventLinearWord L E k‖ ≤ _
  induction k with
  | zero => simpa [resolventLinearWord, resolventRemainderConstant] using hquad
  | succ k ih =>
    let W := resolventLinearWord L E k
    let R := A^k*M - L^k + W
    have heq : A^(k+1)*M - L^(k+1) + resolventLinearWord L E (k+1) =
        A*R - (M-1)*L*W + (M-1+E)*L^(k+1) := by
      simp only [resolventLinearWord, R, W, pow_succ' A, pow_succ' L, A]
      noncomm_ring
    rw [heq, resolventRemainderConstant]
    have hAR : ‖A*R‖ ≤ 2 * (resolventRemainderConstant k * ‖E‖^2) :=
      (norm_mul_le ..).trans (mul_le_mul hA ih (norm_nonneg R) (by norm_num))
    have hlin : ‖(M-1)*L*W‖ ≤ (2 * ‖E‖) * ((k+1 : ℝ) * ‖E‖) := by
      refine (norm_mul_le ..).trans (mul_le_mul ?_ (norm_resolventLinearWord hL k)
        (norm_nonneg _) (by positivity))
      exact (norm_mul_le ..).trans (by
        nlinarith [mul_le_mul hm hL (norm_nonneg L) (by positivity : 0 ≤ 2*‖E‖)])
    have hrest : ‖(M-1+E)*L^(k+1)‖ ≤ 2*‖E‖^2 :=
      (norm_mul_le ..).trans (by
        nlinarith [mul_le_mul hquad (norm_power_le_one hL (k+1)) (norm_nonneg _)
          (by positivity : 0 ≤ 2*‖E‖^2)])
    exact (norm_add_le _ _).trans
      (by nlinarith [norm_sub_le (A*R) ((M-1)*L*W)])
/-- A concrete separation of the linear words from the quadratic remainder,
with the rightmost factor L acting on the vector in both terms. -/
theorem resolventPower_fluctuation_bound {E L : Covariance p} (hE : ‖E‖ ≤ 1 / 2)
    (hL : ‖L‖ ≤ 1) (k : ℕ) (z : Feature p) :
    let M := (1+E)⁻¹
    let w := rotateFeature L z
    ‖rotateFeature ((M*L)^(k+1) - L^(k+1)) z + rotateFeature (resolventLinearWord L E k) w‖ ≤
      resolventRemainderConstant k * ‖E‖^2 * ‖w‖ := by
  let M := (1+E)⁻¹
  let w := rotateFeature L z
  let R := (M*L)^k*M - L^k + resolventLinearWord L E k
  have heq : rotateFeature ((M*L)^(k+1) - L^(k+1)) z + rotateFeature (resolventLinearWord L E k) w =
      rotateFeature R w := by
    simp only [rotateFeature, R, w, WithLp.ofLp_toLp, ← WithLp.toLp_add, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, pow_succ, Matrix.add_mul, Matrix.sub_mul,
        Matrix.add_mulVec, Matrix.mul_assoc]
  change ‖rotateFeature ((M*L)^(k+1) - L^(k+1)) z + rotateFeature (resolventLinearWord L E k) w‖ ≤ _
  rw [heq]
  exact (Matrix.l2_opNorm_mulVec R w).trans
    (mul_le_mul_of_nonneg_right (resolventPower_quadraticRemainder hE hL k) (norm_nonneg w))

/-- The actual sample resolvent powers are similar to the ordered product
M L in the whitened coordinates. No commutation of population and sample
is used. -/
theorem regularizedSample_resolvent_power (X : Design n p) {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) (q : ℕ) :
    let P := regularizedPopulation K r
    let T := CFC.sqrt P
    let M := (1+regularizedDeviation K r X)⁻¹
    let L := r • P⁻¹
    (r • (regularizedPopulation (sampleCovariance X) r)⁻¹)^q = T⁻¹ * (M*L)^q * T := by
  let P := regularizedPopulation K r
  let T := CFC.sqrt P
  let E := regularizedDeviation K r X
  let M := (1+E)⁻¹
  let L := r • P⁻¹
  let Q := regularizedPopulation (sampleCovariance X) r
  have hTT : T*T = P := CFC.sqrt_mul_sqrt_self P (regularizedPopulation_posDef
    hK hr).posSemidef.nonneg
  have hunit := (Matrix.isUnit_iff_isUnit_det T).mp
    (isUnit_of_mul_isUnit_left (hTT ▸ (regularizedPopulation_posDef hK hr).isUnit : IsUnit (T*T)))
  have h₁ : T⁻¹*T=1 := Matrix.nonsing_inv_mul T hunit
  have h₂ : T*T⁻¹=1 := Matrix.mul_nonsing_inv T hunit
  have hfac : T*(1+E)*T=Q := by
    have he : T*E*T = sampleCovariance X-K := sqrt_mul_regularizedDeviation X hK hr
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hTT, he]
    dsimp [P,Q,regularizedPopulation]
    abel
  have hP : P⁻¹*T=T⁻¹ := by rw [← hTT, Matrix.mul_inv_rev, Matrix.mul_assoc, h₁, Matrix.mul_one]
  have hone : r • Q⁻¹ = T⁻¹*(M*L)*T := by
    change r • Q⁻¹ = T⁻¹*(M*(r • P⁻¹))*T
    rw [← hfac, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc, hP, M]
  change (r • Q⁻¹)^q = T⁻¹ * (M*L)^q * T
  induction q with
  | zero => simp [h₁]
  | succ q ih =>
    rw [pow_succ, ih, hone, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T⁻¹, h₂, Matrix.one_mul]

/-- The normalized population resolvent L is a contraction. -/
theorem populationResolvent_norm_le_one {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) : ‖r • (regularizedPopulation K r)⁻¹‖ ≤ 1 := by
  rw [← regularizedPopulation_inv_cfc K hK hr, ← cfc_const_mul _ _ _
    (continuousOn_matrixSpectrum _ _)]
  apply norm_cfc_le zero_le_one
  intro t ht
  have ht₀ := spectrum_nonneg_of_nonneg hK.nonneg ht
  rw [← div_eq_mul_inv, Real.norm_of_nonneg (by positivity)]
  exact (div_le_one (by linarith)).2
    (by linarith)
private theorem quadraticLoss_conjugate (K U : Covariance p) (b : Feature p) :
    quadraticLoss (Uᵀ*K*U) b = quadraticLoss K (rotateFeature U b) := by
  simp only [quadraticLoss, rotateFeature, WithLp.ofLp_toLp]
  rw [← mulVec_mulVec _ (Uᵀ*K), ← mulVec_mulVec _ Uᵀ, dotProduct_mulVec, vecMul_transpose]

private theorem quadraticLoss_mono {A B : Covariance p} (h : A ≤ B) (b : Feature p) :
    quadraticLoss A b ≤ quadraticLoss B b := by
  have h' := quadraticLoss_nonneg (Matrix.le_iff.mp h) b
  simpa only [quadraticLoss, sub_mulVec, dotProduct_sub, sub_nonneg] using h'

private theorem quadraticLoss_add_le {K : Covariance p} (hK : K.PosSemidef) (u v : Feature p) :
    quadraticLoss K (u+v) ≤ 2 * quadraticLoss K u + 2 * quadraticLoss K v := by
  have h := quadraticLoss_nonneg hK (u-v)
  simp only [quadraticLoss, WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at *
  linarith

/-- Scalar prediction-loss version of the cutoff comparison. -/
theorem cutoffIncrement_quadraticLoss_goodEvent (q : ℕ) {r δ a : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {K : Covariance p} (hK : K.PosDef) (X : Design n p) (β : Feature p)
    (hgood : ‖regularizedDeviation K δ X‖ ≤ 1 / 2) :
    quadraticLoss K (rotateFeature (cfc (cutoffIncrement q r a) (sampleCovariance X)) β) ≤
      4 * (a+δ)^2 * quadraticLoss K⁻¹ β := by
  let H := cfc (cutoffIncrement q r a) (sampleCovariance X)
  have hh : Hᵀ = H := (show IsSelfAdjoint H from cfc_predicate _ _).isHermitian.isSymm.eq
  change quadraticLoss K (rotateFeature H β) ≤ _
  rw [← quadraticLoss_conjugate, hh]
  simpa only [quadraticLoss, smul_mulVec, dotProduct_smul, smul_eq_mul] using
    quadraticLoss_mono (cutoffIncrement_goodEvent (a := a) q hr hδ hK X hgood) β

private theorem rotateFeature_product (U V : Covariance p) (b : Feature p) :
    rotateFeature (U*V) b = rotateFeature U (rotateFeature V b) := by
  simp only [rotateFeature, WithLp.ofLp_toLp, mulVec_mulVec]

private theorem quadraticLoss_neg (K : Covariance p) (b : Feature p) :
    quadraticLoss K (-b) = quadraticLoss K b := by
  simp [quadraticLoss, WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]

/-- The good-event reduction for the actual sample resolvent. The second
term contains exactly one covariance fluctuation. The final term is of fourth
order in its operator norm and keeps the localized vector factor ‖Lz‖². -/
theorem tikhonovResolvent_bias_goodEvent (k : ℕ) {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) (X : Design n p) (β : Feature p)
    (hgood : ‖regularizedDeviation K r X‖ ≤ 1 / 2) :
    let P := regularizedPopulation K r
    let L := r • P⁻¹
    let B := whitenedPopulation K r
    let E := regularizedDeviation K r X
    let z := rotateFeature (CFC.sqrt P) β
    let w := rotateFeature L z
    quadraticLoss K (rotateFeature ((r • (regularizedPopulation
      (sampleCovariance X) r)⁻¹)^(k+1)) β) ≤
      2 * quadraticLoss B (rotateFeature (L^(k+1)) z) +
      4 * quadraticLoss B (rotateFeature (resolventLinearWord L E k) w) +
      4 * (resolventRemainderConstant k * ‖E‖^2 * ‖w‖)^2 := by
  let P := regularizedPopulation K r
  let L := r • P⁻¹
  let B := whitenedPopulation K r
  let E := regularizedDeviation K r X
  let T := CFC.sqrt P
  let M := (1+E)⁻¹
  let z := rotateFeature T β
  let w := rotateFeature L z
  let u := rotateFeature ((M*L)^(k+1)) z
  let v := rotateFeature (L^(k+1)) z
  let l := rotateFeature (resolventLinearWord L E k) w
  let e := u-v+l
  have he : ‖e‖ ≤ resolventRemainderConstant k * ‖E‖^2 * ‖w‖ := by
    have h := resolventPower_fluctuation_bound hgood (populationResolvent_norm_le_one hK hr) k z
    simpa only [e, u, v, l, w, M, L, E, P, rotateFeature, Matrix.sub_mulVec,
      WithLp.toLp_sub, WithLp.ofLp_toLp] using h
  have he' : quadraticLoss B e ≤ (resolventRemainderConstant k * ‖E‖^2 * ‖w‖)^2 := by
    refine (quadraticLoss_mono (whitenedPopulation_le_one hK hr) e).trans ?_
    have hOne : quadraticLoss (1 : Covariance p) e = ‖e‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [quadraticLoss, one_mulVec, dotProduct, pow_two]
    rw [hOne]
    exact sq_le_sq' (by linarith [norm_nonneg e]) he
  have hu : quadraticLoss K
      (rotateFeature ((r • (regularizedPopulation (sampleCovariance X) r)⁻¹)^(k+1)) β) =
        quadraticLoss B u := by
    rw [regularizedSample_resolvent_power X hK hr]
    change quadraticLoss K (rotateFeature (T⁻¹ * (M*L)^(k+1) * T) β) = _
    rw [rotateFeature_product, rotateFeature_product]
    change quadraticLoss K (rotateFeature T⁻¹ u) = _
    rw [← quadraticLoss_conjugate, show (T⁻¹)ᵀ = T⁻¹ from regularizedWhitener_transpose K r]
    rfl
  have hB : B.PosSemidef := whitenedPopulation_posSemidef hK r
  have h₁ := quadraticLoss_add_le hB v (-l+e)
  have h₂ := quadraticLoss_add_le hB (-l) e
  rw [quadraticLoss_neg] at h₂
  rw [show v+(-l+e) = u by dsimp [e]; abel] at h₁
  change _ ≤ 2*quadraticLoss B v + 4*quadraticLoss B l + _
  rw [hu]
  linarith

private theorem quadraticLoss_le_opNorm (K : Covariance p) (v : Feature p) :
    quadraticLoss K v ≤ ‖K‖ * ‖v‖^2 := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) K
  rw [quadraticLoss, ← Matrix.inner_toEuclideanCLM]
  calc
    _ ≤ ‖v‖ * ‖T v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
    _ = ‖K‖ * ‖v‖^2 := by
      change ‖v‖ * (‖K‖ * ‖v‖) = _; ring
/-- A sample resolvent is a contraction at every design, including on the exceptional event. -/
theorem tikhonovResolvent_bias_uniform (q : ℕ) {r : ℝ} (hr : 0 < r)
    (K : Covariance p) (X : Design n p) (β : Feature p) :
    quadraticLoss K (rotateFeature ((r • (regularizedPopulation (sampleCovariance X) r)⁻¹)^q) β)
      ≤ ‖K‖ * ‖β‖^2 := by
  let A := (r • (regularizedPopulation (sampleCovariance X) r)⁻¹)^q
  have hA : ‖A‖ ≤ 1 := norm_power_le_one (populationResolvent_norm_le_one
    (sampleCovariance_posSemidef X) hr) q
  have hv : ‖rotateFeature A β‖ ≤ ‖β‖ := (Matrix.l2_opNorm_mulVec A β).trans
    ((mul_le_mul_of_nonneg_right hA (norm_nonneg β)).trans_eq (one_mul _))
  exact (quadraticLoss_le_opNorm K (rotateFeature A β)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (norm_nonneg K))

/-- Split the realized prediction bias into the resolvent bias and the discarded response. -/
theorem thresholdTikhonov_bias_split_bound (q : ℕ) {r : ℝ} (hr : 0 < r)
    (a : ℝ) {K : Covariance p} (hK : K.PosSemidef) (X : Design n p) (β : Feature p) :
    quadraticLoss K (spectralBias (thresholdTikhonov q r a) β X) ≤
      2 * quadraticLoss K (rotateFeature ((r • (regularizedPopulation
        (sampleCovariance X) r)⁻¹)^q) β) +
      2 * quadraticLoss K (rotateFeature (cfc (cutoffIncrement q r a) (sampleCovariance X)) β) := by
  let S := sampleCovariance X
  let U := (r • (regularizedPopulation S r)⁻¹)^q
  let H := cfc (cutoffIncrement q r a) S
  have heq : spectralBias (thresholdTikhonov q r a) β X = -(rotateFeature U β +
    rotateFeature H β) := by
    rw [spectralBias, ← neg_sub (1 : Covariance p), tikhonovResidual_split q hr a
      (sampleCovariance_posSemidef X)]
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, WithLp.toLp_neg,
      WithLp.toLp_add, rotateFeature, U, H, S]
  rw [heq, quadraticLoss_neg]
  exact quadraticLoss_add_le hK _ _

/-- On the cutoff comparison event the actual estimator bias separates into
the unthresholded resolvent bias and the inverse-covariance cutoff penalty. -/
theorem thresholdTikhonov_bias_goodEvent (q : ℕ) {r δ a : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {K : Covariance p} (hK : K.PosDef) (X : Design n p) (β : Feature p)
    (hgood : ‖regularizedDeviation K δ X‖ ≤ 1 / 2) :
    quadraticLoss K (spectralBias (thresholdTikhonov q r a) β X) ≤
      2 * quadraticLoss K (rotateFeature ((r • (regularizedPopulation
        (sampleCovariance X) r)⁻¹)^q) β) +
        8 * (a+δ)^2 * quadraticLoss K⁻¹ β := by
  apply (thresholdTikhonov_bias_split_bound q hr a hK.posSemidef X β).trans
  have hc := cutoffIncrement_quadraticLoss_goodEvent (a := a) q hr hδ hK X β hgood
  linarith

/-- Global small-cutoff bound for the alternative high-effective-dimension
case. It also gives zero cutoff cost at zero measurement variance. -/
theorem cutoffIncrement_quadraticLoss_uniform (q : ℕ) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    {S : Covariance p} (hs : S.PosSemidef) (K : Covariance p) (β : Feature p) :
    quadraticLoss K (rotateFeature (cfc (cutoffIncrement q r a) S) β) ≤
      ‖K‖ * (min 1 (q*(a/r)) * ‖β‖)^2 := by
  let H := cfc (cutoffIncrement q r a) S
  have hnorm : ‖rotateFeature H β‖ ≤ min 1 (q*(a/r)) * ‖β‖ :=
    (Matrix.l2_opNorm_mulVec H β).trans (mul_le_mul_of_nonneg_right
      (cutoffIncrement_norm_le q hr ha hs) (norm_nonneg β))
  exact (quadraticLoss_le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (sq_le_sq'
      (by linarith [norm_nonneg (rotateFeature H β)]) hnorm) (norm_nonneg K))

/-- Uniform bound on the realized bias, used on the bad comparison event. -/
theorem thresholdTikhonov_bias_uniform (q : ℕ) {r : ℝ} (hr : 0 < r)
    (a : ℝ) (K : Covariance p) (X : Design n p) (β : Feature p) :
    quadraticLoss K (spectralBias (thresholdTikhonov q r a) β X) ≤ ‖K‖ * ‖β‖^2 := by
  let S := sampleCovariance X
  let R := cfc (fun t => t * thresholdTikhonov q r a t) S - 1
  have h₁ : ‖R‖ ≤ 1 := by
    have hS := (sampleCovariance_posSemidef X).isHermitian.isSelfAdjoint
    change ‖cfc (fun t => t * thresholdTikhonov q r a t) S - 1‖ ≤ 1
    rw [← cfc_const_one ℝ S hS, ← cfc_sub _ _ _ (continuousOn_matrixSpectrum _ _)
      (continuousOn_matrixSpectrum _ _)]
    apply norm_cfc_le zero_le_one
    intro t ht
    have ht₀ := spectrum_nonneg_of_nonneg (sampleCovariance_posSemidef X).nonneg ht
    simp only [thresholdTikhonov_response q hr, Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith [(iteratedTikhonovResponse_mem_unit q hr ht₀).1,
      (iteratedTikhonovResponse_mem_unit q hr ht₀).2]
  have hv : ‖rotateFeature R β‖ ≤ ‖β‖ := by
    apply (Matrix.l2_opNorm_mulVec R β).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (norm_nonneg β)
  exact (quadraticLoss_le_opNorm K (rotateFeature R β)).trans
    (mul_le_mul_of_nonneg_left (sq_le_sq'
      (by linarith [norm_nonneg β, norm_nonneg (rotateFeature R β)]) hv)
      (norm_nonneg K))

end Papers.arxiv_2612_42617
