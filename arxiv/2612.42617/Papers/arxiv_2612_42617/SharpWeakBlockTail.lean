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

public import Papers.arxiv_2612_42617.GaussianCutoffAspect
public import Papers.arxiv_2612_42617.GaussianRectangleTransport
public import Papers.arxiv_2612_42617.SharpGaussianNetTail
public import Papers.arxiv_2612_42617.WeakBlockTail

/-! # Gaussian weak-block control at the cutoff used in the paper -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The operator norm of a standard rectangular Gaussian sample covariance
exceeds the paper's threshold with probability at most twice exp(-n/1024). -/
theorem gaussianRows_identity_paper_cutoff (hn : 0 < n) :
    gaussianRows n (1 : Covariance p) {X | (2 + Real.sqrt ((p:ℝ)/n))^2 < ‖sampleCovariance X‖} ≤
      ENNReal.ofReal (2 * Real.exp (-((n:ℝ)/1024))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases htall : p ≤ n
  · have hs : 1 < (2 + Real.sqrt ((p:ℝ)/n))^2 := by
      nlinarith [Real.sqrt_nonneg ((p:ℝ)/n), sq_nonneg (Real.sqrt ((p:ℝ)/n))]
    apply (gaussianRows_unit_net_operator_tail hn hs).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (gaussianCutoff_tall_exponent hn' (Nat.cast_nonneg p)
      (by exact_mod_cast htall))
  · have hnp : n < p := Nat.lt_of_not_ge htall
    have hp := hn.trans hnp
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
    rw [gaussianRows_unit_sampleCovariance_tail_transpose hn hp,
      gaussianCutoff_transpose_scale hn' hp']
    have hs : 1 < (1 + 2*Real.sqrt ((n:ℝ)/p))^2 := by
      have h := Real.sqrt_pos.mpr (div_pos hn' hp')
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)/p))]
    apply (gaussianRows_unit_net_operator_tail hp hs).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (gaussianCutoff_wide_exponent hn' (by exact_mod_cast hnp.le))

/-- Any positive semidefinite population covariance obeys the same bound after
multiplying the cutoff by its operator norm. Singular covariances are included. -/
theorem gaussianRows_sampleCovariance_paper_cutoff (hn : 0 < n) {B : Covariance p}
    (hB : B.PosSemidef) {φ : ℝ} (hp : (p : ℝ) / n ≤ φ) :
    gaussianRows n B {X | ‖B‖ * (2 + Real.sqrt φ)^2 < ‖sampleCovariance X‖} ≤
      ENNReal.ofReal (2 * Real.exp (-((n:ℝ)/1024))) := by
  apply (gaussianRows_sampleCovariance_tail_le_unit n hB _).trans
  refine (measure_mono ?_).trans (gaussianRows_identity_paper_cutoff hn)
  intro X hX
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (Real.sqrt_le_sqrt hp) 2) 2) hX

/-- At every strict paper cutoff the masked weak block fails with exponentially
small probability, uniformly over the spectrum and the measurement noise level. -/
theorem gaussianRows_weakBlock_paper_exponential_tail (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) (hn : 0 < n) {φ b : ℝ} (hp : (p : ℝ) / n ≤ φ) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    let K := observedCovariance (diagonal d) c
    let M := tailMask (strongCoordinates d c)
    gaussianRows n K {X | 0 < c ∧ b*c ≤ ‖M * sampleCovariance X * M‖} ≤
      ENNReal.ofReal (2 * Real.exp (-((n:ℝ)/1024))) := by
  let K := observedCovariance (diagonal d) c
  let M := tailMask (strongCoordinates d c)
  let B := M*K*M
  have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) c
  have hM : Mᵀ = M := diagonal_transpose _
  have hB : B.PosSemidef := by
    simpa only [B, conjTranspose_eq_transpose_of_trivial, hM] using hK.mul_mul_conjTranspose_same M
  have hnorm : ‖B‖ ≤ 2*(c:ℝ) := norm_weak_observedCovariance_le d hd c
  have hmap : (gaussianRows n K).map (transformRows M) = gaussianRows n B := by
    rw [gaussianRows_map_transformRows n M hK, hM]
  have ht := gaussianRows_sampleCovariance_paper_cutoff hn hB hp
  have hset : MeasurableSet {Z : Design n p | ‖B‖*(2+Real.sqrt φ)^2 < ‖sampleCovariance Z‖} :=
    measurableSet_lt measurable_const continuous_sampleCovariance.norm.measurable
  rw [← hmap, Measure.map_apply (continuous_transformRows _).measurable hset] at ht
  refine (measure_mono ?_).trans ht
  intro X hX
  obtain ⟨hc, hgap⟩ := hX
  change ‖B‖*(2+Real.sqrt φ)^2 < ‖sampleCovariance (transformRows M X)‖
  rw [sampleCovariance_transformRows, hM]
  refine lt_of_lt_of_le ?_ hgap
  calc _ ≤ (2*(c:ℝ))*(2+Real.sqrt φ)^2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
       _ = (2*(2+Real.sqrt φ)^2)*c := by ring
       _ < b*c := mul_lt_mul_of_pos_right hb (show 0 < (c:ℝ) from hc)

/-- In the sample-size range of the expected variance proof, the weak-block
tail is absorbed by its existing regularized-covariance remainder. -/
theorem gaussianRows_weakBlock_tail_paper (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) (hn : 0 < n) {φ b : ℝ} (hp : (p : ℝ) / n ≤ φ) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) :
    let K := observedCovariance (diagonal d) c
    let M := tailMask (strongCoordinates d c)
    gaussianRows n K {X | 0 < c ∧ b*c ≤ ‖M * sampleCovariance X * M‖} ≤
      ENNReal.ofReal (Real.exp (-((n:ℝ)/(32*7200^2)))) := by
  apply (gaussianRows_weakBlock_paper_exponential_tail d hd c hn hp hb).trans
  apply ENNReal.ofReal_le_ofReal
  calc 2 * Real.exp (-((n:ℝ)/1024)) ≤ Real.exp 1 * Real.exp (-((n:ℝ)/1024)) :=
         mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
       _ = Real.exp (1 - (n:ℝ)/1024) := by rw [← Real.exp_add]; rfl
       _ ≤ _ := by apply Real.exp_le_exp.mpr; norm_num at hu ⊢; linarith

end Papers.arxiv_2612_42617
