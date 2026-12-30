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

public import Papers.arxiv_2612_42617.SharpWeakBlockTail
public import Papers.arxiv_2612_42617.GaussianEffectiveRank

/-! # Finite-sample expected variance at the paper’s cutoff -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem variance_bound_of_weak_tail (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r b : ℝ} (hr : 0 < r) (hn : 0 < n)
    {E L : ℝ} (hL : 0 ≤ L) (hEff : effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r)
    (hscale : 0 < c → c * (eigenvalueCountAt d c : ℝ) ≤ L * r * eigenvalueCountAt d r)
    (hsize : effectiveDimension (observedCovariance (diagonal d) c) r / n ≤ 1 / (32 * 7200 ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) {v : ℝ} (hv : 0 ≤ v) {δ : ℝ≥0∞}
    (hweak : let K := observedCovariance (diagonal d) c
             let M := tailMask (strongCoordinates d c)
             gaussianRows n K {X | 0 < c ∧ b * c ≤ ‖M * sampleCovariance X * M‖} ≤ δ) :
    let K := observedCovariance (diagonal d) c
    (∫⁻ X, ENNReal.ofReal (v / n * (K * cfc (tikhonovVariance q r (b *
      c)) (sampleCovariance X)).trace)
        ∂gaussianRows n K) ≤
      ENNReal.ofReal (v / n) *
        (ENNReal.ofReal (q * (2 * E + L) * eigenvalueCountAt d r) +
          ENNReal.ofReal ((q / r) * K.trace) *
            (ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * 7200 ^ 2)))) +
             δ)) := by
  intro K
  have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) c
  have hreg := covariance_badEvent_le (regularizedDeviation_tail_of_effectiveRank
    gaussianEffectiveRankTail
    (by norm_num) hn hK hr) (by norm_num) hn hsize hu
  have htrace := tikhonovVariance_expected_trace q d hd c hr b hL hEff hscale (gaussianRows n K)
  simp only [ENNReal.ofReal_mul (div_nonneg hv (Nat.cast_nonneg n))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact htrace.trans (by gcongr)

/-- At the conservative cutoff the weak-coordinate exception has probability
at most `exp (-n)`. The scalar `v` is the conditional residual variance. -/
theorem gaussian_tikhonovVariance_bound (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r φ b : ℝ} (hr : 0 < r) (hn : 0 < n) (hp : (p : ℝ) / n ≤ φ) (hb : 52 + 144 * φ ≤ b)
    {E L : ℝ} (hL : 0 ≤ L) (hEff : effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r)
    (hscale : 0 < c → c * (eigenvalueCountAt d c : ℝ) ≤ L * r * eigenvalueCountAt d r)
    (hsize : effectiveDimension (observedCovariance (diagonal d) c) r / n ≤ 1 / (32 * 7200 ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) {v : ℝ} (hv : 0 ≤ v) :
    let K := observedCovariance (diagonal d) c
    (∫⁻ X, ENNReal.ofReal (v / n * (K * cfc (tikhonovVariance q r (b *
      c)) (sampleCovariance X)).trace)
        ∂gaussianRows n K) ≤
      ENNReal.ofReal (v / n) *
        (ENNReal.ofReal (q * (2 * E + L) * eigenvalueCountAt d r) +
          ENNReal.ofReal ((q / r) * K.trace) *
            (ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * 7200 ^ 2)))) +
             ENNReal.ofReal (Real.exp (-(n : ℝ))))) := by
  exact variance_bound_of_weak_tail q d hd c hr hn hL hEff hscale hsize hu hv
    (gaussianRows_weakBlock_tail d hd c hn hp hb)

/-- At every cutoff above the paper's threshold, the regularization and
weak-coordinate exceptions each cost at most `exp (-n / (32 * 7200²))`. -/
theorem gaussian_tikhonovVariance_bound_paper (q : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r φ b : ℝ} (hr : 0 < r) (hn : 0 < n) (hp : (p : ℝ) / n ≤ φ) (hb :
      2 * (2 + Real.sqrt φ) ^ 2 < b)
    {E L : ℝ} (hL : 0 ≤ L) (hEff : effectiveDimension (diagonal d) r ≤ E * eigenvalueCountAt d r)
    (hscale : 0 < c → c * (eigenvalueCountAt d c : ℝ) ≤ L * r * eigenvalueCountAt d r)
    (hsize : effectiveDimension (observedCovariance (diagonal d) c) r / n ≤ 1 / (32 * 7200 ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) {v : ℝ} (hv : 0 ≤ v) :
    let K := observedCovariance (diagonal d) c
    (∫⁻ X, ENNReal.ofReal (v / n * (K * cfc (tikhonovVariance q r (b *
      c)) (sampleCovariance X)).trace)
        ∂gaussianRows n K) ≤
      ENNReal.ofReal (v / n) *
        (ENNReal.ofReal (q * (2 * E + L) * eigenvalueCountAt d r) +
          ENNReal.ofReal ((q / r) * K.trace) *
            (ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * 7200 ^ 2)))) +
             ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * 7200 ^ 2)))))) := by
  exact variance_bound_of_weak_tail q d hd c hr hn hL hEff hscale hsize hu hv
    (gaussianRows_weakBlock_tail_paper d hd c hn hp hb hu)

end Papers.arxiv_2612_42617
