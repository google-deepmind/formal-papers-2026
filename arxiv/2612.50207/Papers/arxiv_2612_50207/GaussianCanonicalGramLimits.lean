/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRawGramLimits
public import Papers.arxiv_2612_50207.GaussianGramCenteringLimits
public import Papers.arxiv_2612_50207.FanJohnstoneCanonicalOffsets
import Mathlib.Tactic

/-! # The Gaussian Gram limits in the fixed-offset Schur estimate of Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- The uncentered Gram limits still hold when the row count is zero at a finite
number of initial indices, as can happen for the sample contrasts. -/
private theorem rawGramLimits_eventually_pos (hstd : StandardGaussianFeatureGramLimits)
    (m q : ℕ → ℕ) (hm : Tendsto m atTop atTop) {k : ℝ} (hk : 0 < k)
    (hratio : Tendsto (fun i ↦ (q i : ℝ) / m i) atTop (𝓝 k)) :
    let P := fun i ↦ gaussianDesignLaw (m i) (q i)
    TendsToZeroInProbability P (fun i Y ↦ (⨆ j, rowGramSpectrum (m i) Y j) - (1+Real.sqrt k)^2) ∧
    ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun i Y ↦
      (m i : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (m i) Y j) - ∫ s, f s ∂(companionMarchenkoPastur k)) := by
  intro P
  have hpos := hm.eventually (eventually_gt_atTop 0)
  constructor
  · apply tendsToZeroInProbability_of_strictMono_sampleSize hm hpos
    intro φ hφ _ _ hposφ
    exact (gaussianRawGramLimits_of_standard hstd (m ∘ φ) (q ∘ φ) hposφ
      (hm.comp hφ.tendsto_atTop) hk (hratio.comp hφ.tendsto_atTop)).1
  · intro f
    apply tendsToZeroInProbability_of_strictMono_sampleSize hm hpos
    intro φ hφ _ _ hposφ
    exact (gaussianRawGramLimits_of_standard hstd (m ∘ φ) (q ∘ φ) hposφ
      (hm.comp hφ.tendsto_atTop) hk (hratio.comp hφ.tendsto_atTop)).2 f

/-- Under the standard one-view Gaussian feature Gram law, the largest eigenvalue and
the empirical spectral measure of the row Gram matrix have their companion
Marchenko–Pastur limits for both centering conventions, with the original divisor. -/
theorem canonicalGaussianGramLimits_of_standard (hstd : StandardGaussianFeatureGramLimits)
    (N q : ℕ → ℕ) (hn : ∀ i, 0 < N i) (hN : Tendsto N atTop atTop) {k : ℝ} (hk : 0 < k)
    (hratio : Tendsto (fun i ↦ (q i : ℝ) / N i) atTop (𝓝 k)) (c : Bool) :
    let P := fun i ↦ gaussianDesignLaw (N i) (q i)
    let S := fun i (D : Matrix (Fin (N i)) (Fin (q i)) ℝ) ↦
      rowGramSpectrum (N i) (schurObservationProjection (N i) c * D)
    TendsToZeroInProbability P (fun i D ↦ (⨆ j, S i D j) - (1+Real.sqrt k)^2) ∧
      ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun i D ↦
        (N i : ℝ)⁻¹ * ∑ j, f (S i D j) - ∫ s, f s ∂(companionMarchenkoPastur k)) := by
  cases c with
  | false =>
    simpa [schurObservationProjection] using gaussianRawGramLimits_of_standard hstd N q hn hN hk hratio
  | true =>
    obtain ⟨m, rfl⟩ : ∃ m : ℕ → ℕ, N = fun i ↦ m i + 1 := by
      refine ⟨fun i ↦ N i - 1, funext fun i ↦ ?_⟩
      exact (Nat.sub_add_cancel (hn i)).symm
    have hm : Tendsto m atTop atTop := by
      simpa [Function.comp_def] using (tendsto_sub_atTop_nat 1).comp hN
    have hdiv : Tendsto (fun i ↦ (m i : ℝ) / ((m i + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (tendsto_natCast_div_add_atTop (1 : ℝ)).comp hm
    have hratio' : Tendsto (fun i ↦ (q i : ℝ) / m i) atTop (𝓝 k) := by
      have h := hratio.div hdiv one_ne_zero
      rw [div_one] at h
      apply h.congr'
      filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
      change ((q i : ℝ) / ((m i + 1 : ℕ) : ℝ)) / ((m i : ℝ) / ((m i + 1 : ℕ) : ℝ)) = _
      push_cast
      have h₀ : (m i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
      have h₁ : (m i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h₀, h₁]
    have hr := rawGramLimits_eventually_pos hstd m q hm hk hratio'
    simpa only [schurObservationProjection, ite_true] using
      gaussianGram_centered_limits_of_raw hm (sq_nonneg (1+Real.sqrt k))
        (companionMarchenkoPastur k) hr.1 hr.2

namespace SphericalDesign

/-- At either signed offset the smallest Schur eigenvalue has fluctuations of order
`N^(-2/3)` for either centering, assuming only the one-view Gaussian feature Gram law
and the signed regular-edge bound in addition to the model's dimensional hypotheses. -/
theorem canonicalBulk_schurMinEigenvalue_fixedOffset_of_standardGram
    (hstd : StandardGaussianFeatureGramLimits) (hFJ : FanJohnstoneGaussianLeftEdgeEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n : ℝ)/N n) atTop (𝓝 k))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) (z : ℝ) :
    let Y := fun n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let t := fun n D ↦ conditionalSchurOffset (p n) (hn n) (x n) (y n) (hy n) (Y n D) z
    IsBoundedInProbabilityAtRate (fun n ↦ canonicalBulkLaw (N n) (p n) (q n))
      (fun n ω ↦ signedSampleSchurMinEigenvalue (N n)
        (schurObservationProjection (N n) c * (pair n ω).2) (Y n (pair n ω).1)
        (x n) (y n) (hp n) (t n (pair n ω).1) -
        finiteShiftedEdge (p n) (x n)
          (ridgeHatSpectrum (hn n) (y n) (hy n) (Y n (pair n ω).1))
          (t n (pair n ω).1)) (fun n ↦ (N n : ℝ)^(-(2/3 : ℝ))) := by
  have hgram := canonicalGaussianGramLimits_of_standard hstd N q hn hN hk hqRatio
  exact canonicalBulk_schurMinEigenvalue_fixedOffset_of_fanJohnstone hFJ hn hN hp x y hx hy
    hg hk hx₀ hy₀ hpRatio hxlim hylim (fun c ↦ (hgram c).1) (fun c ↦ (hgram c).2) c z

end SphericalDesign
end Papers.arxiv_2612_50207
