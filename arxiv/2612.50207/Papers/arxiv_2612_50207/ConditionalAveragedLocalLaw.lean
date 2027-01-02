/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ConditionalSchurFiberTail
public import Papers.arxiv_2612_50207.ConditionalStieltjesMeasurable
public import Papers.arxiv_2612_50207.SchurTraceMeasurable
public import Papers.arxiv_2612_50207.AveragedLocalLawAtSize
import Mathlib.Tactic

/-! # The conditional averaged local law at the empirical Schur edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- Fan–Johnstone's averaged estimate, conditional on the second view. One
measurable second-view event works for both centerings and all choices of the
polynomial error and failure exponents. The first view is independent Gaussian.
The two Gram limits concern the law of the second view alone. -/
theorem ridgeHatConditionalEdge_averagedLocalLaw (hFJ : FanJohnstoneGaussianAveragedEstimate)
    {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    (hp : ∀ n, 0 < p n) (PY : ∀ n, Measure (Matrix (Fin (N n)) (Fin (q n)) ℝ))
    [∀ n, IsProbabilityMeasure (PY n)]
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    let X := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (p n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    let e := fun c n D ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n D)
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1 + Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∃ G : ∀ n, Set (Matrix (Fin (N n)) (Fin (q n)) ℝ),
      (∀ n, MeasurableSet (G n)) ∧ Tendsto (fun n ↦ (PY n).real (G n)ᶜ) atTop (𝓝 0) ∧
      ∀ (c : Bool) (a : ℝ), 0 < a →
      HasAveragedLocalLawAtSizeOn N (fun n ↦ (PY n).prod (gaussianDesignLaw (N n) (p n)))
        (fun n ↦ Prod.fst ⁻¹' G n)
        (fun n ω w ↦ signedSampleSchurNormalizedTrace (N n) (X c n ω.2) (Y c n ω.1)
          (x n) (y n) (e c n ω.1) w)
        (fun n ω w ↦ ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c
          (Y c n ω.1) ((w : ℂ)*Complex.I)) a 1 := by
  intro Y X e hmax hweak
  obtain ⟨G, hm, hgood, htail⟩ := ridgeHatConditionalEdge_typical_conditionalTail hFJ
    hn hN hp PY x y hx hy hg hk hx₀ hy₀ hratio hxlim hylim hmax hweak
  refine ⟨G, hm, hgood, ?_⟩
  intro c a ha ε hε D hD
  filter_upwards [htail c a ε D ha hε hD] with n hFn
  intro w hlow hupp
  have hw : 0 < w := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hn n)) _).trans_le hlow
  have hYm : Measurable (Y c n) := (continuous_const.matrix_mul continuous_id).measurable
  have hXm : Measurable (X c n) := (continuous_const.matrix_mul continuous_id).measurable
  have hem : Measurable (e c n) :=
    (ridgeHatConditionalEdge_measurable (hn n) (hp n) (hx n) (hy n)).comp hYm
  apply prod_restricted_tail_le_of_good_fiber (PY n) (gaussianDesignLaw (N n) (p n)) (hm n)
  · apply measurableSet_lt measurable_const
    apply Measurable.norm
    apply Measurable.sub
    · exact signedSampleSchurNormalizedTrace_measurable (hn n) (x n) (y n) (hy n) _ _ _ w
        (hXm.comp measurable_snd) (hYm.comp measurable_fst) (hem.comp measurable_fst)
    · exact (ridgeHatConditionalStieltjes_measurable (hn n) (hp n) (hx n) (hy n) c w hw).comp
        (hYm.comp measurable_fst)
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · intro y' hy'
    exact hFn y' hy' w hlow hupp

end Papers.arxiv_2612_50207
