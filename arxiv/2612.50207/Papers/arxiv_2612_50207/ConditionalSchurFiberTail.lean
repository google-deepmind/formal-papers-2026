/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneAveragedFiber
public import Papers.arxiv_2612_50207.ConditionalTypicalFibers
import Mathlib.Tactic

/-! # A conditional trace bound for every typical second view -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- With probability tending to one in the second view, conditioning on its
realization leaves a Gaussian first view satisfying the averaged local law.
The same Borel event works for both centerings, all widths, and all exponents.
The sample-size cutoff may depend on the exponents. -/
theorem ridgeHatConditionalEdge_typical_conditionalTail (hFJ : FanJohnstoneGaussianAveragedEstimate)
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
      ∀ (c : Bool) (a ε d : ℝ), 0 < a → 0 < ε → 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ D ∈ G n, ∀ w : ℝ, (N n : ℝ)^(-1+a) ≤ w → w ≤ 1 →
        (gaussianDesignLaw (N n) (p n)).real {Z | (N n : ℝ)^ε / ((N n : ℝ)*w) <
          ‖signedSampleSchurNormalizedTrace (N n) (X c n Z) (Y c n D)
              (x n) (y n) (e c n D) w -
            ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c
              (Y c n D) ((w : ℂ)*Complex.I)‖} ≤ (N n : ℝ)^(-d) := by
  intro Y X e hmax hweak
  choose b hb B _hB K hK hregular using fun c ↦
    ridgeHatConditionalEdge_transform_regularity hn hN hp PY x y hx hy hg hk hx₀ hy₀
      hratio hxlim hylim c hmax hweak
  let A := fun c n ↦ {D | ConditionalEdgeTransformRegular (hn n) (p n) (x n) c
    (ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n D)) (b c) (B c) (K c)}
  obtain ⟨G, hm, hgood, hsub⟩ := exists_measurable_common_typical_event PY A hregular
  refine ⟨G, hm, hgood, ?_⟩
  intro c a ε d ha hε hd
  have hF := fanJohnstone_averaged_fixed_design_tail hFJ
    (hi := g+1) (B := B c) (half_pos hg) (hb c) (hK c) ha hε hd
  filter_upwards [hN.eventually hF, hratio.eventually_const_lt (half_lt_self hg),
    hratio.eventually_lt_const (lt_add_one g)] with n hFn hlo hhi
  intro D hD w hlow hupp
  exact hFn (hn n) (hp n) ⟨hlo.le,hhi.le⟩ c D (x n) (y n) (hy n)
    (hsub c n hD) w hlow hupp

end Papers.arxiv_2612_50207
