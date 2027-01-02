/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneCanonicalLaw
public import Papers.arxiv_2612_50207.FanJohnstoneSchurOffsets
import Mathlib.Tactic

/-! # The marginal Schur estimate on the canonical Gaussian sample -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter MeasureTheory Matrix Set
open scoped Topology BoundedContinuousFunction

private theorem boundedRate_comp_measurePreserving {Ω D : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (D n)]
    {P : ∀ n, Measure (Ω n)} {Q : ∀ n, Measure (D n)} [∀ n, IsFiniteMeasure (Q n)]
    {Z : ∀ n, Ω n → D n} (hZ : ∀ n, MeasurePreserving (Z n) (P n) (Q n))
    (S : ∀ n, D n → ℝ) (d : ℕ → ℝ) (hS : IsBoundedInProbabilityAtRate Q S d) :
    IsBoundedInProbabilityAtRate P (fun n ω ↦ S n (Z n ω)) d := by
  intro ε hε
  obtain ⟨M,hM,h⟩ := hS ε hε
  refine ⟨M,hM,h.mono fun n hn ↦ ?_⟩
  let B := {x | M*d n < |S n x|}
  exact (ENNReal.toReal_mono (measure_ne_top (Q n) B) ((hZ n).measure_preimage_le B)).trans hn

/-- The original joint Gaussian row law satisfies the two marginal Schur bounds
at every fixed signed offset, given the Gaussian edge input and the two
second-view Gram limits. Both centering conventions use the original divisor. -/
theorem canonicalBulk_schurMinEigenvalue_fixedOffset_of_fanJohnstone
    (hFJ : FanJohnstoneGaussianLeftEdgeEstimate) {N p q : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let PY := fun n ↦ gaussianDesignLaw (N n) (q n)
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1+Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∀ (c : Bool) (z : ℝ),
      let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
      let t := fun n D ↦ conditionalSchurOffset (p n) (hn n) (x n) (y n) (hy n) (Y c n D) z
      IsBoundedInProbabilityAtRate (fun n ↦ canonicalBulkLaw (N n) (p n) (q n))
        (fun n ω ↦ signedSampleSchurMinEigenvalue (N n)
          (schurObservationProjection (N n) c * (pair n ω).2) (Y c n (pair n ω).1)
          (x n) (y n) (hp n) (t n (pair n ω).1) -
          finiteShiftedEdge (p n) (x n)
            (ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n (pair n ω).1))
            (t n (pair n ω).1)) (fun n ↦ (N n : ℝ)^(-(2/3 : ℝ))) := by
  intro PY Y hmax hweak c z pair t
  have h := schurMinEigenvalue_fixedOffset_of_fanJohnstone hFJ hn hN hp PY x y hx hy
    hg hk hx₀ hy₀ hratio hxlim hylim hmax hweak c z
  exact boundedRate_comp_measurePreserving
    (fun n ↦ canonicalBulkViewPair_measurePreserving (N n) (p n) (q n)) _ _ h

end Papers.arxiv_2612_50207.SphericalDesign
