/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneOffsetRegularity
import Mathlib.Tactic

/-! # The regular conditional edge for the finite Stieltjes transform -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Matrix Set
open scoped Topology BoundedContinuousFunction

/-- Quantitative bounds for the actual signed covariance weights at the manuscript's
empirical center. Sample centering eliminates the weight on the constant observation
direction, shifting its conditional edge to a point in `[-e/n,0]`. -/
def ConditionalEdgeTransformRegular {n : ℕ} (hn : 0 < n) (p : ℕ) (x : ℝ)
    (c : Bool) (h : Fin n → ℝ) (b B K : ℝ) : Prop :=
  let e := finiteConditionalEdge p x h
  let k := effectiveSchurHat c h (schurZeroMode hn h) e
  let r := finiteSchurWeights k e
  let u := finiteSchurCriticalPoint p k e
  let γ := (p : ℝ) / n
  let L := finiteShiftedEdge p x k e
  e ∈ Ioc 0 K ∧ u ∈ Icc b B ∧ (∀ j, |r j| ≤ K ∧ b ≤ 1 + u * r j) ∧
    finiteEdgeEquation r u = γ ∧ -deriv (deriv (finiteEdgeMap γ r)) u ∈ Icc b B ∧
    L ∈ Icc (-(e / n)) 0 ∧ (c = false → L = 0)

/-- Deterministic passage from fixed-design regularity to the scalar transform bounds,
including the displacement of the conditional edge after sample centering. -/
theorem conditionalEdgeTransformRegular_of_fanJohnstone {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {x : ℝ} (hx : 0 < x) (c : Bool) (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j)
    (hzero : c = true → ∃ j, h j = 0) {b B K : ℝ}
    (hreg : FanJohnstoneRegularAt p x c h (schurZeroMode hn h) b B K
      (finiteConditionalEdge p x h)) : ConditionalEdgeTransformRegular hn p x c h b B K := by
  let e := finiteConditionalEdge p x h
  let j := schurZeroMode hn h
  let k := effectiveSchurHat c h j e
  obtain ⟨he, htop, hK, hscalar, hw⟩ := hreg
  obtain ⟨hdom, hu, _, hcurv, _, hden⟩ := hscalar
  have hH : 0 < ⨆ i, h i := (Real.sqrt_pos.mp (he.trans htop))
  have hE : finiteShiftedEdge p x h e = 0 := (finiteConditionalEdge_spec hn hp x hx h hh hH).2.1
  have hmain := (finiteSchurCriticalPoint_spec hn hp k hdom.1 hdom.2).2
  refine ⟨⟨he,hK⟩,hu,fun i ↦ ⟨hw i,(hden i).1⟩,hmain,hcurv,?_,?_⟩
  · cases c with
    | false =>
      change finiteShiftedEdge p x h e ∈ Icc (-(e / n)) 0
      rw [hE]
      exact ⟨neg_nonpos.mpr (div_nonneg he.le (Nat.cast_nonneg n)),le_rfl⟩
    | true =>
      obtain ⟨hlo,hhi⟩ := finiteShiftedEdge_delete_zero_mode hp x h j
        (schurZeroMode_spec hn h (hzero rfl)) he htop
      change finiteShiftedEdge p x (Function.update h j (e^2)) e ∈ Icc (-(e / n)) 0
      constructor <;> linarith
  · rintro rfl
    exact hE

/-- Under the largest and weak Gram spectral limits, the transform has a regular critical
point and the effective shifted edge is within `e/N` of zero with probability tending to
one. The deterministic constants apply to every realization in the same event. -/
theorem ridgeHatConditionalEdge_transform_regularity {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (PY : ∀ n, Measure (Matrix (Fin (N n)) (Fin (q n)) ℝ))
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) (c : Bool) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1 + Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ), ∃ K > (0 : ℝ),
      Tendsto (fun n ↦ PY n {D | ¬ ConditionalEdgeTransformRegular (hn n) (p n) (x n) c
        (ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n D)) b B K}) atTop (𝓝 0) := by
  intro Y hmax hweak
  obtain ⟨b,hb,B,hB,K,hK,hgood⟩ := fanJohnstone_offset_regular hn hN hp PY x y hy hg hk hx₀ hy₀
    hratio hxlim hylim c 0 hmax hweak
  refine ⟨b,hb,B,hB,K,hK,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgood (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro D hbad hregular
  let h := ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n D)
  apply hbad
  apply conditionalEdgeTransformRegular_of_fanJohnstone (hn n) (hp n) (hx n) c h
    (ridgeHatSpectrum_nonneg (hn n) (y n) (hy n) (Y c n D))
  · rintro rfl
    exact centeredRidgeHatSpectrum_exists_zero (hn n) (y n) (hy n) D
  · dsimp only [h, Y]
    simpa only [conditionalSchurOffset, ridgeHatConditionalEdge, zero_mul, add_zero] using hregular

end Papers.arxiv_2612_50207
