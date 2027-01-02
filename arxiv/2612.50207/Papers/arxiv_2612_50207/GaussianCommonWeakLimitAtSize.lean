/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.MatrixWeakLimitAtSize
public import Papers.arxiv_2612_50207.GaussianBulkWeakLaw
public import Papers.arxiv_2612_50207.FanJohnstoneCanonicalLaw
public import Papers.arxiv_2612_50207.FanJohnstoneSchurMatrix
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # The common Gaussian weak limit for positive sample sizes -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

/-- The observation-space projection in the conditional Schur argument produces the
same Gram matrix as the raw-row or sample-centered construction in the global weak law. -/
theorem canonicalBulkGram_eq_projectedViews (n p q : ℕ) (c : Bool) (d : CanonicalBulkSample n p q) :
    let pair := canonicalBulkViewPair n p q d
    let Q := schurObservationProjection n c
    canonicalBulkGram n p q c d = bulkGram n (fromCols (Q * pair.2) (Q * pair.1)) := by
  intro pair Q
  cases c
  · simp only [Q, schurObservationProjection, canonicalBulkGram, ccaAnalysisRows,
      Bool.false_eq_true, ite_false, Matrix.one_mul, sub_zero]
    rfl
  · rfl

/-- The same two limiting measures work along every diverging schedule in a fixed
Gaussian experiment indexed by sample size, including schedules with repeated sizes. -/
theorem canonicalBulk_commonWeakLimit_along (p q : ℕ → ℕ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (xn yn : ℕ → ℝ) (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y)) :
    ∃ (μ : VectorMeasure ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (ν : Measure ℝ),
      IsFiniteMeasure ν ∧ (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        let pair := fun n ↦ canonicalBulkViewPair (N n) (p (N n)) (q (N n))
        let S := fun c n ω ↦ bulkGram (N n) (fromCols
          (schurObservationProjection (N n) c * (pair n ω).2)
          (schurObservationProjection (N n) c * (pair n ω).1))
        ∀ c, HasRidgeMatrixWeakLimitAtSize N (fun n ↦ canonicalBulkLaw (N n) (p (N n)) (q (N n)))
          (S c) (xn ∘ N) (yn ∘ N) μ := by
  obtain ⟨μ,ν,hν,hpos,htr,hw⟩ := canonicalBulk_weakLimit p q hg hk hx hy hp hq xn yn hxn hyn
  refine ⟨μ,ν,hν,hpos,htr,?_⟩
  intro N hN pair S c f ε hε
  have shifted := (hw c f ε hε).comp hN
  change Tendsto (fun n ↦ canonicalBulkLaw (N n) (p (N n)) (q (N n))
    {ω | ε ≤ |‖ridgeMatrixTraceTest (N n) (canonicalBulkGram (N n) (p (N n)) (q (N n)) c ω)
      (xn (N n)) (yn (N n)) f - (∫ᵛ z, f z ∂•μ)‖|}) atTop (𝓝 0) at shifted
  simpa only [S, pair, Function.comp_apply, canonicalBulkGram_eq_projectedViews] using shifted

/-- Gaussian views with `n+1` observations satisfy the common weak law used by the random
evaluation level theorem. The dimensions and penalties may be arbitrary sequences indexed
by `n`; the matrix weights always have divisor `n+1`. -/
theorem canonicalBulk_commonWeakLimit_successor (p q : ℕ → ℕ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ) / ((n+1:ℕ):ℝ)) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ) / ((n+1:ℕ):ℝ)) atTop (𝓝 k))
    (xn yn : ℕ → ℝ) (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y)) :
    let N := fun n : ℕ ↦ n+1
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    HasCommonRidgeMatrixWeakLimitAtSize N (fun n ↦ canonicalBulkLaw (N n) (p n) (q n)) S xn yn := by
  intro N pair X Y S
  let extend {α : Type} (f : ℕ → α) : ℕ → α := Nat.rec (f 0) (fun n _ ↦ f n)
  obtain ⟨μ,ν,hν,hpos,htr,hw⟩ := canonicalBulk_weakLimit (extend p) (extend q) hg hk hx hy
    ((tendsto_add_atTop_iff_nat 1).mp hp) ((tendsto_add_atTop_iff_nat 1).mp hq)
    (extend xn) (extend yn) ((tendsto_add_atTop_iff_nat 1).mp hxn)
    ((tendsto_add_atTop_iff_nat 1).mp hyn)
  refine ⟨μ,ν,hν,hpos,htr,?_⟩
  intro c f ε hε
  have shifted := (tendsto_add_atTop_iff_nat 1).mpr (hw c f ε hε)
  change Tendsto (fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    {ω | ε ≤ |‖ridgeMatrixTraceTest (N n) (canonicalBulkGram (N n) (p n) (q n) c ω)
      (xn n) (yn n) f - (∫ᵛ z, f z ∂•μ)‖|}) atTop (𝓝 0) at shifted
  simpa only [canonicalBulkGram_eq_projectedViews, S, X, Y, pair] using shifted

end Papers.arxiv_2612_50207.SphericalDesign
