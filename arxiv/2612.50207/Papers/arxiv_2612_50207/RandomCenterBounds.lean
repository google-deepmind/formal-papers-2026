/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PairedCutoffSmoothedTrace
public import Papers.arxiv_2612_50207.FixedOffsetConfinement
import Mathlib.Tactic

/-! # Scalar trace tests and the upper tail of the leading root in Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set WithLp
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Taking the trace in the matrix weak law gives the scalar weak law for the
trace measure. The equality of the limiting integrals identifies that measure. -/
theorem HasRidgeMatrixWeakLimit.trace {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {S : ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ}
    {x y : ℕ → ℝ} {μ : VectorMeasure ℝ Two} {ν : Measure ℝ}
    (h : HasRidgeMatrixWeakLimit P S x y μ)
    (htr : ∀ f : ℝ →ᵇ ℝ, (∫ᵛ z, f z ∂•μ).trace = ∫ z, f z ∂ν) (f : ℝ →ᵇ ℝ) :
    TendsToZeroInProbability P (fun n ω ↦ ridgeEdgeTraceTest n (S n ω) (x n) (y n) f -
      ∫ z, f z ∂ν) := by
  intro δ hδ
  have hnorm (A : Two) : |A.trace| ≤ 2 * ‖A‖ := by
    have hd (i : Fin 2) : |A i i| ≤ ‖A‖ := by
      let v := EuclideanSpace.single i (1 : ℝ)
      let z := toLp 2 (A *ᵥ ofLp v)
      have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have h₂ : ‖z‖ ≤ ‖A‖*‖v‖ := A.l2_opNorm_mulVec v
      simpa [v, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
    rw [Matrix.trace, Fin.sum_univ_two]
    exact (abs_add_le _ _).trans ((add_le_add (hd 0) (hd 1)).trans_eq (two_mul _).symm)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h f (δ/2) (half_pos hδ)) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  change δ ≤ |ridgeEdgeTraceTest n (S n ω) (x n) (y n) f - ∫ z, f z ∂ν| at hω
  rw [← trace_ridgeMatrixTraceTest, ← htr, ← trace_sub] at hω
  change δ/2 ≤ |‖_‖|
  rw [abs_of_nonneg (norm_nonneg _)]
  linarith only [hω.trans (hnorm _)]

/-- Confinement about a random edge converging to e puts the largest root below
e+τ with high probability for every fixed positive τ. -/
theorem leadingRoot_upperTail_of_confinement {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s eₙ : ∀ n, Ω n → ℝ} {e : ℝ} {d : ℕ → ℝ}
    (hconf : IsBoundedInProbabilityAtRate P (fun n ω ↦ s n ω - eₙ n ω) d)
    (hd : Tendsto d atTop (𝓝 0))
    (he : TendsToZeroInProbability P (fun n ω ↦ eₙ n ω - e)) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n ↦ P n {ω | e+τ < s n ω}) atTop (𝓝 0) := by
  let A := fun n ↦ {ω : Ω n | τ/2 < |s n ω - eₙ n ω|}
  let B := fun n ↦ {ω : Ω n | τ/2 ≤ |eₙ n ω - e|}
  have hA : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (A n))).mp
      (hconf.bandwidth (η := fun _ ↦ τ/2) (.of_forall fun _ ↦ half_pos hτ)
        (by simpa only [zero_div] using hd.div_const (τ/2))).1
  have hsum := hA.add (he (τ/2) (half_pos hτ))
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) ?_
  intro n
  apply (measure_mono (t := A n ∪ B n) ?_).trans (measure_union_le _ _)
  intro ω hω
  change e+τ < s n ω at hω
  change τ/2 < |s n ω-eₙ n ω| ∨ τ/2 ≤ |eₙ n ω-e|
  by_contra! hb
  linarith only [hω, (le_abs_self _).trans hb.1, (le_abs_self _).trans_lt hb.2]

end Papers.arxiv_2612_50207
