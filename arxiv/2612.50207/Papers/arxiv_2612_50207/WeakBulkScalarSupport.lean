/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
public import Papers.arxiv_2612_50207.LimitingRidgeEdgeMass
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Support of a weak spectral limit below a deterministic upper edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A weak limit has no mass above the edge when all tests supported strictly above
that edge vanish with probability tending to one. -/
theorem weakBulkScalar_ae_le_of_vanishing_tests (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (Z : ∀ n, Ω n → (ℝ →ᵇ ℝ) → ℝ) {e : ℝ}
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P
      (fun n ω ↦ Z n ω f - ∫ t, f t ∂ν))
    (hzero : ∀ b : ℝ, e < b → ∀ f : ℝ →ᵇ ℝ, (∀ t ≤ b, f t = 0) →
      TendsToZeroInProbability P (fun n ω ↦ Z n ω f)) :
    ∀ᵐ t ∂ν, t ≤ e := by
  have hU (b : ℝ) (hb : e < b) : ∀ᵐ t ∂ν, t ≤ b := by
    let g : C(ℝ, ℝ) := ⟨fun t ↦ max 0 (min 1 (t-b)), by fun_prop⟩
    have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 1 :=
      ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    let f := BoundedContinuousFunction.mkOfBound g 1 (fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [(hg x).1, (hg x).2, (hg y).1, (hg y).2])
    have hz (t : ℝ) (ht : t ≤ b) : f t = 0 := by
      change max 0 (min 1 (t-b)) = 0
      exact max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr ht))
    have hl := tendsto_asymptoticEventFilter P (fun n ω ↦ Z n ω f)
    have _ := asymptoticEventFilter_neBot P
    have hI : (∫ t, f t ∂ν) = 0 := tendsto_nhds_unique ((hl _).mpr (hweak f))
      ((hl 0).mpr (by simpa only [sub_zero] using hzero b hb f hz))
    have hvan := (integral_eq_zero_iff_of_nonneg (fun t ↦ (hg t).1)
      (BoundedContinuousFunction.integrable ν f)).mp hI
    filter_upwards [hvan] with t ht
    change max 0 (min 1 (t-b)) = 0 at ht
    by_contra! h
    exact (lt_of_lt_of_le (lt_min zero_lt_one (sub_pos.mpr h)) (le_max_right ..)).ne' ht
  have hQ (q : ℚ) : ∀ᵐ t ∂ν, e < (q : ℝ) → t ≤ (q : ℝ) := by
    by_cases h : e < (q : ℝ)
    · exact (hU q h).mono fun _ h' _ ↦ h'
    · exact .of_forall fun _ h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr hQ] with t ht
  by_contra! h
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn h
  exact hqt.not_ge (ht q hq)

/-- The upper tail bound for the largest pencil root suffices for support of its
limiting weighted trace law. The exceptional event includes every root index. -/
theorem ridgeEdgeTraceTest_ae_le_of_weakLimit {p q : ℕ → ℕ}
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] {e : ℝ}
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P
      (fun n ω ↦ ridgeEdgeTraceTest n (S n ω) (x n) (y n) f - ∫ t, f t ∂ν))
    (hupper : ∀ b : ℝ, e < b → Tendsto (fun n ↦ P n {ω | ∃ i,
      b < selectedRidgeRoot (x n) (y n) i (S n ω)}) atTop (𝓝 0)) :
    ∀ᵐ t ∂ν, t ≤ e := by
  apply weakBulkScalar_ae_le_of_vanishing_tests P ν _ hweak
  intro b hb f hf ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hupper b hb)
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change ∃ i, b < selectedRidgeRoot (x n) (y n) i (S n ω)
  by_contra! h
  have hZ : ridgeEdgeTraceTest n (S n ω) (x n) (y n) f = 0 := by
    unfold ridgeEdgeTraceTest
    simp only [hf _ (h _), mul_zero, Finset.sum_const_zero]
  change ε ≤ |ridgeEdgeTraceTest n (S n ω) (x n) (y n) f| at hω
  rw [hZ,abs_zero] at hω
  exact hε.not_ge hω

end Papers.arxiv_2612_50207
