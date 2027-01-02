/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedLeadingRootLimit
import Mathlib.Tactic

/-! # A lower bound for the Gaussian leading ridge root at moving penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Suppose the penalties converge to a positive pair and the threshold converges
strictly below the corresponding full-root limit. With probability tending to one,
the leading root exceeds this threshold under both centering conventions. -/
theorem gaussian_paired_full_root_above_moving_threshold
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (x y a : ℕ → ℝ) {x₀ y₀ a₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hgap : a₀ < fullRootLimit g k ρ (x₀,y₀)) :
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let L := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) (first n)
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    Tendsto (fun n ↦ P n {ω | ∀ c, a n < L c n ω}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P n {ω | ∃ c, L c n ω ≤ a n}) atTop (𝓝 0) := by
  intro first L
  let s := fullRootLimit g k ρ (x₀,y₀)
  change a₀ < s at hgap
  let δ := (s - a₀)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hgap)
  have cutoff : a₀ < s - δ := by dsimp only [δ]; linarith only [hgap]
  let bad := fun n ↦ {ω : Ω n | ∃ c, L c n ω ≤ a n}
  have hbad : Tendsto (fun n ↦ P n (bad n)) atTop (𝓝 0) := by
    have tail := (gaussian_fittedLeadingRoot_tendsTo_fullRootLimit hFSW P R μ u v hu hv hρ hi hl
      hg hk hp hq x y hx hy hx₀ hy₀).1 δ hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [ha.eventually_lt_const cutoff] with n hn
    apply measure_mono
    rintro ω ⟨c,hω⟩
    refine ⟨c,?_⟩
    change δ ≤ |L c n ω - s|
    exact (show δ ≤ -(L c n ω - s) by linarith only [hn,hω]).trans (neg_le_abs _)
  refine ⟨?_,hbad⟩
  have lower := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) hbad
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds _ (fun _ ↦ prob_le_one)
  intro n
  apply tsub_le_iff_right.mpr
  have un : {ω : Ω n | ∀ c, a n < L c n ω} ∪ bad n = univ := by
    ext ω
    change ((∀ c, a n < L c n ω) ∨ (∃ c, L c n ω ≤ a n)) ↔ True
    simp only [iff_true]
    by_cases h : ∀ c, a n < L c n ω
    · exact Or.inl h
    · exact Or.inr (by simpa only [not_forall, not_lt] using h)
  simpa only [un, measure_univ] using
    measure_union_le (μ := P n) {ω : Ω n | ∀ c, a n < L c n ω} (bad n)

end Papers.arxiv_2612_50207.SphericalDesign
