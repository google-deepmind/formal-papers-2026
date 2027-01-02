/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLargestNoiseRoot
public import Papers.arxiv_2612_50207.ThresholdExteriorSchur
public import Papers.arxiv_2612_50207.PositiveExteriorRootBound
public import Papers.arxiv_2612_50207.RestoredLeadingRootLower
import Mathlib.Tactic

/-! # The full leading ridge root at and below the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- The leading-root conclusion of Proposition A.2 at and below its
penalty-specific threshold. The root is computed from all columns of the
observed data. Both centering conventions use divisor n, and the ratios in
the hypotheses count all coordinates, including the two signal coordinates. -/
theorem gaussian_paired_full_root_tendsto_edge_of_le_critical
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y))) :
    let e := (candidateEdgeValues g k (x,y)).1
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let s := fun c n (ω : Ω n) ↦ selectedRidgeRoot x y (first n)
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    (∀ c, TendsToZeroInProbability P (fun n ω ↦ s c n ω - e)) ∧
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |s c n ω - e|}) atTop (𝓝 0) := by
  intro e first s
  have bulkRatio {d : ℕ → ℕ} {γ : ℝ}
      (h : Tendsto (fun n ↦ ((d n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γ)) :
      Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
      h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  obtain ⟨B,hB⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  have hext := hB hg hk hx hy (bulkRatio hp) (bulkRatio hq)
  have one (c : Bool) : TendsToZeroInProbability P (fun n ω ↦ s c n ω - e) := by
    intro ε hε
    let t := e + ε
    have ht : e < t := lt_add_of_pos_right _ hε
    have hupper := (hext t ht c).2.2.upper_tail_of_posDef
      (exteriorSchur_posDef_of_le_critical hg hk hx hy hsub ht)
      (fun n ↦ IsUnit.of_mul_eq_one_right _ (B.orthogonal n)) hx hy
    have hlower := largestNoiseRoot_lower_tail_of_exterior_traces P (B.noise c) hg hk hx hy
      (bulkRatio hp) (fun a ha ↦ (hext a ha c).1) hε
    have hsum := hlower.add hupper
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let Z := fun ω : Ω n ↦ ccaAnalysisRows (R n) (μ n) c ω
    apply (measure_mono (t := {ω | largestNoiseRoot n (B.noise c n ω) x y ≤ e-ε} ∪
      {ω | ∃ j, t ≤ selectedRidgeRoot x y j (empiricalGram (Z ω))}) ?_).trans (measure_union_le _ _)
    intro ω hω
    change ε ≤ |s c n ω - e| at hω
    rcases le_abs.mp hω with h | h
    · right
      exact ⟨first n, show t ≤ s c n ω by dsimp only [t]; linarith⟩
    · left
      have hle : largestNoiseRoot n (B.noise c n ω) x y ≤ s c n ω :=
        B.largestNoiseRoot_le_full c hn ω hx hy
      change largestNoiseRoot n (B.noise c n ω) x y ≤ e-ε
      linarith
  refine ⟨one, ?_⟩
  intro ε hε
  let bad (c : Bool) (n : ℕ) := {ω : Ω n | ε ≤ |s c n ω - e|}
  have hsum := (one false ε hε).add (one true ε hε)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c
  · exact Or.inl hc
  · exact Or.inr hc

end Papers.arxiv_2612_50207.SphericalDesign
