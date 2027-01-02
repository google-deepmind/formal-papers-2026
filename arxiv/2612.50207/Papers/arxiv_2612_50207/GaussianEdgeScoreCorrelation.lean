/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianEdgeOverlaps
public import Papers.arxiv_2612_50207.GaussianExplicitScoreVariances
public import Papers.arxiv_2612_50207.PositiveEdgeVariance
import Mathlib.Tactic

/-! # The fresh-score squared correlation at and below the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem small_ratio_of_small_covariance {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) : ∃ δ > 0, ∀ H : Matrix (Fin 2) (Fin 2) ℝ,
      |H 0 1| < δ → max |H 0 0 - a| |H 1 1 - b| < δ → |covarianceCorrSq H| < ε := by
  let f (z : ℝ × ℝ × ℝ) := z.1 ^ 2 / (z.2.1 * z.2.2)
  have h : ContinuousAt f (0, a, b) := (continuous_fst.continuousAt.pow 2).div
    ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)).continuousAt
    (mul_ne_zero ha.ne' hb.ne')
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun H hc hv ↦ ?_⟩
  have hd : dist (H 0 1, H 0 0, H 1 1) (0, a, b) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using
      And.intro hc (max_lt_iff.mp hv)
  simpa only [f, Real.dist_eq, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    covarianceCorrSq] using hh hd

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- At a fixed positive penalty pair, the probability that any normalized leading
fit has fresh-score squared correlation of magnitude at least ε tends to zero for
signals at or below the threshold. This includes every fit at a tie under either
centering. In particular, the selected fit's Q converges to zero in probability. -/
theorem gaussian_paired_scoreCorrSq_vanish_of_le_critical
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (I n)) (μ : ∀ n, EuclideanSpace ℝ (I n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y))) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (I n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let Q := fun n (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w,
      IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) (x,y) w ∧ ε ≤ |Q n w|})
      atTop (𝓝 0)) ∧
      ∀ c, TendsToZeroInProbability P (fun n ω ↦ Q n
        (selectedRidgeDirection x y ((0 : Fin 2).castLE (dim n)) (S c n ω))) := by
  intro dim S Q
  let a := explicitScoreVariance false g k ρ (x,y)
  let b := explicitScoreVariance true g k ρ (x,y)
  have ha : 0 < a := explicitScoreVariance_pos_of_le_critical false hg hk hx hy hsub
  have hb : 0 < b := explicitScoreVariance_pos_of_le_critical true hg hk hx hy hsub
  let V := fun n (w : (I n) → ℝ) ↦
    let H := covariance ρ (u n) (v n)
    scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
  let fit := fun c n (ω : Ω n) w ↦ IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) (x,y) w
  have hvar := (gaussian_paired_explicit_score_variances_uniform_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq (isCompact_singleton (x := (x,y)))
    (fun z hz ↦ by obtain rfl := Set.mem_singleton_iff.mp hz; exact ⟨hx,hy⟩)).1
  have hcov := gaussian_paired_signal_overlaps_and_covariance_vanish_of_le_critical
    hFSW P R μ u v hu hv hρ hi hl hg hk hx hy hp hq hsub
  have tail (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c w,
      fit c n ω w ∧ ε ≤ |Q n w|}) atTop (𝓝 0) := by
    obtain ⟨δ,hδ,hclose⟩ := small_ratio_of_small_covariance ha hb hε
    have hsum := (hcov δ hδ).add (hvar δ hδ)
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,w,hw,hbad⟩
    by_cases hc : δ ≤ |V n w 0 1|
    · exact Or.inl ⟨c,w,hw,Or.inr (Or.inr hc)⟩
    · right
      refine ⟨c,(x,y),Set.mem_singleton _,w,hw,?_⟩
      by_contra! hv
      exact hbad.not_gt (hclose (V n w) (lt_of_not_ge hc) hv)
  refine ⟨tail, ?_⟩
  intro c ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail ε hε) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  exact ⟨c,_,selectedRidgeDirection_isNormalizedLeading (S c n ω)
    (empiricalGram_posSemidef _) (dim n) hx hy,hω⟩

end Papers.arxiv_2612_50207.SphericalDesign
