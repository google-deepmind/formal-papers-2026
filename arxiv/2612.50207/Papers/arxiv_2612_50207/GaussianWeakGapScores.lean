/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianWeakGapProjections
public import Papers.arxiv_2612_50207.GaussianExplicitScoreVariances
public import Papers.arxiv_2612_50207.ContinuousScoreLimits
import Mathlib.Tactic

/-! # Fresh-score covariance and squared correlation near the noise edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- In the spherical model the score cross-covariance is ρxy. A bound on the sum of the
two squared signal coefficients therefore bounds the covariance. A positive lower bound
on both variances converts this into a bound on the squared correlation. -/
theorem score_bounds_of_signal_coefficients {V : Matrix (Fin 2) (Fin 2) ℝ}
    {ρ x y D m δ : ℝ} (hρ : |ρ| ≤ 1) (hcov : V 0 1 = ρ*x*y)
    (hδ : 0 < δ) (he : x^2+y^2 < D*√δ) (hm : 0 < m)
    (hx : m ≤ V 0 0) (hy : m ≤ V 1 1) :
    |V 0 1| < (D/2)*√δ ∧ covarianceCorrSq V < ((D/2)^2/m^2)*δ := by
  have hxy : 2 * |V 0 1| ≤ x^2 + y^2 := calc
    2 * |V 0 1| = |ρ| * (2 * (|x| * |y|)) := by rw [hcov, abs_mul, abs_mul]; ring
    _ ≤ 2 * (|x| * |y|) := mul_le_of_le_one_left (by positivity) hρ
    _ ≤ x^2 + y^2 := by nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hc : |V 0 1| < (D/2)*√δ := by linarith only [hxy,he]
  have hsq := sq_lt_sq' (abs_lt.mp hc).1 (abs_lt.mp hc).2
  refine ⟨hc,?_⟩
  calc
    covarianceCorrSq V ≤ (V 0 1)^2/(m*m) := div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos hm hm) (mul_le_mul hx hy hm.le (hm.le.trans hx))
    _ < ((D/2)*√δ)^2/(m*m) := div_lt_div_of_pos_right hsq (mul_pos hm hm)
    _ = ((D/2)^2/m^2)*δ := by rw [mul_pow,Real.sq_sqrt hδ.le]; ring

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- On a compact positive penalty set, the absolute fresh-score covariance is bounded by
C√δ and the fresh-score squared correlation by C'δ wherever the full limiting root lies
within δ/2 of the edge. For every fixed small δ>0 the probability of any violation tends
to zero, jointly for known means, sample centering, and all normalized leading directions. -/
theorem gaussian_paired_weak_gap_score_bounds
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (J n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let V := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let Q := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let W := fun δ ↦ {z ∈ K | fullRootLimit g k ρ z - (candidateEdgeValues g k z).1 ≤ δ/2}
    ∃ C > 0, ∃ C' > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ W δ ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧
        (C*√δ ≤ |V n w 0 1| ∨ C'*δ ≤ Q n w)}) atTop (𝓝 0) := by
  intro dim S V Q W
  obtain ⟨D,hD,δ₀,hδ₀,hproj⟩ := gaussian_paired_weak_gap_signal_projection_bound
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hK hpos
  obtain ⟨a,ha,lower⟩ := exists_pos_le_limitingScoreVariances hg hk hρ hK hpos
  let m := a/2
  have hm : 0 < m := half_pos ha
  have hvar := (gaussian_paired_explicit_score_variances_uniform_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hK (fun _ hz ↦ hpos hz)).1 m hm
  refine ⟨D/2,half_pos hD,(D/2)^2/m^2,by positivity,δ₀,hδ₀,?_⟩
  intro δ hδ
  have hsum := ((hproj δ hδ).1).add hvar
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,z,hz,w,hw,hbad⟩
  let x := (u n).ofLp ⬝ᵥ (w ∘ Sum.inl)
  let y := (v n).ofLp ⬝ᵥ (w ∘ Sum.inr)
  by_cases he : D*√δ ≤ x^2+y^2
  · exact Or.inl ⟨c,z,hz,w,hw,he⟩
  right
  refine ⟨c,z,hz.1,w,hw,?_⟩
  by_contra h
  have hclose : max |V n w 0 0 - explicitScoreVariance false g k ρ z|
      |V n w 1 1 - explicitScoreVariance true g k ρ z| < m := lt_of_not_ge h
  have hf {v t : ℝ} (hlow : a ≤ t) (hvt : |v-t| < m) : m ≤ v := by
    change |v-t| < a/2 at hvt
    change a/2 ≤ v
    linarith only [(abs_lt.mp hvt).1,hlow]
  obtain ⟨hx,hy⟩ := lower z hz.1
  obtain ⟨hc,hq'⟩ := score_bounds_of_signal_coefficients (V := V n w) (x := x) (y := y)
    hρ.le (scoreCovariance_offDiagonal ρ (u n) (v n) w).1 hδ.1 (lt_of_not_ge he) hm
    (hf hx (max_lt_iff.mp hclose).1) (hf hy (max_lt_iff.mp hclose).2)
  exact hbad.elim hc.not_ge hq'.not_ge

end Papers.arxiv_2612_50207.SphericalDesign
