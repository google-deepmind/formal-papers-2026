/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianProjectedResidue
public import Papers.arxiv_2612_50207.GaussianExplicitScoreVariances
public import Papers.arxiv_2612_50207.OutlierScoreCovariance
public import Papers.arxiv_2612_50207.PositiveOutlierVariance
public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
public import Papers.arxiv_2612_50207.ScoreCorrelationBounds
import Mathlib.Tactic

/-! # Fresh-score covariance and squared correlation at an informative ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem ratio_close_of_entries {a b z ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ δ > 0, ∀ H : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, |H i j - (!![a,z;z,b] : Matrix (Fin 2) (Fin 2) ℝ) i j| < δ) →
      |covarianceCorrSq H - z^2/(a*b)| < ε := by
  let f (v : ℝ × ℝ × ℝ) := v.1 ^ 2 / (v.2.1 * v.2.2)
  have hf : ContinuousAt f (z,a,b) := (continuous_fst.continuousAt.pow 2).div
    ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)).continuousAt
    (mul_ne_zero ha.ne' hb.ne')
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine ⟨δ,hδ,fun H hH ↦ ?_⟩
  have hd : dist (H 0 1,H 0 0,H 1 1) (z,a,b) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hH 0 1,hH 0 0,hH 1 1⟩
  simpa only [f, Real.dist_eq, covarianceCorrSq] using hnear hd

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Above the detection threshold, the fresh-score covariance matrix and squared correlation
converge to the explicit fixed-penalty limits in Proposition A.2. The joint tail covers both
centerings, all four entries, and every normalized leading fit. The last two limits are for
the selected direction under each centering. -/
theorem gaussian_paired_score_limits_of_above_threshold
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
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (I n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let V := fun n (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let Q := fun n (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let a := explicitScoreVariance false g k ρ (x,y)
    let b := explicitScoreVariance true g k ρ (x,y)
    let z := outlierScoreCovariance g k ρ (x,y)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,z;z,b]
    let qlim := z^2/(a*b)
    let sel := fun c n (ω : Ω n) ↦ selectedRidgeDirection x y ((0 : Fin 2).castLE (dim n)) (S c n ω)
    (0 < a ∧ 0 < b ∧ 0 < z ∧ 0 < qlim) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w,
        IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) (x,y) w ∧
          ((∃ i j, ε ≤ |V n w i j - M i j|) ∨ ε ≤ |Q n w - qlim|)}) atTop (𝓝 0)) ∧
      ∀ c, TendsToZeroInProbability P (fun n ω ↦ V n (sel c n ω) 0 1 - z) ∧
        TendsToZeroInProbability P (fun n ω ↦ Q n (sel c n ω) - qlim) := by
  intro dim S V Q a b z M qlim sel
  let fit := fun c n (ω : Ω n) w ↦ IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) (x,y) w
  have hsel c n (ω : Ω n) : fit c n ω (sel c n ω) :=
    selectedRidgeDirection_isNormalizedLeading (S c n ω) (empiricalGram_posSemidef _) (dim n) hx hy
  let l := fun n (w : (I n) → ℝ) ↦
    ![(u n).ofLp ⬝ᵥ (w ∘ Sum.inl), (v n).ofLp ⬝ᵥ (w ∘ Sum.inr)]
  let s := scalarSpectral g k x y (performanceCoordinate g k ρ (x,y))
  let J := outlierSignalSchur g k x y ρ
  let D : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun t ↦ J t i j) s
  obtain ⟨_,_,_,_,h,hn,hker,_⟩ := outlierSignalSchur_simple_zero hg hk hx hy hsup
  let L := (h ⬝ᵥ (D *ᵥ h))⁻¹ • vecMulVec h h
  have hres := (gaussian_paired_projected_residue_of_above_threshold
    hFSW P R μ u v hu hv hρ hi hl hg hk hx hy hp hq hsup h hn hker).2
  have hoff : ρ * L 0 1 = z := outlier_offDiagonal_residue hg hk hx hy hsup h hn hker
  have hz : 0 < z := outlierScoreCovariance_pos hg hk hx hy hsup
  have hvar := (gaussian_paired_explicit_score_variances_uniform_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq (isCompact_singleton (x := (x,y)))
    (fun v hv ↦ by obtain rfl := Set.mem_singleton_iff.mp hv; exact ⟨hx,hy⟩)).1
  have hcov (n) (w : (I n) → ℝ) :
      |V n w 0 1 - z| ≤ |vecMulVec (l n w) (l n w) 0 1 - L 0 1| := by
    have h := (scoreCovariance_offDiagonal ρ (u n) (v n) w).1
    change V n w 0 1 = ρ * l n w 0 * l n w 1 at h
    rw [h,← hoff,mul_assoc,← mul_sub,abs_mul,vecMulVec_apply]
    exact mul_le_of_le_one_left (abs_nonneg _) hρ.le
  have hmatrix (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c w,
      fit c n ω w ∧ ∃ i j, ε ≤ |V n w i j - M i j|}) atTop (𝓝 0) := by
    have hsum := (hres ε hε).add (hvar ε hε)
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,w,hw,i,j,hbad⟩
    fin_cases i <;> fin_cases j
    · exact Or.inr ⟨c,(x,y),Set.mem_singleton _,w,hw,hbad.trans (le_max_left _ _)⟩
    · exact Or.inl ⟨c,w,0,1,hw,hbad.trans (hcov n w)⟩
    · exact Or.inl ⟨c,w,0,1,hw,hbad.trans (hcov n w)⟩
    · exact Or.inr ⟨c,(x,y),Set.mem_singleton _,w,hw,hbad.trans (le_max_right _ _)⟩
  let T n (ω : Ω n) := V n (sel false n ω)
  have hT (n) (ω : Ω n) : (T n ω).PosSemidef :=
    scoreCovariance_posSemidef _ (posterior_spherical_covariance_posSemidef
      (u n) (v n) ρ (hu n) (hv n) hρ.le) _ _
  obtain ⟨ha,hb⟩ := variance_limits_pos_of_nonzero_covariance P T a b z hz.ne' hT (by
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmatrix ε hε) (fun _ ↦ zero_le)
    exact fun n ↦ measure_mono (fun ω hbad ↦ ⟨false,_,hsel false n ω,hbad⟩))
  have hall (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c w, fit c n ω w ∧
      ((∃ i j, ε ≤ |V n w i j - M i j|) ∨ ε ≤ |Q n w - qlim|)}) atTop (𝓝 0) := by
    obtain ⟨δ,hδ,hclose⟩ := ratio_close_of_entries (z := z) ha hb hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmatrix (min ε δ) (lt_min hε hδ)) (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    rintro ω ⟨c,w,hw,hbad⟩
    refine ⟨c,w,hw,?_⟩
    rcases hbad with ⟨i,j,hm⟩ | hq'
    · exact ⟨i,j,(min_le_left ..).trans hm⟩
    · by_contra! hn
      exact hq'.not_gt (hclose (V n w) fun i j ↦ (hn i j).trans_le (min_le_right ..))
  refine ⟨⟨ha,hb,hz,div_pos (sq_pos_of_pos hz) (mul_pos ha hb)⟩,hall,?_⟩
  intro c
  constructor
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hall ε hε) (fun _ ↦ zero_le)
    exact fun n ↦ measure_mono (fun ω he ↦ ⟨c,_,hsel c n ω,Or.inl ⟨0,1,he⟩⟩)
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hall ε hε) (fun _ ↦ zero_le)
    exact fun n ↦ measure_mono (fun ω he ↦ ⟨c,_,hsel c n ω,Or.inr he⟩)

end Papers.arxiv_2612_50207.SphericalDesign
