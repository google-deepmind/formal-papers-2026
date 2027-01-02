/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianOutlierScoreLimits
public import Papers.arxiv_2612_50207.CompactScoreLimitRatio
public import Papers.arxiv_2612_50207.SeparatedScoreControls
public import Papers.arxiv_2612_50207.CompactFitConvergence
public import Papers.arxiv_2612_50207.SeparatedFitCovariance
public import Papers.arxiv_2612_50207.GaussianPosteriorCoupling
import Mathlib.Tactic

/-! # Uniform fresh-score limits on compact sets above the bulk edge (Proposition A.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- On a compact set where the limiting full root exceeds the bulk edge by a fixed
positive amount, the fresh-score covariance matrix and squared correlation converge
uniformly in probability. The same event covers both centerings and all normalized
leading directions. The second conclusion gives the supremum error for the
cross-covariance and squared correlation. -/
theorem gaussian_paired_score_limits_uniform_of_separated
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (I n)) (μ : ∀ n, EuclideanSpace ℝ (I n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ z ∈ K, d ≤ fullRootLimit g k ρ z - (candidateEdgeValues g k z).1) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (I n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let V := fun n (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let Q := fun n (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let M := limitingScoreMatrix g k ρ
    let qlim := limitingScoreCorrSq g k ρ
    let err := fun n z w ↦ max |V n w 0 1 - M z 0 1| |Q n w - qlim z|
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧
        ((∃ i j, ε ≤ |V n w i j - M z i j|) ∨ ε ≤ |Q n w - qlim z|)}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, err n z w) := by
  intro dim S V Q M qlim err
  let fit := fun c n (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w
  let f := limitingScoreCovariance g k ρ
  obtain ⟨B,hB,hbad⟩ := gaussian_paired_gram_and_gap_on_compact
    P R μ u v hu hv hρ hi hl hg hk hp hq hFSW hK hpos hd hsep
  let bad n := {ω : Ω n | ∃ (c : Bool) (z : ℝ × ℝ), z ∈ K ∧
    (B < ‖S c n ω‖ ∨ leadingRidgeGap (dim n) z.1 z.2 (S c n ω) < d/4)}
  have hmin : ContinuousOn (fun z : ℝ × ℝ ↦ min z.1 z.2) K :=
    (continuous_fst.min continuous_snd).continuousOn
  obtain ⟨ℓ,hℓ,hfloor⟩ := hK.exists_forall_le' hmin (fun z hz ↦ lt_min (hpos z hz).1 (hpos z hz).2)
  let J := coefficientOuterLipschitzBound B ℓ (d/4)
  have hJ : 0 ≤ J := by dsimp [J,coefficientOuterLipschitzBound]; positivity
  have hcross : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit c n ω z w ∧ ε ≤ |V n w 0 1 - f z|}) atTop (𝓝 0) := by
    apply compact_fit_tail_of_lipschitz P K hK f (fun z hz ↦
      (limitingScoreCovariance_continuousAt hg hk (hpos z hz).1 (hpos z hz).2).continuousWithinAt)
      fit (fun _ n _ w ↦ V n w 0 1) bad (L := 8*J) (by positivity) hbad
    · intro c n ω z hz
      exact ⟨_,selectedRidgeDirection_isNormalizedLeading (S c n ω) (empiricalGram_posSemidef _)
        (dim n) (hpos z hz).1 (hpos z hz).2⟩
    · intro c n ω he z hz y hy w v' hw hv'
      have good (t : ℝ × ℝ) (ht : t ∈ K) :
          ‖S c n ω‖ ≤ B ∧ d/4 ≤ leadingRidgeGap (dim n) t.1 t.2 (S c n ω) :=
        ⟨le_of_not_gt (fun h ↦ he ⟨c,t,ht,Or.inl h⟩), le_of_not_gt (fun h ↦ he ⟨c,t,ht,Or.inr h⟩)⟩
      let H := covariance ρ (u n) (v n)
      have hH : H.PosSemidef := posterior_spherical_covariance_posSemidef (u n) (v n) ρ
        (hu n) (hv n) hρ.le
      have hbound : 4*‖H‖ ≤ 8 := by
        linarith only [show ‖H‖ ≤ 2 from covariance_norm_le_two (u n) (v n) (hu n) (hv n) hρ.le]
      exact (fittedScoreEntry_sub_le_penalty_of_gap (empiricalGram_posSemidef _) hH.isHermitian
        (good z hz).1 hℓ (by positivity : 0 < d/4) (le_min_iff.mp (hfloor z hz))
        (le_min_iff.mp (hfloor y hy)) (good z hz).2 (good y hy).2 hw hv' 0 1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hJ) dist_nonneg)
    · intro z hz ε hε
      have hs : scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z) < ρ^2 := by
        by_contra! h
        have he : fullRootLimit g k ρ z = (candidateEdgeValues g k z).1 := by
          rw [fullRootLimit,performanceCoordinate_eq_stationary h]; rfl
        have h' := hsep z hz
        rw [he,sub_self] at h'
        exact hd.not_ge h'
      have h := (gaussian_paired_score_limits_of_above_threshold hFSW P R μ u v hu hv hρ
        hi hl hg hk (hpos z hz).1 (hpos z hz).2 hp hq hs).2.1 ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      intro n
      apply measure_mono
      rintro ω ⟨c,w,hw,he⟩
      rw [show f z = outlierScoreCovariance g k ρ z from limitingScoreCovariance_of_above_threshold hs] at he
      exact ⟨c,w,hw,Or.inl ⟨0,1,he⟩⟩
  have hvar := (gaussian_paired_explicit_score_variances_uniform_of_fanSunWang hFSW P R μ
    u v hu hv hρ hi hl hg hk hp hq hK hpos).1
  have hmatrix (ε) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit c n ω z w ∧ ∃ i j, ε ≤ |V n w i j - M z i j|}) atTop (𝓝 0) := by
    have h := (hcross ε hε).add (hvar ε hε)
    rw [zero_add] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,w,hw,i,j,he⟩
    fin_cases i <;> fin_cases j
    · exact Or.inr ⟨c,z,hz,w,hw,he.trans (le_max_left _ _)⟩
    · exact Or.inl ⟨c,z,hz,w,hw,he⟩
    · exact Or.inl ⟨c,z,hz,w,hw,he⟩
    · exact Or.inr ⟨c,z,hz,w,hw,he.trans (le_max_right _ _)⟩
  have hall (ε) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit c n ω z w ∧ ((∃ i j, ε ≤ |V n w i j - M z i j|) ∨ ε ≤ |Q n w - qlim z|)}) atTop (𝓝 0) := by
    obtain ⟨δ,hδ,hclose⟩ := limitingScoreCorrSq_stability_on_compact hg hk hρ hK hpos hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmatrix (min ε δ) (lt_min hε hδ)) (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    rintro ω ⟨c,z,hz,w,hw,he⟩
    refine ⟨c,z,hz,w,hw,?_⟩
    rcases he with ⟨i,j,hij⟩ | hq'
    · exact ⟨i,j,(min_le_left ..).trans hij⟩
    · by_contra! hn
      exact hq'.not_gt (hclose z hz (V n w) (fun i j ↦ (hn i j).trans_le (min_le_right ..)))
  refine ⟨hall,?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hall _ (half_pos hε))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω he
  by_contra h
  have bound (c : Bool) (z : K) (w : {w // fit c n ω z w}) : err n z w ≤ ε/2 := by
    apply max_le
    · exact (lt_of_not_ge fun hh ↦ h ⟨c,z,z.2,w,w.2,Or.inl ⟨0,1,hh⟩⟩).le
    · exact (lt_of_not_ge fun hh ↦ h ⟨c,z,z.2,w,w.2,Or.inr hh⟩).le
  change ε ≤ |⨆ c : Bool, ⨆ z : K, ⨆ w : {w // fit c n ω z w}, err n z w| at he
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun w ↦
    (abs_nonneg _).trans (le_max_left _ _))] at he
  exact (half_lt_self hε).not_ge (he.trans (Real.iSup_le (fun c ↦ Real.iSup_le (fun z ↦
    Real.iSup_le (bound c z) (half_pos hε).le) (half_pos hε).le) (half_pos hε).le))

end Papers.arxiv_2612_50207.SphericalDesign
