/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSeparatedScoreLimits
public import Papers.arxiv_2612_50207.GaussianWeakGapScores
public import Papers.arxiv_2612_50207.WeakGapLimitContinuity
import Mathlib.Tactic

/-! # Uniform fresh-score limits on compact penalty sets (Proposition A.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- The fresh-score covariance matrix and squared correlation converge uniformly on every
compact set of positive penalties, including sets crossing the detection threshold. The
probability bound and the supremum error include both centerings, every normalized leading
direction, all four matrix entries, and the squared correlation. -/
theorem gaussian_paired_score_limits_uniform_on_compacts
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
    let M := limitingScoreMatrix g k ρ
    let qlim := limitingScoreCorrSq g k ρ
    let err := fun n z w ↦ max (⨆ i : Fin 2, ⨆ j : Fin 2, |V n w i j - M z i j|)
      |Q n w - qlim z|
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧
        ((∃ i j, ε ≤ |V n w i j - M z i j|) ∨ ε ≤ |Q n w - qlim z|)}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z.1 w}, err n z w) := by
  intro dim S V Q M qlim err
  let fit := fun c n (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w
  let gap := fun z ↦ fullRootLimit g k ρ z - (candidateEdgeValues g k z).1
  have hgap : ContinuousOn gap K := by
    intro z hz
    have he := (candidateEdgeValues_analyticOnNhd hg hk z (hpos hz)).continuousAt.fst
    exact ((fullRootLimit_continuousAt (ρ := ρ) hg hk (hpos hz).1 (hpos hz).2).sub
      he).continuousWithinAt
  have hQ (n) (w : (J n) → ℝ) : 0 ≤ Q n w := by
    change 0 ≤ (V n w 0 1)^2 / (V n w 0 0 * V n w 1 1)
    obtain ⟨hx,hy⟩ := scoreCovariance_diagonal ρ (u n) (v n) w
    exact div_nonneg (sq_nonneg _) (mul_nonneg ((sq_nonneg _).trans_eq hx.symm)
      ((sq_nonneg _).trans_eq hy.symm))
  obtain ⟨C,_,D,_,δ₀,hδ₀,weak⟩ := gaussian_paired_weak_gap_score_bounds
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hK hpos
  -- Choose one offset for each tolerance before taking the sample limit.
  have scores (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit c n ω z w ∧ (ε ≤ |V n w 0 1 - M z 0 1| ∨ ε ≤ |Q n w - qlim z|)}) atTop (𝓝 0) := by
    obtain ⟨d,hd,limits⟩ := limiting_scores_small_of_weak_gap hg hk hρ hK hpos (half_pos hε)
    have hc : ∀ᶠ t : ℝ in 𝓝 0, C * √t < ε/2 :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.eventually_lt_const
        (by simpa using half_pos hε : C * √(0:ℝ) < ε/2)
    have hqsmall : ∀ᶠ t : ℝ in 𝓝 0, D*t < ε/2 :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.eventually_lt_const
        (by simpa using half_pos hε : D*(0:ℝ) < ε/2)
    have near := (gt_mem_nhds hδ₀).and ((gt_mem_nhds hd).and (hc.and hqsmall))
    have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hδ₁,hδd,hC,hD⟩ := (positive.and (near.filter_mono nhdsWithin_le_nhds)).exists
    let L := {z ∈ K | δ/2 ≤ gap z}
    have hL : IsCompact L := hK.of_isClosed_subset
      (hK.isClosed.isClosed_le continuousOn_const hgap) (fun _ hz ↦ hz.1)
    have sep := (gaussian_paired_score_limits_uniform_of_separated hFSW P R μ u v hu hv hρ
      hi hl hg hk hp hq hL (fun _ hz ↦ hpos hz.1) (half_pos hδ) (fun _ hz ↦ hz.2)).1 ε hε
    have both := sep.add (weak δ ⟨hδ,hδ₁⟩)
    rw [zero_add] at both
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both (fun _ ↦ zero_le)
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,w,hw,hbad⟩
    by_cases hsep : δ/2 ≤ gap z
    · exact Or.inl ⟨c,z,⟨hz,hsep⟩,w,hw,hbad.imp (fun he ↦ ⟨0,1,he⟩) id⟩
    have hzδ := (lt_of_not_ge hsep).le
    obtain ⟨hf,hq'⟩ := limits z hz (hzδ.trans ((half_le_self hδ.le).trans hδd.le))
    right
    refine ⟨c,z,⟨hz,hzδ⟩,w,hw,?_⟩
    by_contra h
    obtain ⟨hnc,hnq⟩ := not_or.mp h
    have close {a b : ℝ} (ha : |a| < ε/2) (hb : |b| < ε/2) : |a-b| < ε := by
      have htri := abs_sub_le a 0 b
      simp only [sub_zero,zero_sub,abs_neg] at htri
      linarith only [htri,ha,hb]
    have hc' : |V n w 0 1| < ε/2 := (lt_of_not_ge hnc).trans hC
    have hqabs : |Q n w| < ε/2 := by
      rw [abs_of_nonneg (hQ n w)]
      exact (lt_of_not_ge hnq).trans hD
    exact hbad.elim (close hc' hf).not_ge (close hqabs hq').not_ge
  -- Both variances already converge uniformly on the entire compact set.
  have variances := (gaussian_paired_explicit_score_variances_uniform_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hK (fun _ hz ↦ hpos hz)).1
  have allScores (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit c n ω z w ∧ ((∃ i j, ε ≤ |V n w i j - M z i j|) ∨ ε ≤ |Q n w - qlim z|)})
      atTop (𝓝 0) := by
    have both := (scores ε hε).add (variances ε hε)
    rw [zero_add] at both
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both (fun _ ↦ zero_le)
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,w,hw,he⟩
    rcases he with ⟨i,j,hij⟩ | hq'
    · fin_cases i <;> fin_cases j
      · exact Or.inr ⟨c,z,hz,w,hw,hij.trans (le_max_left _ _)⟩
      · exact Or.inl ⟨c,z,hz,w,hw,Or.inl hij⟩
      · exact Or.inl ⟨c,z,hz,w,hw,Or.inl hij⟩
      · exact Or.inr ⟨c,z,hz,w,hw,hij.trans (le_max_right _ _)⟩
    · exact Or.inl ⟨c,z,hz,w,hw,Or.inr hq'⟩
  refine ⟨allScores,?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (allScores _ (half_pos hε)) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω he
  by_contra h
  have bound (c : Bool) (z : K) (w : {w // fit c n ω z.1 w}) : err n z w ≤ ε/2 := by
    apply max_le
    · exact Real.iSup_le (fun i ↦ Real.iSup_le (fun j ↦ (lt_of_not_ge
        fun hh ↦ h ⟨c,z.1,z.2,w.1,w.2,Or.inl ⟨i,j,hh⟩⟩).le) (half_pos hε).le) (half_pos hε).le
    · exact (lt_of_not_ge fun hh ↦ h ⟨c,z.1,z.2,w.1,w.2,Or.inr hh⟩).le
  change ε ≤ |⨆ c : Bool, ⨆ z : K, ⨆ w : {w // fit c n ω z.1 w}, err n z w| at he
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun w ↦
    (abs_nonneg _).trans (le_max_right _ _))] at he
  exact (half_lt_self hε).not_ge (he.trans (Real.iSup_le (fun c ↦ Real.iSup_le
    (fun z ↦ Real.iSup_le (bound c z) (half_pos hε).le) (half_pos hε).le) (half_pos hε).le))

end Papers.arxiv_2612_50207.SphericalDesign
