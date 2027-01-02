/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSmoothedFreshCovariance
public import Papers.arxiv_2612_50207.CompactScoreCorrelation
public import Papers.arxiv_2612_50207.NormalizedTraceBounds
import Mathlib.Tactic

/-! # Uniform estimation of the squared correlation of fresh scores in the one-pair model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- One tolerance suffices for all penalties. The root and the limiting score variances
have positive minima, so nearby sample moments use the ratio branch of the estimator. -/
private theorem reported_ratio_close_on_compact {g k ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hρ : |ρ| < 1) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ (s : ℝ) (T H : Two), |s - fullRootLimit g k ρ z| < δ →
      (∀ i j, |T i j - limitingScoreMatrix g k ρ z i j| < δ) → ‖H - T‖ < δ →
      0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 ∧ |reportedCovarianceCorrSq s H - covarianceCorrSq T| < ε := by
  let M := limitingScoreMatrix g k ρ
  have hM : ContinuousOn M K := fun z hz ↦
    (limitingScoreMatrix_continuousAt hg hk (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn hM).isBounded.exists_norm_le
  have hc : ContinuousOn (fullRootLimit g k ρ) K := fun z hz ↦
    (fullRootLimit_continuousAt hg hk (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  have hspos (z) (hz : z ∈ K) : 0 < fullRootLimit g k ρ z :=
    (scalar_dyson_solution hg hk (hpos z hz).1 (hpos z hz).2
      (performanceCoordinate_spec (ρ := ρ) hg hk (hpos z hz).1 (hpos z hz).2).1).1
  obtain ⟨b,hb,hr⟩ := hK.exists_forall_le' hc hspos
  obtain ⟨v,hv,hdiag⟩ := exists_pos_le_limitingScoreVariances hg hk hρ hK (fun z hz ↦ hpos z hz)
  obtain ⟨d,hd,stable⟩ := covarianceCorrSq_stability (half_pos hv) (2+B) hε
  let δ := min (min b (v/2)) (min 1 d)
  have hδ : 0 < δ := lt_min (lt_min hb (half_pos hv)) (lt_min zero_lt_one hd)
  refine ⟨δ,hδ,?_⟩
  intro z hz s T H hs hT hHT
  have hδb : δ ≤ b := (min_le_left ..).trans (min_le_left ..)
  have hδv : δ ≤ v/2 := (min_le_left ..).trans (min_le_right ..)
  have hδ₁ : δ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hδd : δ ≤ d := (min_le_right ..).trans (min_le_right ..)
  have hs' : 0 < s := by linarith only [(abs_lt.mp hs).1, hr z hz, hδb]
  obtain ⟨hx,hy⟩ := hdiag z hz
  change v ≤ M z 0 0 at hx
  change v ≤ M z 1 1 at hy
  have floor (i : Fin 2) (hi : v ≤ M z i i) : v/2 ≤ T i i := by
    have h : |T i i - M z i i| < δ := hT i i
    linarith only [(abs_lt.mp h).1, hi, hδv]
  have hclose := two_opNorm_le_of_entries (T - M z) zero_le_one
    (fun i j ↦ (hT i j).le.trans hδ₁)
  have hbound : ‖T‖ ≤ 2+B := calc
    ‖T‖ = ‖(T - M z) + M z‖ := by rw [sub_add_cancel]
    _ ≤ ‖T - M z‖ + ‖M z‖ := norm_add_le _ _
    _ ≤ 2+B := add_le_add (by simpa only [mul_one] using hclose) (hB _ ⟨z,hz,rfl⟩)
  obtain ⟨hx',hy',hratio⟩ := stable T H hbound (floor 0 hx) (floor 1 hy) (hHT.trans_le hδd)
  have gX := (half_pos (half_pos hv)).trans hx'
  have gY := (half_pos (half_pos hv)).trans hy'
  exact ⟨hs',gX,gY,by rwa [reportedCovarianceCorrSq, ite_eq_left ⟨hs',gX,gY⟩]⟩

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Uniform covariance consistency implies uniform consistency of both squared-correlation
estimates. The limiting root and the two limiting variances are positive on the compact set. -/
theorem gaussian_smoothedCorrSq_uniform_to_fresh_of_covariance
    (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let Aη := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      (smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n))⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let estimate := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCovarianceWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let corrected := fun n c z (ω : Ω n) w ↦ Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ
    let root := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
    let reported := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCorrSqWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let target := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let err := fun n c z (ω : Ω n) w ↦ max |reported n c z ω - target n w|
      |reportedCovarianceCorrSq (root n c z ω) (corrected n c z ω w) - target n w|
    let positive := fun n c z (ω : Ω n) w ↦ 0 < root n c z ω ∧
      0 < estimate n c z ω 0 0 ∧ 0 < estimate n c z ω 1 1 ∧
      0 < corrected n c z ω w 0 0 ∧ 0 < corrected n c z ω w 1 1
    let T := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w, fit n c ω z w ∧
      δ ≤ max ‖estimate n c z ω - T n w‖ ‖corrected n c z ω w - T n w‖}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ (¬positive n c z ω w ∨ ε ≤ err n c z ω w)}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1) := by
  intro dim Z S Aη Vw estimate corrected root reported target fit err positive T hcov
  have hroot := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos).1
  have hfresh := (gaussian_paired_score_limits_uniform_on_compacts hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK (fun z hz ↦ hpos z hz)).1
  have tail (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ (¬positive n c z ω w ∨ ε ≤ err n c z ω w)}) atTop (𝓝 0) := by
    obtain ⟨δ,hδ,close⟩ := reported_ratio_close_on_compact hg hk hρ hK hpos hε
    have total := (hroot δ hδ).add ((hfresh δ hδ).add (hcov δ hδ))
    simp only [add_zero] at total
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total (fun _ ↦ zero_le) ?_
    intro n
    apply (measure_mono ?_).trans ((measure_union_le _ _).trans
      (add_le_add (le_refl _) (measure_union_le _ _)))
    rintro ω ⟨c,z,hz,w,hw,hbad⟩
    by_cases hs : δ ≤ |root n c z ω - fullRootLimit g k ρ z|
    · exact Or.inl ⟨c,z,hz,hs⟩
    right
    by_cases he : ∃ i j, δ ≤ |T n w i j - limitingScoreMatrix g k ρ z i j|
    · exact Or.inl ⟨c,z,hz,w,hw,Or.inl he⟩
    right
    refine ⟨c,z,hz,w,hw,?_⟩
    by_contra! hn
    change max ‖estimate n c z ω - T n w‖ ‖corrected n c z ω w - T n w‖ < δ at hn
    have hT (i j) := lt_of_not_ge (fun h ↦ he ⟨i,j,h⟩)
    have applyRatio := close z hz (root n c z ω) (T n w)
    obtain ⟨hs',hx,hy,hr⟩ := applyRatio (estimate n c z ω) (lt_of_not_ge hs) hT (max_lt_iff.mp hn).1
    obtain ⟨_,hx',hy',hd⟩ := applyRatio (corrected n c z ω w) (lt_of_not_ge hs) hT (max_lt_iff.mp hn).2
    exact hbad.elim (fun h ↦ h ⟨hs',hx,hy,hx',hy'⟩) (max_lt hr hd).not_ge
  refine ⟨tail, ?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail (ε/2) (half_pos hε)) (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  intro ω hsup
  by_contra h
  have bound (c : Bool) (z : K) (w : {w // fit n c ω z.1 w}) :
      err n c z.1 ω w.1 ≤ ε/2 := le_of_not_ge (fun hh ↦ h ⟨c,z.1,z.2,w.1,w.2,Or.inr hh⟩)
  change ε ≤ |⨆ c : Bool, ⨆ z : K, ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1| at hsup
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun w ↦
    (abs_nonneg _).trans (le_max_left _ _))] at hsup
  exact (half_lt_self hε).not_ge (hsup.trans (Real.iSup_le (fun c ↦ Real.iSup_le
    (fun z ↦ Real.iSup_le (bound c z) (half_pos hε).le) (half_pos hε).le) (half_pos hε).le))

/-- The squared correlation conclusion of Theorem 7.1. One probability bound covers
both centerings, all penalties and every normalized leading direction. It applies to
the reported estimator and to the ratio formed with each direction's own training scores.
The root and both pairs of estimated variances are positive on the same event. -/
theorem gaussian_smoothedCorrSq_uniform_to_fresh
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) (hp₁ : ∀ n, 0 < p n)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1) :
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    HasMovingBulkTraceEstimatesOn P X Y hp₁ g k K →
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let Aη := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      (smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n))⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let estimate := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCovarianceWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let corrected := fun n c z (ω : Ω n) w ↦ Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ
    let root := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
    let reported := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCorrSqWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let target := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let err := fun n c z (ω : Ω n) w ↦ max |reported n c z ω - target n w|
      |reportedCovarianceCorrSq (root n c z ω) (corrected n c z ω w) - target n w|
    let positive := fun n c z (ω : Ω n) w ↦ 0 < root n c z ω ∧
      0 < estimate n c z ω 0 0 ∧ 0 < estimate n c z ω 1 1 ∧
      0 < corrected n c z ω w 0 0 ∧ 0 < corrected n c z ω w 1 1
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ (¬positive n c z ω w ∨ ε ≤ err n c z ω w)}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1) := by
  intro X Y hbulk
  apply gaussian_smoothedCorrSq_uniform_to_fresh_of_covariance hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos (η := η)
  exact (gaussian_smoothedCovariance_uniform_to_fresh hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb hbulk).1

end Papers.arxiv_2612_50207.SphericalDesign
