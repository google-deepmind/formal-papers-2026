/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCorrectedCovarianceLimit
public import Papers.arxiv_2612_50207.CompactScoreCorrelation
import Mathlib.Tactic

/-! # Fixed-bandwidth covariance and squared correlation in Proposition C.4 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The corrected training covariance of a specified canonical direction. -/
noncomputable def smoothedTraceCovarianceForDirection {n a b : ℕ}
    (ν : ℕ) (dim : 2 ≤ Fintype.card (Fin a ⊕ Fin b)) (x y η : ℝ)
    (Z : Matrix (Fin n) (Fin a ⊕ Fin b) ℝ) (w : (Fin a ⊕ Fin b) → ℝ) : Two :=
  let S := empiricalGram Z
  let A := (smoothedRidgeTraceFactor ν S dim x y η)⁻¹
  let V := scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
  A * V * Aᵀ

/-- At a fixed bandwidth, convergence of the corrected covariance and squared correlation
simultaneously for both centerings and every normalized leading direction. -/
def HasFixedBandwidthDirectionLimit (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Bool → Ω n → Matrix (Fin n) (J n) ℝ) (z : ℝ × ℝ) (η : ℝ) (M : Two) : Prop :=
  let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
  ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w,
    let S := empiricalGram (Z n c ω)
    let root := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) S
    let B := smoothedTraceCovarianceForDirection (bulkRowCount c n) (dim n) z.1 z.2 η (Z n c ω) w
    IsNormalizedLeadingRidgeDirection S (dim n) z w ∧
      (ε ≤ ‖B - M‖ ∨ ε ≤ |reportedCovarianceCorrSq root B - covarianceCorrSq M|)})
    atTop (𝓝 0)

/-- A fixed-bandwidth trace limit determines the corrected covariance for every leading
 direction, including at ties. Positivity of the limiting variances gives the correlation limit. -/
theorem gaussian_fixedBandwidth_directionLimit_of_trace
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2) (η : ℝ) (G : Two) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let s := fullRootLimit g k ρ z
    let T := 1 + G * dysonCoefficient s
    let M := T⁻¹ * limitingTrainingScoreCovariance g k ρ z * (T⁻¹)ᵀ
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤
      ‖smoothedRidgeTraceMatrix n (empiricalGram (Z n c ω)) (dim n) z.1 z.2 η - G‖})
      atTop (𝓝 0)) →
    IsUnit T → 0 < M 0 0 → 0 < M 1 1 →
    HasFixedBandwidthDirectionLimit P Z z η M := by
  intro dim Z s T M hG hunit hₓ hᵧ
  let K : Set (ℝ × ℝ) := {z}
  have hK : IsCompact K := isCompact_singleton
  have hpos : ∀ y ∈ K, 0 < y.1 ∧ 0 < y.2 := by simpa [K] using And.intro hx hy
  let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
  let root := fun n c (y : ℝ × ℝ) (ω : Ω n) ↦
    selectedRidgeRoot y.1 y.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
  let trace := fun n c (y : ℝ × ℝ) (ω : Ω n) ↦
    smoothedRidgeTraceMatrix n (S n c ω) (dim n) y.1 y.2 η
  let H := fun n c (y : ℝ × ℝ) (ω : Ω n) ↦
    smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) y.1 y.2 η
  have hroot := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang
    hFSW P R m u v hu hv hρ hi hl hg hk hp hq hK hpos).1
  have hroots (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c,
      ε ≤ |root n c z ω - s|}) atTop (𝓝 0) := by
    have first (n : ℕ) : ((0 : Fin 2).castLE (dim n)) = ⟨0, by simp⟩ := Fin.ext rfl
    simpa only [K, mem_singleton_iff, exists_eq_left, root, s, S, Z, first] using hroot ε hε
  let traceν := fun n c y (ω : Ω n) ↦ correctionTraceWeight c n • trace n c y ω
  have hν := uniform_trace_scalar_rescaling_tail P K hK trace (fun _ ↦ G) continuousOn_const
    correctionTraceWeight correctionTraceWeight_tendsto_one (fun ε hε ↦ by simpa [K] using hG ε hε)
  have hfactor := uniform_correctionProduct_tail P K hK traceν root (fun _ ↦ G) (fun _ ↦ s)
    continuousOn_const continuousOn_const hν (fun ε hε ↦ by simpa [K] using hroots ε hε)
  have hH (n c y ω) : H n c y ω = 1 + traceν n c y ω * dysonCoefficient (root n c y ω) := by
    simp only [H, smoothedRidgeTraceFactor, smoothedRidgeTraceMatrix_eq_traceWeight,
      deletionScoreMatrix_eq_dysonCoefficient, traceν, trace, root]
  have hinverse := uniform_inverse_tail_on_compact P K hK (fun _ ↦ T) continuousOn_const
    (fun _ _ ↦ hunit) H (fun ε hε ↦ by simpa only [hH] using hfactor ε hε)
  have htraining := (gaussian_trainingScoreCovariance_uniform_on_compact
    hFSW P R m u v hu hv hρ hi hl hg hk hp hq hK hpos).1
  have hfixed := smoothedCovariance_uniform_of_inverse_and_training P Z hK hpos (fun _ ↦ T⁻¹)
    (limitingTrainingScoreCovariance g k ρ) continuousOn_const
    (fun y hy ↦ (limitingTrainingScoreCovariance_continuousAt hg hk
      (hpos y hy).1 (hpos y hy).2).continuousWithinAt) (η := fun _ ↦ η) hinverse htraining
  let estimate := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦
    smoothedTraceCovarianceForDirection (bulkRowCount c n) (dim n) z.1 z.2 η (Z n c ω) w
  have hcov (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c w,
      IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w ∧ ε ≤ ‖estimate n c ω w - M‖})
      atTop (𝓝 0) := by simpa [K, estimate, smoothedTraceCovarianceForDirection, S] using hfixed.2.2 ε hε
  intro ε hε
  have hs : 0 < s :=
    (scalar_dyson_solution hg hk hx hy (performanceCoordinate_spec (ρ := ρ) hg hk hx hy).1).1
  have hm := lt_min hₓ hᵧ
  obtain ⟨δ,hδ,close⟩ := covarianceCorrSq_stability hm ‖M‖ hε
  have bound := lt_min hε hδ
  have tail := (hroots s hs).add (hcov (min ε δ) bound)
  rw [add_zero] at tail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail (fun _ ↦ zero_le) ?_
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,w,hw,bad⟩
  by_cases hr : s ≤ |root n c z ω - s|
  · exact Or.inl ⟨c,hr⟩
  by_cases hc : min ε δ ≤ ‖estimate n c ω w - M‖
  · exact Or.inr ⟨c,w,hw,hc⟩
  obtain ⟨h₁,h₂,hratio⟩ := close M (estimate n c ω w) le_rfl (min_le_left ..) (min_le_right ..)
    ((lt_of_not_ge hc).trans_le (min_le_right ..))
  have hfit : 0 < root n c z ω := by linarith only [(abs_lt.mp (lt_of_not_ge hr)).1]
  have hbranch := And.intro hfit (And.intro ((half_pos hm).trans h₁) ((half_pos hm).trans h₂))
  rcases bad with bc | bad
  · exact (hc ((min_le_left ..).trans bc)).elim
  change ε ≤ |reportedCovarianceCorrSq (root n c z ω) (estimate n c ω w) - covarianceCorrSq M| at bad
  rw [reportedCovarianceCorrSq, ite_eq_left hbranch] at bad
  exact (hratio.not_ge bad).elim

/-- At fixed penalties and bandwidth the fitted trace limit determines the reported covariance
and squared correlation whenever the limiting correction is invertible and both limiting
variances are positive. Each probability statement covers both centering conventions. -/
theorem gaussian_fixedBandwidth_covariance_correlation_of_trace
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2) (η : ℝ) (G : Two) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let s := fullRootLimit g k ρ z
    let T := 1 + G * dysonCoefficient s
    let M := T⁻¹ * limitingTrainingScoreCovariance g k ρ z * (T⁻¹)ᵀ
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤
      ‖smoothedRidgeTraceMatrix n (empiricalGram (Z n c ω)) (dim n) z.1 z.2 η - G‖})
      atTop (𝓝 0)) →
    IsUnit T → 0 < M 0 0 → 0 < M 1 1 →
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤
      ‖smoothedTraceCovarianceWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 η (Z n c ω) - M‖})
      atTop (𝓝 0)) ∧
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤
      |smoothedTraceCorrSqWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 η (Z n c ω)
        - covarianceCorrSq M|}) atTop (𝓝 0) := by
  intro dim Z s T M hG hunit hₓ hᵧ
  have hall := gaussian_fixedBandwidth_directionLimit_of_trace hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq hx hy η G hG hunit hₓ hᵧ
  have both (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c,
      ε ≤ ‖smoothedTraceCovarianceWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 η (Z n c ω) - M‖ ∨
      ε ≤ |smoothedTraceCorrSqWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 η (Z n c ω)
        - covarianceCorrSq M|}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hall ε hε) (fun _ ↦ zero_le) ?_
    intro n
    apply measure_mono
    rintro ω ⟨c,bad⟩
    let S := empiricalGram (Z n c ω)
    let w := selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE (dim n)) S
    refine ⟨c, w, selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _) _ hx hy, ?_⟩
    simpa only [smoothedTraceCorrSqWithDivisor, smoothedTraceCovarianceWithDivisor,
      trainingScoreCovariance_eq_scoreCovariance, smoothedTraceCovarianceForDirection, w, S] using bad
  constructor <;> intro ε hε <;>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (both ε hε) (fun _ ↦ zero_le)
  · exact fun n ↦ measure_mono fun _ ⟨c,h⟩ ↦ ⟨c, Or.inl h⟩
  · exact fun n ↦ measure_mono fun _ ⟨c,h⟩ ↦ ⟨c, Or.inr h⟩

end Papers.arxiv_2612_50207.SphericalDesign
