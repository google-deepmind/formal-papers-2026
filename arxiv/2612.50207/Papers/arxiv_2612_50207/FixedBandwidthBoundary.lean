/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedSchurFromGram
public import Papers.arxiv_2612_50207.OutlierCorrectedCovariance
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! # The zero-bandwidth limit of the deterministic correction in Proposition C.4 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator Asymptotics

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- At a level with an integrable inverse kernel, the fixed-bandwidth trace tends to its
boundary value. The integrable majorant also applies when the bandwidth and the gap vanish. -/
theorem fixedBandwidth_integral_tendsto (μ : VectorMeasure ℝ Two) {s : ℝ}
    (hI : μ.Integrable (fun z ↦ (s-z)⁻¹)) :
    Tendsto (fun η : ℝ ↦ -(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)) (𝓝 0)
      (𝓝 (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))) := by
  have atZero (u : ℝ) : smoothedInverseWeight 0 u = u⁻¹ := by
    by_cases hu : u = 0
    · simp [hu]
    · simp only [smoothedInverseWeight, zero_pow (by decide : 2 ≠ 0), add_zero]
      field_simp [hu]
  apply Filter.Tendsto.neg
  apply VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun z : ℝ ↦ ‖(s-z)⁻¹‖)
  · refine .of_forall fun η ↦ Measurable.aestronglyMeasurable ?_
    unfold smoothedInverseWeight
    fun_prop
  · refine .of_forall fun η ↦ .of_forall fun z ↦ ?_
    let u := s-z
    change ‖smoothedInverseWeight η u‖ ≤ ‖u⁻¹‖
    by_cases hu : u = 0
    · simp [hu]
    · rw [← atZero u, smoothedInverseWeight, smoothedInverseWeight, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : 0 < u^2 + η^2),
        zero_pow (by decide : 2 ≠ 0), add_zero, abs_of_pos (sq_pos_of_ne_zero hu)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero hu)
        (le_add_of_nonneg_right (sq_nonneg _))
  · exact hI.norm
  · refine .of_forall fun z ↦ ?_
    by_cases h : s-z = 0
    · simp [h]
    · rw [← atZero (s-z)]
      apply ContinuousAt.tendsto
      unfold smoothedInverseWeight
      exact continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
        (by simpa using pow_ne_zero 2 h)

/-- For any canonical Gaussian weak limit, all sufficiently small fixed bandwidths give
an invertible correction and two positive limiting score variances. These conclusions apply
at the bulk edge, at the detection threshold, and above the edge. -/
theorem canonicalBulk_fixedBandwidth_boundary_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x y ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ) (hρ : |ρ| < 1) :
    let s := fullRootLimit g k ρ (x,y)
    let G := fun η : ℝ ↦ -(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)
    let H := fun η ↦ 1 + G η * dysonCoefficient s
    let V := limitingTrainingScoreCovariance g k ρ (x,y)
    let M := fun η ↦ (H η)⁻¹ * V * ((H η)⁻¹)ᵀ
    Tendsto G (𝓝[>] 0) (𝓝 (fittedSchurTraceLimit g k ρ (x,y))) ∧
      Tendsto M (𝓝[>] 0) (𝓝 (limitingScoreMatrix g k ρ (x,y))) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), IsUnit (H η) ∧ 0 < M η 0 0 ∧ 0 < M η 1 1 := by
  intro s G H V M
  let e := (candidateEdgeValues g k (x,y)).1
  have hs : e ≤ s := (fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx hy).1
  obtain ⟨hsupp, hatom, hIe, _⟩ := canonicalBulk_weightedIntegral_boundary_of_gramLimits
    hGram hEdge hLaw p q hg hk hp hq _ _ tendsto_const_nhds tendsto_const_nhds
      hx hy μ ν hpos htr hw
  have hn : ∀ᵐ z ∂ν, z ≠ e := by simpa [ae_iff, e] using hatom
  have hlt : ∀ᵐ z ∂μ.variation, z < e := by
    apply ae_mono (matrixTrace_variation_le μ ν hpos htr)
    filter_upwards [hsupp,hn] with z hz hne using lt_of_le_of_ne hz hne
  have hIs : μ.Integrable (fun z ↦ (s-z)⁻¹) := by
    apply hIe.mono' (by fun_prop)
    filter_upwards [hlt] with z hz
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hz.le.trans hs)))]
    exact inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_right hs z)
  have hschur := (canonicalBulk_weightedResolventIntegral_eq_schur_of_gramLimits
    hGram hEdge hLaw hFSW p q hg hk hx hy hp hq _ _ tendsto_const_nhds tendsto_const_nhds
      μ ν hpos htr hw).2 s hs
  let G₀ := fittedSchurTraceLimit g k ρ (x,y)
  have heq : -(∫ᵛ z, (s-z)⁻¹ ∂•μ) = G₀ := hschur.2 (fullRootLimit_lt_one hg hk hx hy hρ.le).ne
  have hG : Tendsto G (𝓝[>] 0) (𝓝 G₀) := heq ▸ (fixedBandwidth_integral_tendsto μ hIs).mono_left
    nhdsWithin_le_nhds
  let H₀ : Two := 1 + G₀ * dysonCoefficient s
  have hH : Tendsto H (𝓝[>] 0) (𝓝 H₀) := tendsto_const_nhds.add (hG.mul_const _)
  obtain ⟨hunit,hinv,_⟩ := fittedSchurCorrection_inverse (z := (x,y)) hg hk hx hy hρ
  have hInv : ContinuousAt (Inv.inv : Two → Two) H₀ := by
    obtain ⟨a,ha⟩ : IsUnit H₀ := hunit
    rw [← ha, show (Inv.inv : Two → Two) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
    exact NormedRing.inverse_continuousAt a
  have hA := hInv.tendsto.comp hH
  have hM₀ : H₀⁻¹ * V * (H₀⁻¹)ᵀ = limitingScoreMatrix g k ρ (x,y) := by
    change (1 + G₀ * dysonCoefficient s)⁻¹ * V * ((1 + G₀ * dysonCoefficient s)⁻¹)ᵀ = _
    rw [show (1 + G₀ * dysonCoefficient s)⁻¹ = _ from hinv]
    exact limitingCorrectedScoreCovariance_eq_fresh (z := (x,y)) hg hk hx hy hρ
  have hM : Tendsto M (𝓝[>] 0) (𝓝 (limitingScoreMatrix g k ρ (x,y))) := by
    rw [← hM₀]
    exact (hA.mul_const V).mul (continuous_id.matrix_transpose.tendsto _ |>.comp hA)
  have entry (i : Fin 2) : Tendsto (fun η ↦ M η i i) (𝓝[>] 0)
      (𝓝 (limitingScoreMatrix g k ρ (x,y) i i)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) i)
  exact ⟨hG,hM,(hH.eventually (Units.isOpen.mem_nhds hunit)).and
    (((entry 0).eventually_const_lt (explicitScoreVariance_pos false hg hk hx hy hρ)).and
      ((entry 1).eventually_const_lt (explicitScoreVariance_pos true hg hk hx hy hρ)))⟩

/-- Above the edge, the entire support is separated from the pole. The spectral
integral therefore has a quadratic error bound at every positive bandwidth. -/
theorem fixedBandwidth_integral_sub_le (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    {s e η : ℝ} (hs : e < s) (hη : 0 < η) (hsupp : ∀ᵐ z ∂μ.variation, z ≤ e) :
    ‖(-(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)) - (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))‖ ≤
      η^2 / (s-e)^3 * μ.variation.real univ := by
  let f := fun z ↦ smoothedInverseWeight η (s-z)
  let g := fun z ↦ (s-z)⁻¹
  have h₁ : μ.Integrable f := (integrable_const (1/(2*η))).mono'
    (by dsimp [f, smoothedInverseWeight]; apply Measurable.aestronglyMeasurable; fun_prop)
    (.of_forall fun z ↦ abs_smoothedInverseWeight_le hη (s-z))
  have h₂ : μ.Integrable g := by
    apply (integrable_const (s-e)⁻¹).mono' (by dsimp [g]; fun_prop)
    filter_upwards [hsupp] with z hz
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hz.trans hs.le)))]
    exact inv_anti₀ (sub_pos.mpr hs) (sub_le_sub_left hz s)
  have bound : ∀ᵐ z ∂μ.variation, ‖f z - g z‖ ≤ η^2 / (s-e)^3 := by
    filter_upwards [hsupp] with z hz
    exact abs_smoothedInverseWeight_sub_inv_le η (sub_pos.mpr hs)
      ((sub_le_sub_left hz s).trans (le_abs_self _))
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := Two)) bound
  change ‖(-(∫ᵛ z, f z ∂•μ)) - (-(∫ᵛ z, g z ∂•μ))‖ ≤ _
  rw [neg_sub_neg, norm_sub_rev, ← VectorMeasure.integral_fun_sub h₁ h₂]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.opNorm_lsmul_le

/-- Near an invertible correction with positive variances, covariance and squared
correlation inherit any given order of approximation of the trace matrix. -/
theorem fixedBandwidth_distortion_of_trace_isBigO {G : ℝ → Two} {G₀ E V : Two}
    {r : ℝ → ℝ} {l : Filter ℝ} (ht : Tendsto G l (𝓝 G₀))
    (hr : (fun η ↦ G η - G₀) =O[l] r) (hu : IsUnit (1 + G₀ * E)) :
    let A := fun T : Two ↦ (1 + T * E)⁻¹
    let M := fun T ↦ A T * V * (A T)ᵀ
    0 < M G₀ 0 0 → 0 < M G₀ 1 1 →
      ((fun η ↦ M (G η) - M G₀) =O[l] r) ∧
      ((fun η ↦ covarianceCorrSq (M (G η)) - covarianceCorrSq (M G₀)) =O[l] r) := by
  intro A M hx hy
  have hH : DifferentiableAt ℝ (fun T : Two ↦ 1 + T * E) G₀ :=
    (differentiableAt_const (1 : Two)).add (differentiableAt_id.mul_const _)
  have hInv : DifferentiableAt ℝ (Inv.inv : Two → Two) (1 + G₀ * E) := by
    rw [show (Inv.inv : Two → Two) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticOnNhd_inverse (𝕜 := ℝ) _ hu).differentiableAt
  have hA : DifferentiableAt ℝ A G₀ := hInv.comp G₀ hH
  have hT : Differentiable ℝ (transpose : Two → Two) :=
    (transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap.differentiable
  have hM : DifferentiableAt ℝ M G₀ := (hA.mul_const V).mul (hT.differentiableAt.comp _ hA)
  have hentry (i j : Fin 2) : DifferentiableAt ℝ (fun T ↦ M T i j) G₀ :=
    ((entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt).comp _ hM
  have hden := (hentry 0 0).mul (hentry 1 1)
  have hinv : DifferentiableAt ℝ (fun v : ℝ ↦ v⁻¹) (M G₀ 0 0 * M G₀ 1 1) :=
    (hasDerivAt_inv (mul_ne_zero hx.ne' hy.ne')).differentiableAt
  have hQ : DifferentiableAt ℝ (fun T ↦ covarianceCorrSq (M T)) G₀ := by
    unfold covarianceCorrSq
    simp only [div_eq_mul_inv]
    exact ((hentry 0 1).pow 2).mul (hinv.comp G₀ hden)
  exact ⟨(hM.isBigO_sub.comp_tendsto ht).trans hr, (hQ.isBigO_sub.comp_tendsto ht).trans hr⟩

/-- The separated-root clause of Proposition C.4 for a prescribed canonical Gaussian
weak measure. The constant in the quadratic rate can depend on the positive separation. -/
theorem canonicalBulk_fixedBandwidth_separated_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x y ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ) (hρ : |ρ| < 1)
    (hs : (candidateEdgeValues g k (x,y)).1 < fullRootLimit g k ρ (x,y)) :
    let s := fullRootLimit g k ρ (x,y)
    let G := fun η : ℝ ↦ -(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)
    let A := fun η ↦ (1 + G η * dysonCoefficient s)⁻¹
    let M := fun η ↦ A η * limitingTrainingScoreCovariance g k ρ (x,y) * (A η)ᵀ
    ((fun η ↦ M η - limitingScoreMatrix g k ρ (x,y)) =O[𝓝[>] 0] fun η : ℝ ↦ η^2) ∧
      ((fun η ↦ covarianceCorrSq (M η) - limitingScoreCorrSq g k ρ (x,y)) =O[𝓝[>] 0]
        fun η : ℝ ↦ η^2) := by
  intro s G A M
  let e := (candidateEdgeValues g k (x,y)).1
  let G₀ := fittedSchurTraceLimit g k ρ (x,y)
  let E := dysonCoefficient s
  let V := limitingTrainingScoreCovariance g k ρ (x,y)
  have hvar := matrixTrace_variation_le μ ν hpos htr
  let _ : IsFiniteMeasure μ.variation := isFiniteMeasure_of_le ν hvar
  have hsupp := (canonicalBulk_weightedIntegral_boundary_of_gramLimits hGram hEdge hLaw p q
    hg hk hp hq _ _ tendsto_const_nhds tendsto_const_nhds hx hy μ ν hpos htr hw).1
  have schur := (canonicalBulk_weightedResolventIntegral_eq_schur_of_gramLimits
    hGram hEdge hLaw hFSW p q hg hk hx hy hp hq _ _ tendsto_const_nhds tendsto_const_nhds
      μ ν hpos htr hw).2 s hs.le
  have hval : -(∫ᵛ z, (s-z)⁻¹ ∂•μ) = G₀ := schur.2 (fullRootLimit_lt_one hg hk hx hy hρ.le).ne
  have hr : (fun η ↦ G η - G₀) =O[𝓝[>] 0] (fun η : ℝ ↦ η^2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨μ.variation.real univ / (s-e)^3, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη
    have h := fixedBandwidth_integral_sub_le μ hs hη (ae_mono hvar hsupp)
    rw [hval] at h
    change ‖G η - G₀‖ ≤ μ.variation.real univ / (s-e)^3 * ‖η^2‖
    rw [Real.norm_of_nonneg (sq_nonneg η)]
    exact h.trans_eq (show η^2 / (s-e)^3 * μ.variation.real univ = _ by ring)
  have ht := (canonicalBulk_fixedBandwidth_boundary_of_gramLimits hGram hEdge hLaw hFSW p q
    hg hk hx hy hp hq μ ν hpos htr hw hρ).1
  obtain ⟨hu,hA,_⟩ := fittedSchurCorrection_inverse (z := (x,y)) hg hk hx hy hρ
  have hM : (1 + G₀ * E)⁻¹ * V * ((1 + G₀ * E)⁻¹)ᵀ = limitingScoreMatrix g k ρ (x,y) := by
    rw [show (1 + G₀ * E)⁻¹ = _ from hA]
    exact limitingCorrectedScoreCovariance_eq_fresh (z := (x,y)) hg hk hx hy hρ
  let M₀ := (1 + G₀ * E)⁻¹ * V * ((1 + G₀ * E)⁻¹)ᵀ
  have h₀ : M₀ = limitingScoreMatrix g k ρ (x,y) := hM
  have pos₁ : 0 < M₀ 0 0 := by rw [h₀]; exact explicitScoreVariance_pos false hg hk hx hy hρ
  have pos₂ : 0 < M₀ 1 1 := by rw [h₀]; exact explicitScoreVariance_pos true hg hk hx hy hρ
  have pair := fixedBandwidth_distortion_of_trace_isBigO (G := G) (G₀ := G₀)
    (E := E) (V := V) ht hr hu pos₁ pos₂
  change ((fun η ↦ M η - M₀) =O[𝓝[>] 0] fun η : ℝ ↦ η^2) ∧
    ((fun η ↦ covarianceCorrSq (M η) - covarianceCorrSq M₀) =O[𝓝[>] 0] fun η : ℝ ↦ η^2) at pair
  rw [h₀] at pair
  exact pair

end Papers.arxiv_2612_50207.SphericalDesign
