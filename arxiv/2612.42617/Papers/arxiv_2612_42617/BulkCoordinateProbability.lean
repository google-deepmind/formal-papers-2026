/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianCompanionComparison
public import Papers.arxiv_2612_42617.HeldOutResolventMoments
public import Papers.arxiv_2612_42617.MeasurementResolventTransport
public import Papers.arxiv_2612_42617.BulkWindowMass

/-! # Coordinate resolvent probabilities on the measurement design

The Gaussian fluctuation estimate is for each specified coordinate. Its constants
are common to all coordinates. The trace comparison uses one event for all deletions.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ → ℕ} {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)}
  {c : ℕ → ℝ≥0} {t : ℕ → ℝ} {ν φ : ℝ}

private theorem aspect_nonneg (h : ∀ᶠ n : ℕ in atTop, (p n : ℝ) / n ≤ φ) : 0 ≤ φ := by
  obtain ⟨n, hn⟩ := h.exists
  exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hn

/-- For fixed height and tolerance, the held-out form approaches the full ordinary
Gaussian companion trace in probability, with a common bound for each coordinate. -/
theorem gaussian_bulk_heldOut_isotropic_probability
    (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (haspect : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ φ)
    {z : ℂ} (hz : 0 < z.im) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i : Fin (p n),
      let γ := fun j => 1 + d n j / (c n : ℝ)
      gaussianRows n (1 : Covariance (p n)) {X | 2*u < ‖heldOutQuadratic X γ i z -
        normalizedResolventTrace ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z‖} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ))) + ENNReal.ofReal (2/(n*z.im^2*u^2)) := by
  filter_upwards [gaussian_bulk_leaveOne_isotropic_trace_probability hsc hlim ht hd haspect hz hu,
    (eventually_gt_atTop 0).filter_mono inf_le_left] with n htrace hn
  intro i γ
  let μ := gaussianRows n (1 : Covariance (p n))
  let m := fun X : Design n (p n) => normalizedResolventTrace
    ((deletedWeightedCompanion X γ i).map Complex.ofReal) z
  let w := fun X : Design n (p n) => normalizedResolventTrace
    ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z
  have h₁ : μ {X | u < ‖m X - w X‖} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    apply le_trans _ htrace
    exact measure_mono fun X h => ⟨i, Or.inl h⟩
  have h₂ := heldOutQuadratic_tail hn γ i hz hu
  refine (measure_mono (t := {X | u < ‖m X - w X‖} ∪
    {X | u ≤ ‖heldOutQuadratic X γ i z - m X‖}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  intro X hx
  change 2*u < ‖heldOutQuadratic X γ i z - w X‖ at hx
  by_contra h
  obtain ⟨h₁', h₂'⟩ := not_or.mp h
  change ¬ u < ‖m X - w X‖ at h₁'
  change ¬ u ≤ ‖heldOutQuadratic X γ i z - m X‖ at h₂'
  linarith only [norm_sub_le_norm_sub_add_norm_sub (heldOutQuadratic X γ i z) (m X) (w X),
    le_of_not_gt h₁', lt_of_not_ge h₂', hx]

/-- At −1 the weighted coordinate inverse on the actual rescaled measurement
sample has an explicit upper bound outside a per-coordinate exceptional event. -/
theorem measurement_bulk_negativeCoordinate_probability
    (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (haspect : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ φ) :
    let K := 26 + 72*φ
    let u := 1 / (4*(1+K))
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i : Fin (p n),
      let γ := fun j => 1 + d n j / (c n : ℝ)
      gaussianRows n (diagonal fun j => (c n : ℝ) + d n j) {X |
        4*(1+K) < γ i * ((c n : ℝ)⁻¹ • sampleCovariance X + 1)⁻¹ i i} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ))) + ENNReal.ofReal (2/(n*u^2)) := by
  intro K u
  have hφ := aspect_nonneg haspect
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hbulk : ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), n ∈ instanceBulkIndices d c t :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [gaussian_bulk_leaveOne_negative_trace_lower hsc hlim ht hd haspect,
    hbulk, hd.filter_mono inf_le_left, (eventually_gt_atTop 0).filter_mono inf_le_left]
    with n htrace hindex hdn hn
  intro i γ
  have hc : 0 < (c n : ℝ) := hindex.1
  have hγ : 0 < γ i := by dsimp [γ]; positivity [hdn i]
  let B := {S : Covariance (p n) | 4*(1+K) < γ i * (S+1)⁻¹ i i}
  rw [show gaussianRows n (diagonal fun j => (c n : ℝ) + d n j)
        {X | 4*(1+K) < γ i * ((c n : ℝ)⁻¹ • sampleCovariance X + 1)⁻¹ i i} = _ from
    measurement_rescaledCovariance_event n hc (d n) hdn B
      (measurableSet_lt measurable_const (measurable_negativeCoordinate i (γ i)))]
  let μ := gaussianRows n (1 : Covariance (p n))
  let m := fun X : Design n (p n) => normalizedResolventTrace (deletedWeightedCompanion X γ i) (-1)
  let q := fun X : Design n (p n) => heldOutNegativeQuadratic X γ i
  have h₁ : μ {X | m X < (1/(1+K))/2} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    apply le_trans _ htrace
    exact measure_mono fun X h => ⟨i, h⟩
  have h₂ := heldOutNegativeQuadratic_tail hn γ i hu
  refine (measure_mono (t := {X | m X < (1/(1+K))/2} ∪ {X | u ≤ |q X - m X|}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  intro X hbad
  change 4*(1+K) < γ i * (sampleCovariance (weightedStandardDesign X γ)+1)⁻¹ i i at hbad
  by_contra h
  obtain ⟨h₁', h₂'⟩ := not_or.mp h
  change ¬ m X < (1/(1+K))/2 at h₁'
  change ¬ u ≤ |q X - m X| at h₂'
  have hfloor : 2*u = (1/(1+K))/2 := by
    dsimp [u]
    field_simp [show 1+K ≠ 0 by positivity]
    ring
  have hq : u ≤ q X := by
    linarith only [le_of_not_gt h₁', (abs_lt.mp (lt_of_not_ge h₂')).1, hfloor]
  have hden : u ≤ q X + (γ i)⁻¹ := hq.trans (le_add_of_nonneg_right (inv_nonneg.mpr hγ.le))
  have hschur : γ i * (sampleCovariance (weightedStandardDesign X γ)+1)⁻¹ i i =
      1/(q X + (γ i)⁻¹) := weightedStandardDesign_negativeResolvent X γ i hγ
  rw [hschur] at hbad
  have hup := one_div_le_one_div_of_le hu hden
  simpa [u] using lt_of_lt_of_le hbad hup

private theorem gaussian_bulk_error_small (u : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) + 2/(n*u^2) ≤ 1/4 := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := tendsto_one_div_atTop_nhds_zero_nat.mul_const (2/u^2)
  have hsum : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) + 2/(n*u^2)) atTop (𝓝 0) := by
    convert he.add hp using 1 <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  exact hsum.eventually_le_const (by norm_num)

/-- After the negative estimate, only the complex-coordinate event and the
deterministic height restriction are required by the two-event Poisson argument. -/
theorem measurement_bulk_windowMass_of_complex_event
    (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (haspect : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ φ)
    {E Δ η a : ℝ} (hE : 0 ≤ E) (hΔ : 0 < Δ) (hη : 0 < η) (ha : 0 ≤ a)
    (hsmall : bulkExteriorConstant E Δ * η * (4 * (1 + (26 + 72 * φ))) ≤ a / 2) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i : Fin (p n),
      let γ := 1 + d n i / (c n : ℝ)
      let S := fun X : Design n (p n) => (c n : ℝ)⁻¹ • sampleCovariance X
      let μ := gaussianRows n (diagonal fun j => (c n : ℝ) + d n j)
      ∀ A : Set (Design n (p n)), MeasurableSet A → μ.real Aᶜ ≤ 1/4 →
        (∀ X ∈ A, a ≤ γ * (((S X).map Complex.ofReal - (Complex.mk E η) • 1)⁻¹ i i).im) →
        a*η/(4*γ) ≤ ∫ X, coordinateWindowMass (S X) i (Icc (E-Δ) (E+Δ)) ∂μ := by
  let K := 26+72*φ
  let C := 4*(1+K)
  let u := 1/C
  filter_upwards [measurement_bulk_negativeCoordinate_probability hsc hlim ht hd haspect,
    (gaussian_bulk_error_small u).filter_mono inf_le_left, hd.filter_mono inf_le_left]
    with n hneg hbudget hdn
  intro i γ S μ A hA hPA hP
  have hγ : 0 < γ := by dsimp [γ]; positivity [hdn i]
  have hm : Measurable S := by
    exact (continuous_sampleCovariance.const_smul (c n : ℝ)⁻¹).measurable
  have hS (X) : (S X).PosSemidef := (sampleCovariance_posSemidef X).smul (by positivity)
  let B := {X | γ * (S X + 1)⁻¹ i i ≤ C}
  have hB : MeasurableSet B := measurableSet_le ((measurable_negativeCoordinate
    i γ).comp hm) measurable_const
  have hcomp : Bᶜ = {X | C < γ * (S X + 1)⁻¹ i i} := by ext; simp [B]
  have herr : μ Bᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)) + 2/(n*u^2)) := by
    rw [hcomp, ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    exact hneg i
  have hPB : μ.real Bᶜ ≤ 1/4 := by
    change (μ Bᶜ).toReal ≤ _
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) herr).trans hbudget
  exact expected_coordinateWindowMass_lower_of_events μ hm hS i hE hΔ hη hγ ha hA hB
    (by linarith only [hPA, hPB]) hP (fun _ h => h) hsmall

end Papers.arxiv_2612_42617
