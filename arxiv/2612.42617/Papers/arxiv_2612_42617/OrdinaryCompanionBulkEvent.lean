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

public import Papers.arxiv_2612_42617.BulkCoordinateProbability
public import Papers.arxiv_2612_42617.OrdinaryCompanionEquation

/-! # Complex coordinate events at a fixed bulk parameter

The full ordinary trace converges to the companion root. The comparison with
each deleted, weighted quadratic form has constants independent of the chosen
coordinate. Transport through the Schur identity uses the measurement design law.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ → ℕ} {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)}
  {c : ℕ → ℝ≥0} {t : ℕ → ℝ} {ν φ : ℝ}

/-- At a fixed parameter of positive height the held-out forms converge to
the companion root in probability, with one onset for all choices of coordinate. -/
theorem gaussian_bulk_heldOut_root_probability
    (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (hφ : 0 < φ)
    (haspect : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ))
    {z : ℂ} (hz : 0 < z.im) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i : Fin (p n),
      let γ := fun j => 1 + d n j / (c n : ℝ)
      gaussianRows n (1 : Covariance (p n)) {X |
        u < ‖heldOutQuadratic X γ i z - companionStieltjesRoot z φ‖} ≤
        ENNReal.ofReal ε := by
  let v := u/4
  have hv : 0 < v := by dsimp [v]; positivity
  have hcap := haspect.eventually_le_const (show φ < φ+1 by linarith)
  have hlocal := gaussian_bulk_heldOut_isotropic_probability hsc hlim ht hd hcap hz hv
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := tendsto_one_div_atTop_nhds_zero_nat.mul_const (2/(z.im^2*v^2))
  have hsum : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) + 2/(n*z.im^2*v^2)) atTop (𝓝 0) := by
    convert he.add hp using 1 <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hfirst := hsum.eventually_le_const (show 0 < ε/2 by positivity)
  have hsecond := (ordinaryCompanionTransform_probability hφ haspect hz (show 0 <
    u/2 by positivity)).eventually_le_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε/2) by positivity)
  filter_upwards [hlocal,hfirst.filter_mono inf_le_left,hsecond.filter_mono inf_le_left]
    with n hnear herr htrace
  intro i γ
  let μ := gaussianRows n (1 : Covariance (p n))
  let q := fun X : Design n (p n) => heldOutQuadratic X γ i z
  let w := fun X : Design n (p n) => ordinaryCompanionTransform X z
  let m := companionStieltjesRoot z φ
  have h₁ : μ {X | 2*v < ‖q X-w X‖} ≤ ENNReal.ofReal (ε/2) := by
    apply (hnear i).trans
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal herr
  have h₂ : μ {X | u/2 ≤ ‖w X-m‖} ≤ ENNReal.ofReal (ε/2) := htrace
  calc
    _ ≤ μ ({X | 2*v < ‖q X-w X‖} ∪ {X | u/2 ≤ ‖w X-m‖}) := by
      apply measure_mono
      intro X hbad
      change u < ‖q X-m‖ at hbad
      change 2*v < ‖q X-w X‖ ∨ u/2 ≤ ‖w X-m‖
      by_contra! h
      dsimp [v] at h
      linarith [norm_sub_le_norm_sub_add_norm_sub (q X) (w X) m]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- A scalar lower bound near the companion root gives the corresponding
good event on the actual rescaled measurement design for each coordinate. -/
theorem measurement_bulk_complexCoordinate_event
    (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (hφ : 0 < φ)
    (haspect : Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ))
    {z : ℂ} (hz : 0 < z.im) {u ε a : ℝ} (hu : 0 < u) (hε : 0 < ε)
    (hscalar : ∀ q : ℂ, ‖q - companionStieltjesRoot z φ‖ ≤ u →
      ∀ τ ∈ Icc (0 : ℝ) 1, a ≤ (-1 / (z*(q+(τ:ℂ)))).im) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i : Fin (p n),
      let γ := 1 + d n i / (c n : ℝ)
      let S := fun X : Design n (p n) => (c n : ℝ)⁻¹ • sampleCovariance X
      let μ := gaussianRows n (diagonal fun j => (c n : ℝ) + d n j)
      ∃ A : Set (Design n (p n)), MeasurableSet A ∧ μ.real Aᶜ ≤ ε ∧
        ∀ X ∈ A, a ≤ γ * (((S X).map Complex.ofReal - z • 1)⁻¹ i i).im := by
  have hbulk : ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), n ∈ instanceBulkIndices d c t :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [gaussian_bulk_heldOut_root_probability hsc hlim ht hd hφ haspect hz hu hε,
    hbulk,hd.filter_mono inf_le_left] with n hnear hindex hdn
  intro i γ S μ
  have hc : 0 < (c n : ℝ) := hindex.1
  have hγone : 1 ≤ γ := le_add_of_nonneg_right (div_nonneg (hdn i) hc.le)
  have hγ : 0 < γ := zero_lt_one.trans_le hγone
  let B := {V : Covariance (p n) | γ * ((V.map Complex.ofReal - z • 1)⁻¹ i i).im < a}
  have hB : MeasurableSet B :=
    measurableSet_lt (measurable_complexCoordinate i γ z) measurable_const
  have hS : Measurable S := (continuous_sampleCovariance.const_smul (c n : ℝ)⁻¹).measurable
  refine ⟨(S ⁻¹' B)ᶜ,(hB.preimage hS).compl,?_,fun X hX => le_of_not_gt hX⟩
  rw [compl_compl]
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  calc
    μ (S ⁻¹' B) = _ := measurement_rescaledCovariance_event n hc (d n) hdn B hB
    _ ≤ _ := (measure_mono ?_).trans (hnear i)
  intro X hbad
  let g := fun j => 1+d n j/(c n : ℝ)
  let q := heldOutQuadratic X g i z
  change γ * (((sampleCovariance (weightedStandardDesign X g)).map Complex.ofReal -
    z • 1)⁻¹ i i).im < a at hbad
  change u < ‖q-companionStieltjesRoot z φ‖
  by_contra! h
  have hτ : γ⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hγ.le, inv_le_one_of_one_le₀ hγone⟩
  have hlow := hscalar q h γ⁻¹ hτ
  have hschur : (γ : ℂ) * (((sampleCovariance (weightedStandardDesign X g)).map Complex.ofReal -
      z • 1)⁻¹ i i) = -1 / (z*(q+(γ:ℂ)⁻¹)) :=
        weightedStandardDesign_coordinateResolvent X g i hγ z (Or.inl hz.ne')
  rw [Complex.ofReal_inv, ← hschur] at hlow
  exact (not_lt_of_ge hlow) (by simpa [Complex.mul_im] using hbad)

end Papers.arxiv_2612_42617
