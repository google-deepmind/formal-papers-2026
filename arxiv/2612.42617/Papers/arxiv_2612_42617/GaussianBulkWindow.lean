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

public import Papers.arxiv_2612_42617.OrdinaryCompanionBulkEvent
public import Papers.arxiv_2612_42617.CompanionSchurInterior
public import Papers.arxiv_2612_42617.CompanionInterior
public import Papers.arxiv_2612_42617.InstanceMeasurementLower

/-! # Interior coordinate window mass for the Gaussian measurement design -/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- Choose the height and the tolerance at a real interior energy before the
sample size, the covariance, and the population coordinate. -/
private theorem exists_interior_window_height {φ E Δ : ℝ} (hφ : 0 < φ) (hE : 0 < E)
    (hbulk : (1 - Real.sqrt φ) ^ 2 < E ∧ E < (1 + Real.sqrt φ) ^ 2) :
    ∃ a > (0 : ℝ), ∃ η > (0 : ℝ), ∃ u > (0 : ℝ),
      bulkExteriorConstant E Δ * η * (4*(1+(26+72*(φ+1)))) ≤ a/2 ∧
      ∀ q : ℂ, ‖q-companionStieltjesRoot (Complex.mk E η) φ‖ ≤ u →
        ∀ τ ∈ Icc (0:ℝ) 1, a ≤ (-1/((Complex.mk E η)*(q+(τ : ℂ)))).im := by
  have hd := (companion_bulk_discriminant hφ).mpr hbulk
  let m := companionBoundaryRoot E φ
  obtain ⟨a, ha, δ, hδ, hSchur⟩ := companionSchur_interior_lower hE
    (companionBoundaryRoot_im_pos hE hd)
  have hm : ∀ᶠ η in 𝓝[>] (0:ℝ), ‖companionStieltjesRoot (Complex.mk E η) φ-m‖ < δ/2 := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (companionStieltjesRoot_tendsto_boundary hE hφ hd))
        (δ/2) (by positivity)
  have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hheight := hid.eventually_lt_const hδ
  have hsmall : ∀ᶠ η in 𝓝[>] (0:ℝ),
      bulkExteriorConstant E Δ * η * (4*(1+(26+72*(φ+1)))) ≤ a/2 :=
    ((hid.const_mul _).mul_const _).eventually_le_const (by
      rw [mul_zero, zero_mul]
      positivity)
  have hall := ((hm.and hheight).and hsmall).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
  obtain ⟨η, ⟨⟨⟨hne, hdist⟩, hsize⟩, hη⟩⟩ := hall.exists
  refine ⟨a, ha, η, hη, δ/2, by positivity, hsize, ?_⟩
  intro q hq τ hτ
  apply hSchur _ _ _ _ _ hτ
  · have he : Complex.mk E η - (E : ℂ) = (η : ℂ)*Complex.I := by
      rw [Complex.mk_eq_add_mul_I, add_sub_cancel_left]
    simpa [he, Complex.norm_real, abs_of_pos hη] using hdist
  · linarith only [norm_sub_le_norm_sub_add_norm_sub q (companionStieltjesRoot
      (Complex.mk E η) φ) m,
      hq, hne]

/-- The paper's expected coordinate mass lower bound on the rescaled measurement
covariance. The positive constant depends only on the limiting aspect, the
interior energy, and the window width. Any positive width suffices. -/
theorem gaussian_bulk_coordinateWindowMass {φ E Δ : ℝ} (hφ : 0 < φ) (hE : 0 < E)
    (hΔ : 0 < Δ) (hbulk : (1 - Real.sqrt φ) ^ 2 < E ∧ E < (1 + Real.sqrt φ) ^ 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ {p : ℕ → ℕ} {d : (n : ℕ) → Fin (p n) → ℝ}
      {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0} {t : ℕ → ℝ} {ν : ℝ},
      InstancePerturbationScaleControl d θ c t ν → Tendsto t atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 < t n) → (∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) →
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i, a/(1+d n i/(c n : ℝ)) ≤
        ∫ X, coordinateWindowMass ((c n : ℝ)⁻¹ • sampleCovariance X) i (Icc (E-Δ) (E+Δ))
          ∂gaussianRows n (diagonal fun j => (c n : ℝ)+d n j) := by
  obtain ⟨a, ha, η, hη, u, hu, hsize, hscalar⟩ := exists_interior_window_height (Δ := Δ) hφ hE hbulk
  refine ⟨a*η/4, by positivity, ?_⟩
  intro p d θ c t ν hsc hlim ht hd haspect
  have hpos : 0 < (Complex.mk E η).im := hη
  have hcomplex := measurement_bulk_complexCoordinate_event hsc hlim ht hd hφ haspect hpos hu
    (show 0 < (1/4 : ℝ) by norm_num) hscalar
  have hmass := measurement_bulk_windowMass_of_complex_event hsc hlim ht hd
    (haspect.eventually_le_const (show φ < φ+1 by linarith)) hE.le hΔ hη ha.le hsize
  filter_upwards [hcomplex, hmass] with n hc hm
  intro i
  obtain ⟨A, hA, hprob, hP⟩ := hc i
  simpa only [div_div] using hm i A hA hprob hP

/-- Both conclusions of the bulk window lemma on the same interval. Summing
the coordinate lower bounds gives expected trace at least `(a*φ/4)*n`. -/
theorem gaussian_bulk_windowMass {φ E Δ : ℝ} (hφ : 0 < φ) (hE : 0 < E)
    (hΔ : 0 < Δ) (hbulk : (1 - Real.sqrt φ) ^ 2 < E ∧ E < (1 + Real.sqrt φ) ^ 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ {p : ℕ → ℕ} {d : (n : ℕ) → Fin (p n) → ℝ}
      {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0} {t : ℕ → ℝ} {ν : ℝ},
      InstancePerturbationScaleControl d θ c t ν → Tendsto t atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 < t n) → (∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) →
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t),
        HasInstanceWindowMass n (d n) (c n) (Icc (E-Δ) (E+Δ)) a (a*(φ/4)) := by
  obtain ⟨a, ha, hcoord⟩ := gaussian_bulk_coordinateWindowMass hφ hE hΔ hbulk
  refine ⟨a, ha, ?_⟩
  intro p d θ c t ν hsc hlim ht hd haspect
  have hcount := haspect.eventually_const_le (show φ/2 < φ by linarith)
  have hsmall := (hlim.rpow_const_nhds_zero (by norm_num : 0 < (1/4 : ℝ))).eventually_le_const
    (show 0 < φ/4 by positivity)
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_inf_principal.mp (hcoord hsc hlim ht hd haspect), hcount, hsmall,
    hd, eventually_gt_atTop 0] with n hc hp hpow hdn hn
  intro hnB
  have hN : φ/2*(n : ℝ) ≤ p n := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hp
  have hD := hnB.2.2.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n))
  apply hasInstanceWindowMass_of_coordinate (d n) hdn hnB.1 measurableSet_Icc ha.le _ (hc hnB)
  linarith only [hN, hD]

end Papers.arxiv_2612_42617
