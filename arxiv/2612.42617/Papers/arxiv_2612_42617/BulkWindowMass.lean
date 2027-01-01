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

public import Papers.arxiv_2612_42617.RegularizedOrder

/-!
# From two resolvent estimates to coordinate spectral mass

At a positive height the Poisson transform detects an interior interval. The
resolvent at −1 controls its exterior contribution, with an explicit constant
independent of the height. All matrix functions below use the actual finite
spectrum, including its zero eigenvalues and their multiplicities.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Imaginary part of the scalar resolvent at E + iη. -/
noncomputable def bulkPoissonKernel (E η u : ℝ) : ℝ := η / ((u - E)^2 + η^2)

/-- A constant for the exterior kernel comparison on [E−Δ,E+Δ]. -/
noncomputable def bulkExteriorConstant (E Δ : ℝ) : ℝ := 1 + (2 + E) / Δ^2

/-- A diagonal entry of the spectral calculus integrates against the finite
coordinate spectral measure with atom weights equal to squared eigenvector entries. -/
theorem coordinate_cfc_eq_spectral_sum {S : Covariance p} (hS : S.IsHermitian)
    (f : ℝ → ℝ) (i : Fin p) :
    (cfc f S) i i = ∑ j, ((hS.eigenvectorUnitary : Covariance p) i j)^2 * f (hS.eigenvalues j) := by
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
  ring

/-- The spectral measure of a real symmetric matrix at the i-th standard basis
vector. Repeated eigenvalues contribute the sum of the corresponding weights. -/
noncomputable def coordinateSpectralMeasure {S : Covariance p} (hS : S.IsHermitian)
    (i : Fin p) : Measure ℝ :=
  ∑ j, ENNReal.ofReal (((hS.eigenvectorUnitary :
    Covariance p) i j)^2) • Measure.dirac (hS.eigenvalues j)

theorem integral_coordinateSpectralMeasure {S : Covariance p} (hS : S.IsHermitian)
    (i : Fin p) (f : ℝ → ℝ) :
    ∫ t, f t ∂(coordinateSpectralMeasure hS i) = (cfc f S) i i := by
  unfold coordinateSpectralMeasure
  rw [integral_finsetSum_measure, coordinate_cfc_eq_spectral_sum hS]
  · simp [integral_dirac, ENNReal.toReal_ofReal, sq_nonneg, smul_eq_mul]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

instance coordinateSpectralMeasure_isProbabilityMeasure {S : Covariance p} (hS : S.IsHermitian)
    (i : Fin p) : IsProbabilityMeasure (coordinateSpectralMeasure hS i) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := integral_coordinateSpectralMeasure hS i (fun _ => 1)
  simpa [cfc_const (1 : ℝ) S hS.isSelfAdjoint, integral_const, smul_eq_mul] using h

/-- The finite Poisson transform is exactly the imaginary part of the ordinary
complex matrix resolvent with the convention (S − (E + iη)I)⁻¹. -/
theorem coordinate_bulkPoisson_eq_resolvent_im {S : Covariance p} (hS : S.IsHermitian)
    (i : Fin p) {E η : ℝ} (hη : 0 < η) :
    (cfc (bulkPoissonKernel E η) S) i i =
      ((S.map Complex.ofReal - (Complex.mk E η) • 1)⁻¹ i i).im := by
  classical
  let U : Covariance p := hS.eigenvectorUnitary
  let d := hS.eigenvalues
  let F : Covariance p →+* Matrix (Fin p) (Fin p) ℂ := Complex.ofRealHom.mapMatrix
  let V := F U
  let W := F Uᵀ
  let z := Complex.mk E η
  let b (j : Fin p) := (d j : ℂ) - z
  have hUV : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hVU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hVW : V * W = 1 := by simp only [V, W, ← map_mul,hUV,map_one]
  have hWV : W * V = 1 := by simp only [V, W, ← map_mul,hVU,map_one]
  have hD : S = U * diagonal d * Uᵀ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hS.spectral_theorem
  have hdiag : F (diagonal d) = diagonal (fun j => (d j : ℂ)) :=
    Matrix.diagonal_map (by simp : (0 : ℝ) = (0 : ℂ))
  have hs : F S = V * diagonal (fun j => (d j : ℂ)) * W := by
    simpa only [V,W,map_mul,hdiag] using congrArg F hD
  have hshift : F S - z • 1 = V * diagonal b * W := by
    calc F S - z • 1 = V * diagonal (fun j => (d j : ℂ)) * W - V * (z • 1) * W := by
           rw [hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVW]
         _ = V * (diagonal (fun j => (d j : ℂ)) - z • 1) * W := by
           rw [Matrix.mul_sub, Matrix.sub_mul]
         _ = _ := by rw [smul_one_eq_diagonal, diagonal_sub]
  have hb (j : Fin p) : b j ≠ 0 := by
    intro hj
    have h := congrArg Complex.im hj
    simp [b, z, hη.ne'] at h
  have hdiagInv : diagonal b * diagonal (fun j => (b j)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hb]
  have hInv : (F S - z • 1)⁻¹ = V * diagonal (fun j => (b j)⁻¹) * W := by
    apply Matrix.inv_eq_right_inv
    rw [hshift]
    calc V * diagonal b * W * (V * diagonal (fun j => (b j)⁻¹) * W)
           = V * diagonal b * (W * V) * diagonal (fun j => (b j)⁻¹) * W := by
               simp only [Matrix.mul_assoc]
         _ = 1 := by rw [hWV,Matrix.mul_one,Matrix.mul_assoc V, hdiagInv,Matrix.mul_one,hVW]
  change _ = ((F S - z • 1)⁻¹ i i).im
  rw [hInv, Matrix.mul_apply, Complex.im_sum, coordinate_cfc_eq_spectral_sum hS]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  change (U i j)^2 * bulkPoissonKernel E η (d j) =
    (((U i j : ℝ) : ℂ) * (b j)⁻¹ * ((U i j : ℝ) : ℂ)).im
  simp [b, z, Complex.mul_im, Complex.inv_im, Complex.normSq_apply,
    bulkPoissonKernel, pow_two, div_eq_mul_inv]
  ring

/-- Off the window the Poisson kernel is dominated by η times the resolvent
kernel at −1, uniformly over the whole nonnegative half-line. -/
theorem bulkPoissonKernel_le_exterior {E Δ η u : ℝ} (hE : 0 ≤ E) (hΔ : 0 < Δ)
    (hη : 0 < η) (hu : 0 ≤ u) (hout : u ∉ Icc (E - Δ) (E + Δ)) :
    bulkPoissonKernel E η u ≤ bulkExteriorConstant E Δ * η * (u+1)⁻¹ := by
  have hd : Δ^2 ≤ (u-E)^2 := by
    by_cases h : E - Δ ≤ u
    · have h' : E + Δ < u := lt_of_not_ge fun h' => hout ⟨h, h'⟩
      nlinarith [sq_nonneg (u-E-Δ), mul_nonneg hΔ.le (show 0 ≤ u-E-Δ by linarith)]
    · have h' : u < E - Δ := lt_of_not_ge h
      nlinarith [sq_nonneg (E-u-Δ), mul_nonneg hΔ.le (show 0 ≤ E-u-Δ by linarith)]
  have hd' : 0 < Δ^2 := sq_pos_of_pos hΔ
  have hC : 0 ≤ bulkExteriorConstant E Δ := by unfold bulkExteriorConstant; positivity
  have hx : 2 + E ≤ ((2 + E) / Δ^2) * (u-E)^2 := by
    calc 2 + E = ((2 + E) / Δ^2) * Δ^2 := (div_mul_cancel₀ _ hd'.ne').symm
         _ ≤ _ := by gcongr
  have hmain : u + 1 ≤ bulkExteriorConstant E Δ * ((u-E)^2 + η^2) := by
    have hp := mul_nonneg hC (sq_nonneg η)
    unfold bulkExteriorConstant at *
    nlinarith [sq_nonneg (u-E-1/2)]
  unfold bulkPoissonKernel
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hmain hη.le]

private theorem bulkPoissonKernel_le_inv {E u η : ℝ} (hη : 0 < η) :
    bulkPoissonKernel E η u ≤ 1 / η := by
  unfold bulkPoissonKernel
  rw [div_le_div_iff₀ (by positivity) hη]
  nlinarith [sq_nonneg (u-E)]

/-- The window captures all the Poisson transform except for the explicitly
controlled contribution of the resolvent at −1. -/
theorem coordinate_bulkPoisson_le_window_add_resolvent {S : Covariance p} (hS : S.PosSemidef)
    (i : Fin p) {E Δ η : ℝ} (hE : 0 ≤ E) (hΔ : 0 < Δ) (hη : 0 < η) :
    (cfc (bulkPoissonKernel E η) S) i i ≤
      (1 / η) * (cfc ((Icc (E-Δ) (E+Δ)).indicator (fun _ => (1 : ℝ))) S) i i +
      (bulkExteriorConstant E Δ * η) * (S + 1)⁻¹ i i := by
  classical
  let J := Icc (E-Δ) (E+Δ)
  have hR : cfc (fun t : ℝ => (t+1)⁻¹) S = (S+1)⁻¹ := by
    simpa [regularizedPopulation] using regularizedPopulation_inv_cfc S hS (r := 1) (by norm_num)
  rw [← hR]
  simp only [coordinate_cfc_eq_spectral_sum hS.isHermitian,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  let u := hS.isHermitian.eigenvalues j
  let w := ((hS.isHermitian.eigenvectorUnitary : Covariance p) i j)^2
  have hu : 0 ≤ u := hS.eigenvalues_nonneg j
  have hw : 0 ≤ w := sq_nonneg _
  have hC : 0 ≤ bulkExteriorConstant E Δ := by unfold bulkExteriorConstant; positivity
  change w * bulkPoissonKernel E η u ≤
    1 / η * (w * J.indicator (fun _ => (1 : ℝ)) u) + bulkExteriorConstant E Δ * η * (w * (u+1)⁻¹)
  by_cases hj : u ∈ J
  · rw [indicator_of_mem hj, mul_one]
    have h := mul_le_mul_of_nonneg_left (bulkPoissonKernel_le_inv (E := E) (u := u) hη) hw
    linarith [show 0 ≤ bulkExteriorConstant E Δ * η * (w * (u+1)⁻¹) by positivity]
  · rw [indicator_of_notMem hj, mul_zero, mul_zero, zero_add]
    simpa only [mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left (bulkPoissonKernel_le_exterior hE hΔ hη hu hj) hw

/-- The spectral projector evaluated at population coordinate i. -/
noncomputable def coordinateWindowMass (S : Covariance p) (i : Fin p) (J : Set ℝ) : ℝ :=
  (cfc (J.indicator (fun _ => (1 : ℝ))) S) i i

theorem coordinateWindowMass_eq_measureReal {S : Covariance p} (hS : S.IsHermitian)
    (i : Fin p) {J : Set ℝ} (hJ : MeasurableSet J) :
    coordinateWindowMass S i J = (coordinateSpectralMeasure hS i).real J := by
  unfold coordinateWindowMass
  rw [← integral_coordinateSpectralMeasure hS, integral_indicator_const 1 hJ, smul_eq_mul, mul_one]

/-- A coordinate spectral measure gives any Borel window mass in [0,1].
The finite-spectrum statement even holds for arbitrary sets. -/
theorem coordinateWindowMass_mem_unitInterval {S : Covariance p} (hS : S.IsHermitian)
    (i : Fin p) (J : Set ℝ) : coordinateWindowMass S i J ∈ Icc 0 1 := by
  classical
  unfold coordinateWindowMass
  rw [coordinate_cfc_eq_spectral_sum hS]
  have hone := coordinate_cfc_eq_spectral_sum hS (fun _ => 1) i
  rw [cfc_const 1 S hS.isSelfAdjoint] at hone
  simp only [map_one, Matrix.one_apply_eq, mul_one] at hone
  constructor
  · apply Finset.sum_nonneg
    intro j _
    by_cases hj : hS.eigenvalues j ∈ J <;> simp [hj, sq_nonneg]
  · apply le_trans _ hone.symm.le
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : hS.eigenvalues j ∈ J <;> simp [hj, sq_nonneg]

theorem integrable_coordinateWindowMass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Covariance p} (hm : Measurable S)
    (hS : ∀ ω, (S ω).IsHermitian) (i : Fin p) {J : Set ℝ} (hJ : MeasurableSet J) :
    Integrable (fun ω => coordinateWindowMass (S ω) i J) μ := by
  have hF := measurable_matrixSpectralFilter hm hS (measurable_const.indicator hJ :
    Measurable (J.indicator (fun _ => (1 : ℝ))))
  have hentry : Measurable (fun ω => coordinateWindowMass (S ω) i J) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hF)
  apply Integrable.of_bound hentry.aestronglyMeasurable 1
  exact ae_of_all _ fun ω => by
    have h := coordinateWindowMass_mem_unitInterval (hS ω) i J
    simpa only [Real.norm_of_nonneg h.1] using h.2

/-- Pointwise transfer on the event where the two scaled resolvent bounds hold. -/
theorem coordinateWindowMass_lower_of_resolvents {S : Covariance p} (hS : S.PosSemidef)
    (i : Fin p) {E Δ η γ a C : ℝ} (hE : 0 ≤ E) (hΔ : 0 < Δ) (hη : 0 < η)
    (hγ : 0 < γ) (hP : a ≤ γ * (cfc (bulkPoissonKernel E η) S) i i)
    (hR : γ * (S + 1)⁻¹ i i ≤ C) (hsmall : bulkExteriorConstant E Δ * η * C ≤ a / 2) :
    a * η / (2 * γ) ≤ coordinateWindowMass S i (Icc (E-Δ) (E+Δ)) := by
  let m := coordinateWindowMass S i (Icc (E-Δ) (E+Δ))
  have h := coordinate_bulkPoisson_le_window_add_resolvent hS i hE hΔ hη
  change _ ≤ (1/η) * m + _ at h
  have hK : 0 ≤ bulkExteriorConstant E Δ * η := by unfold bulkExteriorConstant; positivity
  have hmain : a / 2 ≤ γ * (1/η * m) := by
    nlinarith [mul_le_mul_of_nonneg_left h hγ.le, mul_le_mul_of_nonneg_left hR hK]
  change _ ≤ m
  rw [div_le_iff₀ (by positivity)]
  field_simp [hη.ne'] at hmain
  linarith

private theorem integrable_coordinate_cfc_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Covariance p} (hm : Measurable S) (hS : ∀ ω, (S ω).PosSemidef)
    {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ} (hL : ∀ t, 0 ≤ t → |f t| ≤ L) (i : Fin p) :
    Integrable (fun ω => (cfc f (S ω)) i i) μ := by
  have hF := measurable_matrixSpectralFilter hm (fun ω => (hS ω).isHermitian) hf
  have hentry := (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hF)
  refine Integrable.of_bound hentry.aestronglyMeasurable L (ae_of_all _ fun ω => ?_)
  let h := (hS ω).isHermitian
  let U : Covariance p := h.eigenvectorUnitary
  let d := h.eigenvalues
  have hone := coordinate_cfc_eq_spectral_sum h (fun _ => 1) i
  rw [cfc_const 1 (S ω) h.isSelfAdjoint] at hone
  simp only [map_one, Matrix.one_apply_eq, mul_one] at hone
  change ‖(cfc f (S ω)) i i‖ ≤ L
  rw [Real.norm_eq_abs, coordinate_cfc_eq_spectral_sum h]
  calc |∑ j, (U i j)^2 * f (d j)| ≤ ∑ j, |(U i j)^2 * f (d j)| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ j, (U i j)^2 * L := by
         apply Finset.sum_le_sum
         intro j _
         rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
         exact mul_le_mul_of_nonneg_left (hL _ ((hS ω).eigenvalues_nonneg j)) (sq_nonneg _)
       _ = L := by rw [← Finset.sum_mul, ← hone, one_mul]

/-- The expectation-level form of the transfer. A scaled Poisson lower bound
of a/2 and a negative-parameter upper bound of C give aη/(4γ) when the total
exterior contribution is at most a/4. -/
theorem expected_coordinateWindowMass_lower_of_mean_resolvents {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {S : Ω → Covariance p} (hm : Measurable S)
    (hS : ∀ ω, (S ω).PosSemidef) (i : Fin p)
    {E Δ η γ a C : ℝ} (hE : 0 ≤ E) (hΔ : 0 < Δ) (hη : 0 < η) (hγ : 0 < γ)
    (hP : a / 2 ≤ γ * ∫ ω, (((S ω).map Complex.ofReal - (Complex.mk E η) • 1)⁻¹ i i).im ∂μ)
    (hR : γ * (∫ ω, (S ω + 1)⁻¹ i i ∂μ) ≤ C)
    (hsmall : bulkExteriorConstant E Δ * η * C ≤ a / 4) :
    a * η / (4 * γ) ≤ ∫ ω, coordinateWindowMass (S ω) i (Icc (E-Δ) (E+Δ)) ∂μ := by
  let J := Icc (E-Δ) (E+Δ)
  let P (ω : Ω) := (cfc (bulkPoissonKernel E η) (S ω)) i i
  let R (ω : Ω) := (S ω + 1)⁻¹ i i
  let m (ω : Ω) := coordinateWindowMass (S ω) i J
  let K := bulkExteriorConstant E Δ * η
  have hK : 0 ≤ K := by dsimp [K,bulkExteriorConstant]; positivity
  have hIR : Integrable R μ := by
    have hid (ω : Ω) : cfc (fun t : ℝ => (t+1)⁻¹) (S ω) = (S ω + 1)⁻¹ := by
      simpa [regularizedPopulation] using regularizedPopulation_inv_cfc (S ω) (hS ω) (r :=
        1) (by norm_num)
    change Integrable (fun ω => (S ω + 1)⁻¹ i i) μ
    simp_rw [← hid]
    apply integrable_coordinate_cfc_of_bounded hm hS (by fun_prop) (L := 1)
    intro t ht
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hIP : Integrable P μ := by
    apply integrable_coordinate_cfc_of_bounded hm hS (L := 1 / η)
    · unfold bulkPoissonKernel
      fun_prop
    · intro t _
      have hpos : 0 ≤ bulkPoissonKernel E η t := by unfold bulkPoissonKernel; positivity
      rw [abs_of_nonneg hpos]
      exact bulkPoissonKernel_le_inv hη
  have hIm : Integrable m μ := integrable_coordinateWindowMass hm (fun ω =>
    (hS ω).isHermitian) i measurableSet_Icc
  have hle (ω : Ω) : P ω ≤ (1 / η) * m ω + K * R ω := coordinate_bulkPoisson_le_window_add_resolvent
    (hS ω) i hE hΔ hη
  have hmean := integral_mono hIP ((hIm.const_mul _).add (hIR.const_mul _)) hle
  simp only [Pi.add_apply] at hmean
  rw [integral_add (hIm.const_mul _) (hIR.const_mul _), integral_const_mul,
    integral_const_mul] at hmean
  have hP' : a / 2 ≤ γ * ∫ ω, P ω ∂μ := by
    have heq : P = fun ω => (((S ω).map Complex.ofReal - (Complex.mk E η) • 1)⁻¹ i i).im :=
      funext (fun ω => coordinate_bulkPoisson_eq_resolvent_im (hS ω).isHermitian i hη)
    rw [heq]
    exact hP
  change γ * (∫ ω, R ω ∂μ) ≤ C at hR
  change K * C ≤ a / 4 at hsmall
  have hmain : a / 4 ≤ γ * ((1 / η) * ∫ ω, m ω ∂μ) := by
    nlinarith [mul_le_mul_of_nonneg_left hmean hγ.le, mul_le_mul_of_nonneg_left hR hK]
  change _ ≤ ∫ ω, m ω ∂μ
  rw [div_le_iff₀ (by positivity)]
  field_simp [hη.ne'] at hmain
  linarith

/-- The two resolvent estimates can hold on separate good events. If the sum
of their failure probabilities is at most one half, the expected window mass
is at least aη/(4γ). No independence or bound on γ on the complement is needed. -/
theorem expected_coordinateWindowMass_lower_of_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → Covariance p} (hm : Measurable S)
    (hS : ∀ ω, (S ω).PosSemidef) (i : Fin p)
    {E Δ η γ a C : ℝ} (hE : 0 ≤ E) (hΔ : 0 < Δ) (hη : 0 < η) (hγ : 0 < γ)
    (ha : 0 ≤ a) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hprob : μ.real Aᶜ + μ.real Bᶜ ≤ 1 / 2)
    (hP : ∀ ω ∈ A, a ≤ γ * (((S ω).map Complex.ofReal - (Complex.mk E η) • 1)⁻¹ i i).im)
    (hR : ∀ ω ∈ B, γ * (S ω + 1)⁻¹ i i ≤ C)
    (hsmall : bulkExteriorConstant E Δ * η * C ≤ a / 2) :
    a * η / (4 * γ) ≤ ∫ ω, coordinateWindowMass (S ω) i (Icc (E-Δ) (E+Δ)) ∂μ := by
  let J := Icc (E-Δ) (E+Δ)
  let L := a * η / (2 * γ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hAB := hA.inter hB
  have hmAB : 1/2 ≤ μ.real (A ∩ B) := by
    have hc := (measureReal_union_le (μ := μ) Aᶜ Bᶜ).trans hprob
    rw [← compl_inter, probReal_compl_eq_one_sub hAB] at hc
    linarith
  have hmono (ω : Ω) : (A ∩ B).indicator (fun _ => L) ω ≤ coordinateWindowMass (S ω) i J := by
    by_cases hw : ω ∈ A ∩ B
    · rw [indicator_of_mem hw]
      exact coordinateWindowMass_lower_of_resolvents (hS ω) i hE hΔ hη hγ
        (by rw [coordinate_bulkPoisson_eq_resolvent_im (hS ω).isHermitian i hη]; exact hP ω hw.1)
        (hR ω hw.2) hsmall
    · rw [indicator_of_notMem hw]
      exact (coordinateWindowMass_mem_unitInterval (hS ω).isHermitian i J).1
  calc a * η / (4 * γ) = 1/2 * L := by dsimp [L]; ring
       _ ≤ μ.real (A ∩ B) * L := mul_le_mul_of_nonneg_right hmAB hL
       _ = ∫ ω, (A ∩ B).indicator (fun _ => L) ω ∂μ := by
         rw [integral_indicator_const L hAB, smul_eq_mul]
       _ ≤ _ := integral_mono ((integrable_const L).indicator hAB)
         (integrable_coordinateWindowMass hm (fun ω =>
           (hS ω).isHermitian) i measurableSet_Icc) hmono

/-- The global lower bound follows from the coordinate bounds on the weak
coordinates, where the population scale is at most two. -/
theorem expected_windowTrace_lower_of_weak_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {S : Ω → Covariance p} (hm : Measurable S)
    (hS : ∀ ω, (S ω).IsHermitian) {J : Set ℝ} (hJ : MeasurableSet J)
    (T : Finset (Fin p)) {γ : Fin p → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hγ : ∀ i ∈ T, 0 < γ i ∧ γ i ≤ 2)
    (hcoord : ∀ i ∈ T, a / γ i ≤ ∫ ω, coordinateWindowMass (S ω) i J ∂μ) :
    (T.card : ℝ) * (a / 2) ≤ ∫ ω, (cfc (J.indicator (fun _ => (1 : ℝ))) (S ω)).trace ∂μ := by
  classical
  change _ ≤ ∫ ω, ∑ i, coordinateWindowMass (S ω) i J ∂μ
  rw [integral_finsetSum _ (fun i _ => integrable_coordinateWindowMass hm hS i hJ)]
  calc (T.card : ℝ) * (a / 2) = ∑ _i ∈ T, a / 2 := by simp
       _ ≤ ∑ i ∈ T, ∫ ω, coordinateWindowMass (S ω) i J ∂μ := by
         apply Finset.sum_le_sum
         intro i hi
         exact (div_le_div_of_nonneg_left ha (hγ i hi).1 (hγ i hi).2).trans (hcoord i hi)
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ =>
         integral_nonneg (fun ω => (coordinateWindowMass_mem_unitInterval (hS ω) i J).1))

end Papers.arxiv_2612_42617
