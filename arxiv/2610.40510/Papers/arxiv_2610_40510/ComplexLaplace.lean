module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix C (Analytic Tools), Lemma C.1 (`lem:complex-discrete-laplace`).
-/

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2610_40510.ComplexLaplaceCore

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Complex Discrete Laplace Method (Appendix C, Lemma C.1)

This module proves **Lemma C.1** (`lem:complex-discrete-laplace`) from
Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2, Appendix C), building on the Gaussian integral and multi-dimensional
Abel–Plana contour-shift infrastructure in `Papers.arxiv_2610_40510.ComplexLaplaceCore`.

## Main declarations

* `Papers.arxiv_2610_40510.complex_discrete_laplace`: Lemma C.1 in full generality, giving locally
  uniform convergence of `(2π n)^(-k/2) ∑_{x ∈ B ∩ n⁻¹ ℤ^k} g_n(x, z) exp (n f(x, z))` to
  `g(p(z), z) / √(det H(z))` on a complex neighborhood `U_B` of `t`, where `√(det H(z))` is
  holomorphic on `U_B` and positive at `z = t`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2610_40510

/-! ### 4. Multivariate Holomorphic Hessian and Uniform Cubic Taylor Bound -/

private lemma differentiableOn_fderiv_holomorphic {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ProperSpace E] {S : Set E} (hS : IsOpen S)
    {F : E → ℂ} (hF : DifferentiableOn ℂ F S) : DifferentiableOn ℂ (fderiv ℂ F) S := by
  have hexp_c : Continuous fun θ : ℝ ↦ Complex.exp (-(θ : ℂ) * I) := by fun_prop
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := fun θ ↦ by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hslice_deriv : ∀ {x : E} (_ : x ∈ S) (v : E),
      HasDerivAt (F ∘ fun ζ : ℂ ↦ x + ζ • v) (fderiv ℂ F x v) 0 := fun {x} hx v ↦
    (by simpa using (hF.differentiableAt (hS.mem_nhds hx)).hasFDerivAt :
      HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • v)).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x)
  have hcmem : ∀ {x0 x v : E} {r₁ r₂ : ℝ}, ‖x - x0‖ ≤ r₁ → 0 < r₂ → v ≠ 0 → ∀ θ : ℝ,
      x + circleMap 0 (r₂ / ‖v‖) θ • v ∈ closedBall x0 (r₁ + r₂) :=
    fun {x0 x v} {r₁ r₂} hx hr₂ hv θ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show x + circleMap 0 (r₂ / ‖v‖) θ • v - x0 = (x - x0) + circleMap 0 (r₂ / ‖v‖) θ • v by abel]
    have h2 : ‖circleMap 0 (r₂ / ‖v‖) θ‖ = r₂ / ‖v‖ := by
      simp [norm_circleMap_zero, abs_of_pos (div_pos hr₂ (norm_pos_iff.mpr hv))]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, h2, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]; linarith)
  have hformula : ∀ {x0 : E} {r : ℝ} (_ : 0 < r) (_ : closedBall x0 (4 * r) ⊆ S) (v : E)
      (_ : v ≠ 0) {x : E} (_ : x ∈ ball x0 r),
      fderiv ℂ F x v = ((2 * Real.pi * (r / ‖v‖) : ℝ) : ℂ)⁻¹ *
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * I) * F (x + (circleMap 0 (r / ‖v‖) θ) • v) := by
    intro x0 r hr hsub v hv x hx
    set ρ : ℝ := r / ‖v‖; have hρ : 0 < ρ := div_pos hr (norm_pos_iff.mpr hv)
    have hmem : ∀ ζ ∈ ball (0 : ℂ) (3 * r / ‖v‖), x + ζ • v ∈ S := fun ζ hζ ↦
      hsub <| Metric.mem_closedBall.mpr <| by
        rw [dist_eq_norm, show x + ζ • v - x0 = (x - x0) + ζ • v by abel]
        have h1 : ‖x - x0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have h2 : ‖ζ‖ * ‖v‖ < 3 * r := (lt_div_iff₀ (norm_pos_iff.mpr hv)).mp
          (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
        exact (norm_add_le _ _).trans (by rw [norm_smul]; linarith)
    have hc := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball (Metric.closedBall_subset_ball
        (div_lt_div_of_pos_right (by linarith) (norm_pos_iff.mpr hv)))
      (hF.comp ((differentiable_id.smul_const v).const_add x).differentiableOn hmem)
      (Metric.mem_ball_self hρ)
    rw [(hslice_deriv (hsub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hx))) v).deriv] at hc
    rw [← hc]
    simp only [circleIntegral, sub_zero, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hfac : (2 * (Real.pi : ℂ) * I)⁻¹ * (deriv (circleMap 0 ρ) θ * (circleMap 0 ρ θ ^ 2)⁻¹) =
        ((2 * Real.pi * ρ : ℝ) : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * I) := by
      simp only [circleMap, deriv_circleMap, zero_add]
      rw [show -(θ : ℂ) * I = -((θ : ℂ) * I) by ring, Complex.exp_neg]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hρ.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.I_ne_zero, Complex.exp_ne_zero ((θ : ℂ) * I)]
    dsimp only [Function.comp_def, ρ] at hfac ⊢
    linear_combination F (x + circleMap 0 (r / ‖v‖) θ • v) * hfac
  let b := Module.finBasis ℂ E
  have hbasis_eq : fderiv ℂ F =
      fun x ↦ ∑ i, (fderiv ℂ F x (b i)) • (b.coord i).toContinuousLinearMap := by
    ext x v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hsetup : ∀ x0 ∈ S, ∃ r > 0, closedBall x0 (4 * r) ⊆ S ∧
      ∃ M ≥ 0, ∀ y ∈ closedBall x0 (4 * r), ‖F y‖ ≤ M := fun x0 hx0 ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS x0 hx0
    have hsub' : closedBall x0 (4 * (r / 5)) ⊆ S :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall x0 (4 * (r / 5))).exists_bound_of_continuousOn
      (hF.continuousOn.mono hsub')
    exact ⟨r / 5, by positivity, hsub', max M0 0, le_max_right _ _,
      fun y hy ↦ (hM0 y hy).trans (le_max_left _ _)⟩
  have hcont : ContinuousOn (fderiv ℂ F) S := fun x0 hx0 ↦ by
    obtain ⟨r, hr, hsub, M, _, hM⟩ := hsetup x0 hx0
    have hcont_v : ∀ v : E, ContinuousOn (fun x ↦ fderiv ℂ F x v) (ball x0 r) := fun v ↦ by
      by_cases hv : v = 0
      · simp only [hv, map_zero]; exact continuousOn_const
      · have hmem : ∀ x ∈ ball x0 r, ∀ θ : ℝ,
            x + circleMap 0 (r / ‖v‖) θ • v ∈ closedBall x0 (4 * r) := fun x hx θ ↦
          Metric.closedBall_subset_closedBall (by linarith) <|
            hcmem (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x - x0‖ < r).le hr hv θ
        refine ContinuousOn.congr (f := fun x ↦ ((2 * Real.pi * (r / ‖v‖) : ℝ) : ℂ)⁻¹ *
            ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * I) * F (x + (circleMap 0 (r / ‖v‖) θ) • v))
          (continuousOn_const.mul ?_) fun x hx ↦ hformula hr hsub v hv hx
        simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
          (fun x hx ↦ (hexp_c.mul (hF.continuousOn.comp_continuous (by fun_prop)
            fun θ ↦ hsub (hmem x hx θ))).aestronglyMeasurable)
          (fun x hx ↦ Eventually.of_forall fun θ ↦ by
            rw [norm_mul, hexp_norm, one_mul]; exact hM _ (hmem x hx θ))
          (integrableOn_const measure_Ioc_lt_top.ne).integrable
          (Eventually.of_forall fun θ ↦ continuousOn_const.mul
            (hF.continuousOn.comp (continuousOn_id.add continuousOn_const)
              fun x hx ↦ hsub (hmem x hx θ)))
    have hcb : ContinuousOn (fderiv ℂ F) (ball x0 r) := by
      rw [hbasis_eq]; exact continuousOn_sum fun i _ ↦ (hcont_v (b i)).smul continuousOn_const
    exact (hcb.continuousAt (Metric.ball_mem_nhds x0 hr)).continuousWithinAt
  intro x0 hx0
  obtain ⟨r, hr, hsub, M, hM_nn, hM⟩ := hsetup x0 hx0
  have hderiv_bd : ∀ y ∈ closedBall x0 (2 * r), ‖fderiv ℂ F y‖ ≤ M / r := fun y hy ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM_nn hr.le) fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    · set ρ : ℝ := r / ‖u‖
      have hmem : ∀ ζ ∈ closedBall (0 : ℂ) ρ, y + ζ • u ∈ closedBall x0 (4 * r) :=
        fun ζ hζ ↦ Metric.mem_closedBall.mpr <| by
          rw [dist_eq_norm, show y + ζ • u - x0 = (y - x0) + ζ • u by abel]
          have h1 : ‖y - x0‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          have h2 : ‖ζ‖ * ‖u‖ ≤ r := (le_div_iff₀ (norm_pos_iff.mpr hu)).mp
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
          exact (norm_add_le _ _).trans (by rw [norm_smul]; linarith)
      have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (div_pos hr (norm_pos_iff.mpr hu))
        (((hF.comp ((differentiable_id.smul_const u).const_add y).differentiableOn
          fun ζ hζ ↦ hsub (hmem ζ hζ)).mono closure_ball_subset_closedBall).diffContOnCl)
        fun ζ hζ ↦ hM _ (hmem ζ (Metric.sphere_subset_closedBall hζ))
      rw [(hslice_deriv (hsub (closedBall_subset_closedBall (by linarith) hy)) u).deriv] at hle
      exact hle.trans_eq (by field_simp [hr.ne', norm_ne_zero_iff.mpr hu])
  have hdiff_v : ∀ v : E, DifferentiableAt ℂ (fun x ↦ fderiv ℂ F x v) x0 := fun v ↦ by
    by_cases hv : v = 0
    · simp only [hv, map_zero]; exact differentiableAt_const 0
    · set ρ : ℝ := r / ‖v‖
      have hmem : ∀ x ∈ ball x0 r, ∀ θ : ℝ, x + circleMap 0 ρ θ • v ∈ closedBall x0 (2 * r) :=
        fun x hx θ ↦ two_mul r ▸
          hcmem (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x - x0‖ < r).le hr hv θ
      have hmemS : ∀ x ∈ ball x0 r, ∀ θ : ℝ, x + circleMap 0 ρ θ • v ∈ S := fun x hx θ ↦
        hsub (Metric.closedBall_subset_closedBall (by linarith) (hmem x hx θ))
      have hint_diff : DifferentiableAt ℂ (fun x ↦ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * I) * F (x + circleMap 0 ρ θ • v)) x0 := by
        refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun x θ ↦ Complex.exp (-(θ : ℂ) * I) * F (x + circleMap 0 ρ θ • v))
          (F' := fun x θ ↦ Complex.exp (-(θ : ℂ) * I) • fderiv ℂ F (x + circleMap 0 ρ θ • v))
          (bound := fun _ ↦ M / r) (Metric.ball_mem_nhds x0 hr) ?_ ?_ ?_ ?_
          intervalIntegrable_const ?_).differentiableAt
        · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
          exact (hexp_c.mul (hF.continuousOn.comp_continuous (by fun_prop)
            fun θ ↦ hmemS x hx θ)).aestronglyMeasurable
        · exact (hexp_c.mul (hF.continuousOn.comp_continuous (by fun_prop) fun θ ↦
            hmemS x0 (Metric.mem_ball_self hr) θ)).intervalIntegrable _ _
        · exact (hexp_c.smul (hcont.comp_continuous (by fun_prop) fun θ ↦
            hmemS x0 (Metric.mem_ball_self hr) θ)).aestronglyMeasurable
        · exact Eventually.of_forall fun θ _ x hx ↦ by
            rw [norm_smul, hexp_norm, one_mul]; exact hderiv_bd _ (hmem x hx θ)
        · exact Eventually.of_forall fun θ _ x hx ↦ by
            simpa using ((hF.differentiableAt (hS.mem_nhds (hmemS x hx θ))).hasFDerivAt.comp x
              ((hasFDerivAt_id x).add_const _)).const_mul (Complex.exp (-(θ : ℂ) * I))
      refine ((differentiableAt_const
        (((2 * Real.pi * (r / ‖v‖) : ℝ) : ℂ)⁻¹)).mul hint_diff).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx; exact hformula hr hsub v hv hx
  exact (by rw [hbasis_eq]; exact DifferentiableAt.fun_sum fun i _ ↦
    (hdiff_v (b i)).smul (differentiableAt_const _) : DifferentiableAt ℂ (fderiv ℂ F) x0)
    |>.differentiableWithinAt

private lemma complexHessian_isSymm {k : ℕ} {D : Set (Fin k → ℂ)} (hD : IsOpen D)
    {φ : (Fin k → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ D) {w : Fin k → ℂ} (hw : w ∈ D) :
    (complexHessian φ w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, complexHessian, Matrix.of_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact second_derivative_symmetric_of_eventually
    (by filter_upwards [hD.mem_nhds hw] with y hy
        exact (hφ.differentiableAt (hD.mem_nhds hy)).hasFDerivAt)
    ((differentiableOn_fderiv_holomorphic hD hφ).differentiableAt (hD.mem_nhds hw)).hasFDerivAt _ _

private lemma differentiableOn_complexHessian_entry {k k_par : ℕ}
    {D : Set (Fin k → ℂ)} {U : Set (Fin k_par → ℂ)} (hD : IsOpen D) (hU : IsOpen U)
    {f : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ (Function.uncurry f) (D ×ˢ U))
    {p : (Fin k_par → ℂ) → (Fin k → ℂ)} (hp : DifferentiableOn ℂ p U) (hp_maps : Set.MapsTo p U D)
    (i j : Fin k) :
    DifferentiableOn ℂ (fun z ↦ complexHessian (fun u ↦ f u z) (p z) i j) U := by
  let F := Function.uncurry f
  let ei : (Fin k → ℂ) × (Fin k_par → ℂ) := (Pi.single i (1 : ℂ), 0)
  let ej : (Fin k → ℂ) × (Fin k_par → ℂ) := (Pi.single j (1 : ℂ), 0)
  have hFj : DifferentiableOn ℂ (fun q ↦ fderiv ℂ F q ej) (D ×ˢ U) := fun q hq ↦
    (ContinuousLinearMap.apply ℂ ℂ ej).differentiableAt.comp_differentiableWithinAt q
      (differentiableOn_fderiv_holomorphic (hD.prod hU) hf q hq)
  have hFij : DifferentiableOn ℂ (fun q ↦ fderiv ℂ (fun q' ↦ fderiv ℂ F q' ej) q ei) (D ×ˢ U) :=
    fun q hq ↦ (ContinuousLinearMap.apply ℂ ℂ ei).differentiableAt.comp_differentiableWithinAt q
      (differentiableOn_fderiv_holomorphic (hD.prod hU) hFj q hq)
  refine (hFij.comp (hp.prodMk differentiableOn_id) fun z hz ↦ ⟨hp_maps hz, hz⟩).congr fun z hz ↦ ?_
  simp only [complexHessian, Matrix.of_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hinl : ∀ u : Fin k → ℂ, HasFDerivAt (fun u' : Fin k → ℂ ↦ (u', z))
      (ContinuousLinearMap.inl ℂ (Fin k → ℂ) (Fin k_par → ℂ)) u :=
    fun u ↦ (hasFDerivAt_id u).prodMk (hasFDerivAt_const z u)
  have h2 : HasFDerivAt (fun u ↦ fderiv ℂ (fun u' ↦ f u' z) u (Pi.single j 1))
      ((fderiv ℂ (fun q' ↦ fderiv ℂ F q' ej) (p z, z)).comp
        (ContinuousLinearMap.inl ℂ (Fin k → ℂ) (Fin k_par → ℂ))) (p z) :=
    ((hFj.differentiableAt ((hD.prod hU).mem_nhds ⟨hp_maps hz, hz⟩)).hasFDerivAt.comp (p z)
      (hinl (p z))).congr_of_eventuallyEq <| by
      filter_upwards [hD.mem_nhds (hp_maps hz)] with u hu
      exact congrArg (fun L : (Fin k → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1))
        ((hf.differentiableAt ((hD.prod hU).mem_nhds ⟨hu, hz⟩)).hasFDerivAt.comp u (hinl u)).fderiv
  have hf1_diff : DifferentiableAt ℂ (fderiv ℂ (fun u' ↦ f u' z)) (p z) :=
    (differentiableOn_fderiv_holomorphic hD (hf.comp
      (differentiableOn_id.prodMk (differentiableOn_const z))
      fun u hu ↦ ⟨hu, hz⟩)).differentiableAt (hD.mem_nhds (hp_maps hz))
  have h2' : HasFDerivAt (fun u ↦ fderiv ℂ (fun u' ↦ f u' z) u (Pi.single j 1))
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).comp
        (fderiv ℂ (fderiv ℂ (fun u' ↦ f u' z)) (p z))) (p z) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).hasFDerivAt.comp (p z)
        hf1_diff.hasFDerivAt
  exact congrArg (fun L : (Fin k → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) (h2'.unique h2)

private lemma im_fderiv_single_eq_zero_of_eventually_real {k : ℕ} {D : Set (Fin k → ℂ)}
    (hD : IsOpen D) {φ : (Fin k → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ D) {x₀ : Fin k → ℝ}
    (hx₀ : ofRealVec x₀ ∈ D) (hreal : ∀ᶠ x in 𝓝 x₀, (φ (ofRealVec x)).im = 0) (j : Fin k) :
    (fderiv ℂ φ (ofRealVec x₀) (Pi.single j 1)).im = 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ ofRealVec (x₀ + t • Pi.single j 1))
      (Pi.single j (1 : ℂ)) 0 := by
    rw [show (fun t : ℝ ↦ ofRealVec (x₀ + t • Pi.single j 1)) =
        fun t : ℝ ↦ ofRealVec x₀ + (t : ℂ) • Pi.single j (1 : ℂ) by
      ext t i; simp only [ofRealVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const
      (Pi.single j (1 : ℂ))).const_add (ofRealVec x₀)
  have hφ_at := (hφ.differentiableAt (hD.mem_nhds hx₀)).hasFDerivAt.restrictScalars ℝ
  rw [show ofRealVec x₀ = ofRealVec (x₀ + (0 : ℝ) • Pi.single j 1) by simp] at hφ_at
  have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hφ_at.comp_hasDerivAt 0 hcurve)
  have hev : (fun t : ℝ ↦ (φ (ofRealVec (x₀ + t • Pi.single j 1))).im) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • Pi.single j (1 : ℝ)) 0 := by fun_prop
    exact hcont.eventually (by simpa using hreal)
  simpa using hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

private lemma complexHessian_im_eq_zero_of_eventually_real {k : ℕ} {D : Set (Fin k → ℂ)}
    (hD : IsOpen D) {φ : (Fin k → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ D) {x₀ : Fin k → ℝ}
    (hx₀ : ofRealVec x₀ ∈ D) (hreal : ∀ᶠ x in 𝓝 x₀, (φ (ofRealVec x)).im = 0) (i j : Fin k) :
    (complexHessian φ (ofRealVec x₀) i j).im = 0 := by
  have hψ_diff : DifferentiableOn ℂ (fun u ↦ fderiv ℂ φ u (Pi.single j 1)) D := fun u hu ↦ by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin k → ℂ)).differentiableAt
        (x := fderiv ℂ φ u)).comp_differentiableWithinAt u
        (differentiableOn_fderiv_holomorphic hD hφ u hu)
  have hψ_real : ∀ᶠ x in 𝓝 x₀, (fderiv ℂ φ (ofRealVec x) (Pi.single j 1)).im = 0 := by
    have hcont : Continuous (ofRealVec : (Fin k → ℝ) → Fin k → ℂ) :=
      continuous_pi fun m ↦ Complex.continuous_ofReal.comp (continuous_apply m)
    filter_upwards [eventually_eventually_nhds.mpr hreal,
      hcont.continuousAt.eventually (hD.mem_nhds hx₀)] with x hx_real hx_mem
    exact im_fderiv_single_eq_zero_of_eventually_real hD hφ hx_mem hx_real j
  have h1 := im_fderiv_single_eq_zero_of_eventually_real hD hψ_diff hx₀ hψ_real i
  have hc : HasFDerivAt (fun u ↦ fderiv ℂ φ u (Pi.single j 1))
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).comp
        (fderiv ℂ (fderiv ℂ φ) (ofRealVec x₀))) (ofRealVec x₀) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).hasFDerivAt.comp (ofRealVec x₀)
        ((differentiableOn_fderiv_holomorphic hD hφ).differentiableAt (hD.mem_nhds hx₀)).hasFDerivAt
  rw [show fderiv ℂ (fun u ↦ fderiv ℂ φ u (Pi.single j 1)) (ofRealVec x₀) (Pi.single i 1) =
      complexHessian φ (ofRealVec x₀) i j by
    simpa [complexHessian, iteratedFDeriv_two_apply] using
      congrArg (fun L : (Fin k → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) hc.fderiv] at h1
  exact h1

private lemma cubic_taylor_bound {k : ℕ} {w₀ : Fin k → ℂ} {R M : ℝ} (hR : 0 < R)
    {φ : (Fin k → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ (ball w₀ R))
    (hbd : ∀ u ∈ ball w₀ R, ‖φ u‖ ≤ M) (h0 : φ w₀ = 0) (h1 : fderiv ℂ φ w₀ = 0)
    {w : Fin k → ℂ} (hw : ‖w‖ ≤ R / 4) :
    ‖φ (w₀ + w) - (1 / 2 : ℂ) * dotProduct w ((complexHessian φ w₀).mulVec w)‖ ≤
      (16 * M / R ^ 3) * ‖w‖ ^ 3 := by
  by_cases hw0 : w = 0
  · simp [hw0, h0]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set ρ : ℝ := R / (2 * ‖w‖)
  have hρ_ge : 2 ≤ ρ := by rw [le_div_iff₀ (by positivity)]; linarith
  have hρ_pos : 0 < ρ := by linarith
  let g : ℂ → ℂ := fun ζ ↦ φ (w₀ + ζ • w)
  have hg_mem : ∀ ζ ∈ ball (0 : ℂ) (R / ‖w‖), w₀ + ζ • w ∈ ball w₀ R := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (lt_div_iff₀ hw_pos).mp (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
  have hg_diff : DifferentiableOn ℂ g (ball 0 (R / ‖w‖)) :=
    hφ.comp ((differentiable_id.smul_const w).const_add w₀).differentiableOn hg_mem
  have hcb_sub : closedBall (0 : ℂ) ρ ⊆ ball 0 (R / ‖w‖) :=
    Metric.closedBall_subset_ball (by rw [div_lt_div_iff₀ (by positivity) hw_pos]; nlinarith)
  have hg_cint : CircleIntegrable g 0 ρ := ((hg_diff.continuousOn.mono hcb_sub).mono
    Metric.sphere_subset_closedBall).circleIntegrable hρ_pos.le
  have hcauchy : ∀ z ∈ ball (0 : ℂ) ρ,
      g z = (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ ζ in C(0, ρ), (ζ - z)⁻¹ • g ζ := fun z hz ↦
    (((hg_diff.mono hcb_sub).diffContOnCl_ball
      subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
  have hd1 : ∀ z ∈ ball (0 : ℂ) ρ, deriv g z =
      (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ ζ in C(0, ρ), (ζ - z) ^ (-2 : ℤ) • g ζ := fun z hz ↦ by
    have hnotin : z ∉ sphere (0 : ℂ) |ρ| := by
      rw [abs_of_pos hρ_pos, Metric.mem_sphere]; exact (Metric.mem_ball.mp hz).ne
    exact (((Complex.hasDerivAt_circleIntegral_sub_inv_smul hg_cint hnotin).const_smul
      (2 * (Real.pi : ℂ) * I)⁻¹).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu; exact hcauchy u hu)).deriv
  have hd2_0 : deriv (deriv g) 0 =
      2 • ((2 * (Real.pi : ℂ) * I)⁻¹ • ∮ ζ in C(0, ρ), ζ ^ (-3 : ℤ) • g ζ) := by
    have hnotin : (0 : ℂ) ∉ sphere (0 : ℂ) |ρ| := by
      rw [abs_of_pos hρ_pos, Metric.mem_sphere, dist_self]; exact hρ_pos.ne
    have hd := ((Complex.hasDerivAt_circleIntegral_sub_zpow_smul (n := -2) hg_cint hnotin)
      |>.const_smul (2 * (Real.pi : ℂ) * I)⁻¹ |>.congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)] with u hu
          exact hd1 u hu)).deriv
    simp only [sub_zero, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hd ⊢; rw [hd]; ring
  have hlin : ∀ ζ : ℂ, HasDerivAt (fun u : ℂ ↦ w₀ + u • w) w ζ := fun ζ ↦ by
    simpa using ((hasDerivAt_id ζ).smul_const w).const_add w₀
  have hg_d2 : deriv (deriv g) 0 = dotProduct w ((complexHessian φ w₀).mulVec w) := by
    have hderiv_g : ∀ ζ ∈ ball (0 : ℂ) ρ, deriv g ζ = fderiv ℂ φ (w₀ + ζ • w) w := fun ζ hζ ↦
      ((hφ.differentiableAt (Metric.isOpen_ball.mem_nhds
        (hg_mem ζ (hcb_sub (Metric.ball_subset_closedBall hζ))))).hasFDerivAt.comp_hasDerivAt
        ζ (hlin ζ)).deriv
    have happly : HasFDerivAt (fun u ↦ fderiv ℂ φ u w)
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ φ) w₀)) (w₀ + (0 : ℂ) • w) := by
      rw [zero_smul, add_zero]; simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp w₀
          ((differentiableOn_fderiv_holomorphic Metric.isOpen_ball hφ).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasFDerivAt
    have hda2 := (happly.comp_hasDerivAt 0 (hlin 0)).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos)] with ζ hζ
          exact hderiv_g ζ hζ)
    have hsymm := complexHessian_isSymm Metric.isOpen_ball hφ (Metric.mem_ball_self hR)
    have hbil : fderiv ℂ (fderiv ℂ φ) w₀ w w = dotProduct w ((complexHessian φ w₀).mulVec w) := by
      conv_lhs => rw [show w = ∑ i : Fin k, w i • (Pi.single i (1 : ℂ) : Fin k → ℂ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : fderiv ℂ (fderiv ℂ φ) w₀
          (Pi.single j (1 : ℂ) : Fin k → ℂ) (Pi.single i (1 : ℂ) : Fin k → ℂ) =
          complexHessian φ w₀ i j := by
        rw [← hsymm.apply i j]; simp [complexHessian, iteratedFDeriv_two_apply]
      rw [hij]; ring
    simpa [hbil] using hda2.deriv
  have hg1 : deriv g 0 = 0 := by
    have hφ0 : HasFDerivAt φ (fderiv ℂ φ w₀) (w₀ + (0 : ℂ) • w) := by
      simpa using (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hR))).hasFDerivAt
    simpa [g, Function.comp_def, h1] using (hφ0.comp_hasDerivAt 0 (hlin 0)).deriv
  have hrem_eq : φ (w₀ + w) - (1 / 2 : ℂ) * dotProduct w ((complexHessian φ w₀).mulVec w) =
      (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ ζ in C(0, ρ), (ζ ^ 3 * (ζ - 1))⁻¹ • g ζ := by
    rw [show φ (w₀ + w) - (1 / 2 : ℂ) * dotProduct w ((complexHessian φ w₀).mulVec w) =
        g 1 - g 0 - deriv g 0 - (1 / 2 : ℂ) * deriv (deriv g) 0 by simp [g, h0, hg1, hg_d2],
      hcauchy 1 (by rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith),
      hcauchy 0 (Metric.mem_ball_self hρ_pos), hd1 0 (Metric.mem_ball_self hρ_pos), hd2_0]
    simp only [sub_zero, smul_eq_mul]
    have hci : ∀ {f1 : ℂ → ℂ}, ContinuousOn f1 (sphere 0 ρ) →
        CircleIntegrable (fun ζ ↦ f1 ζ * g ζ) 0 ρ := fun hf1 ↦
      (hf1.mul ((hg_diff.continuousOn.mono hcb_sub).mono
        Metric.sphere_subset_closedBall)).circleIntegrable hρ_pos.le
    have hne0 : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ≠ 0 := fun ζ hζ h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hζ; linarith
    have hne1 : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - 1 ≠ 0 := fun ζ hζ h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, sub_eq_zero.mp h0, norm_one] at hζ; linarith
    have hi1 : CircleIntegrable (fun ζ ↦ (ζ - 1)⁻¹ * g ζ) 0 ρ :=
      hci ((continuousOn_id.sub continuousOn_const).inv₀ hne1)
    have hi2 : CircleIntegrable (fun ζ ↦ ζ⁻¹ * g ζ) 0 ρ := hci (continuousOn_id.inv₀ hne0)
    have hi3 : CircleIntegrable (fun ζ ↦ ζ ^ (-2 : ℤ) * g ζ) 0 ρ :=
      hci (continuousOn_id.zpow₀ (-2 : ℤ) fun ζ hζ ↦ Or.inl (hne0 ζ hζ))
    have hi4 : CircleIntegrable (fun ζ ↦ ζ ^ (-3 : ℤ) * g ζ) 0 ρ :=
      hci (continuousOn_id.zpow₀ (-3 : ℤ) fun ζ hζ ↦ Or.inl (hne0 ζ hζ))
    have hi12 : CircleIntegrable (fun ζ ↦ (ζ - 1)⁻¹ * g ζ - ζ⁻¹ * g ζ) 0 ρ := hi1.sub hi2
    have hi123 : CircleIntegrable
        (fun ζ ↦ (ζ - 1)⁻¹ * g ζ - ζ⁻¹ * g ζ - ζ ^ (-2 : ℤ) * g ζ) 0 ρ := hi12.sub hi3
    have hcomb : (∮ ζ in C(0, ρ), (ζ - 1)⁻¹ * g ζ) - (∮ ζ in C(0, ρ), ζ⁻¹ * g ζ) -
        (∮ ζ in C(0, ρ), ζ ^ (-2 : ℤ) * g ζ) - (∮ ζ in C(0, ρ), ζ ^ (-3 : ℤ) * g ζ) =
        ∮ ζ in C(0, ρ), (ζ ^ 3 * (ζ - 1))⁻¹ * g ζ := by
      rw [← circleIntegral.integral_sub hi1 hi2, ← circleIntegral.integral_sub hi12 hi3,
        ← circleIntegral.integral_sub hi123 hi4]
      refine circleIntegral.integral_congr hρ_pos.le fun ζ hζ ↦ ?_
      simp only [zpow_neg, zpow_ofNat]; field_simp [hne0 ζ hζ, hne1 ζ hζ]; ring
    linear_combination (2 * (Real.pi : ℂ) * I)⁻¹ * hcomb
  rw [hrem_eq]
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c := (0 : ℂ)) (f := fun ζ ↦ (ζ ^ 3 * (ζ - 1))⁻¹ • g ζ) hρ_pos.le
    (C := 2 * M / ρ ^ 4) fun ζ hζ ↦ by
      have hζn : ‖ζ‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hζ1 : ρ / 2 ≤ ‖ζ - 1‖ := by
        have := norm_sub_norm_le ζ (1 : ℂ); rw [hζn, norm_one] at this; linarith
      rw [smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_pow, hζn]
      exact (mul_le_mul (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hζ1 (by positivity)))
        (hbd _ (hg_mem ζ (hcb_sub (Metric.sphere_subset_closedBall hζ)))) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [hρ_pos.ne'])
  exact hbound.trans_eq (by simp only [ρ]; field_simp [hR.ne', hw_pos.ne']; ring)

/-! ### 5. Rescaling Helpers and Proof of Lemma C.1 (`complex_discrete_laplace`) -/

private lemma integral_closedBox_affine_rescale {k : ℕ} {c : ℝ} (hc : 0 < c) (y a b : Fin k → ℝ)
    (F : (Fin k → ℝ) → ℂ) :
    ∫ x in closedBox a b, F x =
      (c : ℂ) ^ k * ∫ u in closedBox (fun j ↦ (a j - y j) / c) (fun j ↦ (b j - y j) / c),
        F (y + c • u) := by
  have hm : ∀ p q : Fin k → ℝ, MeasurableSet (closedBox p q) :=
    fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← MeasureTheory.integral_indicator (hm a b), ← MeasureTheory.integral_indicator (hm _ _)]
  have hind : (fun u ↦ (closedBox (fun j ↦ (a j - y j) / c)
      (fun j ↦ (b j - y j) / c)).indicator (fun u ↦ F (y + c • u)) u) =
      fun u ↦ (closedBox a b).indicator F (y + c • u) := by
    ext u
    have hmem : u ∈ closedBox (fun j ↦ (a j - y j) / c) (fun j ↦ (b j - y j) / c) ↔
        y + c • u ∈ closedBox a b := by
      simp only [closedBox, Set.mem_univ_pi, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        div_le_iff₀ hc, le_div_iff₀ hc]
      exact forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hu : y + c • u ∈ closedBox a b <;> simp [hu, hmem.mpr, mt hmem.mp]
  rw [hind, MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun v ↦ (closedBox a b).indicator F (y + v)) c (hR := hc.le),
    MeasureTheory.integral_add_left_eq_self (fun v ↦ (closedBox a b).indicator F v) y,
    Module.finrank_fin_fun, Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hc.ne']

private lemma re_dotProduct_mulVec_add_I {k : ℕ} {H₀ : Matrix (Fin k) (Fin k) ℂ}
    (hIm : ∀ i j, (H₀ i j).im = 0) (v y : Fin k → ℝ) :
    (dotProduct (ofRealVec v + I • ofRealVec y)
        (H₀.mulVec (ofRealVec v + I • ofRealVec y))).re =
      dotProduct v ((H₀.map Complex.re).mulVec v) -
        dotProduct y ((H₀.map Complex.re).mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, hIm i j]; ring

private lemma abs_dotProduct_mulVec_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    |dotProduct u (A.mulVec u)| ≤ (∑ i : Fin k, ∑ j : Fin k, |A i j|) * ‖u‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  have hpi : ∀ m, |u m| ≤ ‖u‖ := fun m ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm u m
  rw [abs_mul, abs_mul, show |u i| * (|A i j| * |u j|) = |A i j| * (|u i| * |u j|) by ring, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hpi i) (hpi j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

private lemma pi_norm_sq_le_sum_sq {k : ℕ} (u : Fin k → ℝ) : ‖u‖ ^ 2 ≤ ∑ i : Fin k, u i ^ 2 := by
  have hle : ‖u‖ ≤ Real.sqrt (∑ i : Fin k, u i ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)))

private lemma box_dist_le_of_subset_ball {k : ℕ} {x₀ a b : Fin k → ℝ} {δ : ℝ}
    (hx₀ : x₀ ∈ openBox a b) (hsub : openBox a b ⊆ Metric.ball x₀ δ) (j : Fin k) :
    x₀ j - a j ≤ δ ∧ b j - x₀ j ≤ δ := by
  have hmem := fun i ↦ hx₀ i trivial
  have hδ : 0 < δ := by have := Metric.mem_ball.mp (hsub hx₀); rwa [dist_self] at this
  have hstep : ∀ d : ℝ, |d| = δ → a j < x₀ j + d → x₀ j + d < b j → False := fun d hd h1 h2 ↦ by
    let x : Fin k → ℝ := Function.update x₀ j (x₀ j + d)
    have hx_box : x ∈ openBox a b := fun i _ ↦ by
      by_cases hi : i = j
      · subst hi; simp only [x, Function.update_self, Set.mem_Ioo]; exact ⟨h1, h2⟩
      · simp only [x, Function.update_of_ne hi]; exact hmem i
    have hlt := (dist_le_pi_dist x x₀ j).trans_lt (Metric.mem_ball.mp (hsub hx_box))
    simp [x, hd] at hlt
  exact ⟨by by_contra h; push Not at h
            exact hstep (-δ) (by simp [abs_of_pos hδ]) (by linarith) (by linarith [(hmem j).2]),
         by by_contra h; push Not at h
            exact hstep δ (abs_of_pos hδ) (by linarith [(hmem j).1]) (by linarith)⟩

private lemma exists_closedBall_tail_integral_lt {k : ℕ} {h : (Fin k → ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ h u) (hint : Integrable h) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∫ u in (closedBall (0 : Fin k → ℝ) R)ᶜ, h u < η := by
  let F : ℕ → (Fin k → ℝ) → ℝ := fun m u ↦ ((closedBall (0 : Fin k → ℝ) (m : ℝ))ᶜ).indicator h u
  have hlim : Tendsto (fun m : ℕ ↦ ∫ u, F m u) atTop (𝓝 (∫ _u : Fin k → ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence h
      (Eventually.of_forall fun m ↦
        hint.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun u ↦ by
        by_cases hu : u ∈ (closedBall (0 : Fin k → ℝ) (m : ℝ))ᶜ
        · simp [F, hu, Real.norm_eq_abs, abs_of_nonneg (hnn u)]
        · simp [F, hu, hnn u]) hint (Eventually.of_forall fun u ↦ tendsto_const_nhds.congr' ?_)
    obtain ⟨m0, hm0⟩ := exists_nat_gt ‖u‖
    filter_upwards [Filter.eventually_ge_atTop m0] with m hm
    have hu : u ∈ closedBall (0 : Fin k → ℝ) (m : ℝ) :=
      Metric.mem_closedBall.mpr ((dist_zero_right u).trans_le (hm0.le.trans (Nat.cast_le.mpr hm)))
    simp [F, hu]
  rw [integral_zero] at hlim
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  refine ⟨max 1 (m : ℝ), le_max_left _ _,
    (MeasureTheory.setIntegral_mono_set hint.integrableOn (Eventually.of_forall hnn)
      (Eventually.of_forall (Set.compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (le_max_right _ _))))).trans_lt ?_⟩
  rw [← MeasureTheory.integral_indicator measurableSet_closedBall.compl]; exact hm m le_rfl

private lemma volume_closedBall_zero {k : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (volume (closedBall (0 : Fin k → ℝ) R)).toReal = (2 * R) ^ k := by
  have heq : closedBall (0 : Fin k → ℝ) R = Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R := by
    ext u; simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR,
      Real.norm_eq_abs, abs_le, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * R) ^ k)]

private lemma differentiableOn_matrix_det {k k_par : ℕ} {U : Set (Fin k_par → ℂ)}
    {M : (Fin k_par → ℂ) → Matrix (Fin k) (Fin k) ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) U) :
    DifferentiableOn ℂ (fun z ↦ (M z).det) U := by
  have hprod : ∀ (s : Finset (Fin k)) (f : Fin k → (Fin k_par → ℂ) → ℂ),
      (∀ i ∈ s, DifferentiableOn ℂ (f i) U) → DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro _ _; simp [differentiableOn_const]
    | cons a s ha ih =>
      intro f hf; simp_rw [Finset.prod_cons]
      exact (hf a (Finset.mem_cons_self a s)).mul
        (ih f fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  rw [show (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M z (σ i) i by
    ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact DifferentiableOn.fun_sum fun σ _ ↦
    (differentiableOn_const _).mul (hprod Finset.univ (fun i z ↦ M z (σ i) i) fun i _ ↦ hM (σ i) i)

private lemma tendsto_sqrt_pow_mul_exp_neg (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ)) ^ k * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun n : ℕ ↦ (c⁻¹) ^ k * ((c * (n : ℝ)) ^ k * Real.exp (-(c * (n : ℝ)))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim0
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsq : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hc.ne', ← neg_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq k) (Real.exp_nonneg _)

private lemma continuous_complexQuadForm {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) :
    Continuous (fun u : Fin k → ℝ ↦ complexQuadForm H u) := by
  have hof : Continuous (ofRealVec : (Fin k → ℝ) → Fin k → ℂ) :=
    continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)
  rw [← continuousOn_univ]
  change ContinuousOn (fun u : Fin k → ℝ ↦ ∑ i, ofRealVec u i * ∑ j, H i j * ofRealVec u j) univ
  exact continuousOn_sum fun i _ ↦ ((continuous_apply i).comp hof).continuousOn.mul
    (continuousOn_sum fun j _ ↦ continuousOn_const.mul ((continuous_apply j).comp hof).continuousOn)

private lemma sqrtDetH_props {k k_par : ℕ} {U_B : Set (Fin k_par → ℂ)} (hU_B : IsOpen U_B)
    {z₀ : Fin k_par → ℂ} (hz₀ : z₀ ∈ U_B)
    {H : (Fin k_par → ℂ) → Matrix (Fin k) (Fin k) ℂ}
    (hH_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) U_B)
    (hH_symm : ∀ z ∈ U_B, (H z).IsSymm)
    (hH_posDef : ∀ z ∈ U_B, ((H z).map Complex.re).PosDef)
    {c : ℝ} (hc : 0 < c)
    (hH_lb : ∀ z ∈ U_B, ∀ u : Fin k → ℝ,
      c * ∑ i, u i ^ 2 ≤ dotProduct u (((H z).map Complex.re).mulVec u))
    (hH₀_im : ∀ i j, (H z₀ i j).im = 0) :
    let G : (Fin k_par → ℂ) → ℂ :=
      fun z ↦ ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (H z) u)
    let sqrtDetH : (Fin k_par → ℂ) → ℂ :=
      fun z ↦ (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ) / G z
    DifferentiableOn ℂ sqrtDetH U_B ∧ (∀ z ∈ U_B, sqrtDetH z ≠ 0) ∧
      (∀ z ∈ U_B, sqrtDetH z ^ 2 = (H z).det) ∧
      sqrtDetH z₀ = (Real.sqrt ((H z₀).map Complex.re).det : ℂ) := by
  intro G sqrtDetH
  have h2pi_ne : (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h2pi_sq : (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ) ^ 2 = (2 * (Real.pi : ℂ)) ^ k := by
    exact_mod_cast (show ((2 * Real.pi) ^ ((k : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ k by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      norm_num [Real.rpow_natCast])
  have hG_ne : ∀ z ∈ U_B, G z ≠ 0 := fun z hz ↦
    complex_gaussian_integral_ne_zero (hH_symm z hz) (hH_posDef z hz)
  have hsqrt_ne : ∀ z ∈ U_B, sqrtDetH z ≠ 0 := fun z hz ↦ div_ne_zero h2pi_ne (hG_ne z hz)
  have hsqrt_sq : ∀ z ∈ U_B, sqrtDetH z ^ 2 = (H z).det := fun z hz ↦ by
    have hsq : G z ^ 2 = (2 * (Real.pi : ℂ)) ^ k / (H z).det :=
      complex_gaussian_integral_sq (hH_symm z hz) (hH_posDef z hz)
    have hdet := det_ne_zero_of_re_posDef (hH_symm z hz) (hH_posDef z hz)
    simp only [sqrtDetH, div_pow, h2pi_sq, hsq]; field_simp [hdet, pow_ne_zero 2 (hG_ne z hz)]
  have hG_cont : ContinuousOn G U_B := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun u : Fin k → ℝ ↦ Real.exp (-(c / 2) * ∑ i, u i ^ 2))
      (fun z _ ↦ (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_complexQuadForm (H z)))).aestronglyMeasurable)
      (fun z hz ↦ Eventually.of_forall fun u ↦ by
        rw [Complex.norm_exp, show (-(1 / 2 : ℂ) * complexQuadForm (H z) u).re =
          -(1 / 2) * dotProduct u (((H z).map Complex.re).mulVec u) by
            rw [← re_complexQuadForm]; simp [Complex.mul_re, Complex.neg_re]]
        exact Real.exp_le_exp.mpr (by linarith [hH_lb z hz u]))
      (integrable_exp_neg_mul_sum_sq (by positivity))
      (Eventually.of_forall fun u ↦ Complex.continuous_exp.comp_continuousOn <|
        continuousOn_const.mul <| show ContinuousOn
            (fun z ↦ ∑ i, ofRealVec u i * ∑ j, H z i j * ofRealVec u j) U_B from
          continuousOn_sum fun i _ ↦ continuousOn_const.mul
            (continuousOn_sum fun j _ ↦ (hH_diff i j).continuousOn.mul continuousOn_const))
  refine ⟨differentiableOn_of_sq_eq hU_B (continuousOn_const.div hG_cont hG_ne) hsqrt_ne hsqrt_sq
      (differentiableOn_matrix_det hH_diff), hsqrt_ne, hsqrt_sq, ?_⟩
  have hH₀_eq : H z₀ = ((H z₀).map Complex.re).map Complex.ofReal := by
    ext i j; exact (Complex.re_add_im (H z₀ i j)).symm.trans (by simp [hH₀_im i j])
  have hG0 : G z₀ =
      (((2 * Real.pi) ^ ((k : ℝ) / 2) / Real.sqrt ((H z₀).map Complex.re).det : ℝ) : ℂ) := by
    change (∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (H z₀) u)) = _
    rw [hH₀_eq]; exact complex_gaussian_integral_ofReal (hH_posDef z₀ hz₀)
  have hsq_ne : (Real.sqrt ((H z₀).map Complex.re).det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hH_posDef z₀ hz₀).det_pos).ne'
  change (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ) / G z₀ = _
  rw [hG0, Complex.ofReal_div]; field_simp [h2pi_ne, hsq_ne]

private lemma halfInt_box_props {k : ℕ} {a b x₀ : Fin k → ℝ} {d_B : ℝ} (hd_B : 0 < d_B)
    (hdb_box : ∀ j, d_B ≤ x₀ j - a j ∧ d_B ≤ b j - x₀ j) {n : ℕ} (hn : 2 / d_B < (n : ℝ))
    (j : Fin k) :
    let m₁ : ℤ := ⌊(n : ℝ) * a j⌋ + 1
    let m₂ : ℤ := ⌈(n : ℝ) * b j⌉
    (a j - d_B / 4 ≤ halfInt m₁ n ∧ halfInt m₁ n ≤ a j + d_B / 4) ∧
      (b j - d_B / 4 ≤ halfInt m₂ n ∧ halfInt m₂ n ≤ b j + d_B / 4) ∧ m₁ ≤ m₂ := by
  intro m₁ m₂
  have hnr : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hmul : 2 < (n : ℝ) * d_B := (div_lt_iff₀ hd_B).mp hn
  have hfl1 := Int.sub_one_lt_floor ((n : ℝ) * a j); have hfl2 := Int.floor_le ((n : ℝ) * a j)
  have hcl1 := Int.le_ceil ((n : ℝ) * b j); have hcl2 := Int.ceil_lt_add_one ((n : ℝ) * b j)
  have hm₁ : halfInt m₁ n = ((⌊(n : ℝ) * a j⌋ : ℝ) + 1 / 2) / n := by
    simp only [m₁, halfInt]; push_cast; ring
  have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := by
    simp only [m₁, m₂]; push_cast; nlinarith [(hdb_box j).1, (hdb_box j).2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by exact_mod_cast hm⟩
  · rw [hm₁, le_div_iff₀ hnr]; nlinarith
  · rw [hm₁, div_le_iff₀ hnr]; nlinarith
  · rw [halfInt, le_div_iff₀ hnr]; nlinarith
  · rw [halfInt, div_le_iff₀ hnr]; nlinarith

private abbrev enlargedTube {k : ℕ} (a b : Fin k → ℝ) (d s : ℝ) : Set (Fin k → ℂ) :=
  Set.univ.pi fun j ↦ Set.Icc (a j - d / 4) (b j + d / 4) ×ℂ Set.Icc (-s) s

private lemma abelPlana_lattice_error_bound {k k_par : ℕ} (hk : k ≠ 0)
    {a b x₀ : Fin k → ℝ} {δ₀ d_B s γ M_g ε : ℝ}
    (hd_B : 0 < d_B) (hs : 0 < s) (hγ : 0 < γ) (hMg : 0 < M_g) (hε : 0 < ε) (hdb_le : d_B ≤ δ₀)
    (hbox_dist : ∀ j, x₀ j - a j ≤ δ₀ ∧ b j - x₀ j ≤ δ₀)
    (hdb_box : ∀ j, d_B ≤ x₀ j - a j ∧ d_B ≤ b j - x₀ j)
    {f : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    {g_seq : ℕ → (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    {p : (Fin k_par → ℂ) → (Fin k → ℂ)} {K : Set (Fin k_par → ℂ)}
    (hf_diff : ∀ z ∈ K, DifferentiableOn ℂ (fun w ↦ f w z) (enlargedTube a b d_B s))
    (hg_diff : ∀ n, ∀ z ∈ K, DifferentiableOn ℂ (fun w ↦ g_seq n w z) (enlargedTube a b d_B s))
    (hgn_bd : ∀ᶠ n in atTop, ∀ w ∈ enlargedTube a b d_B s, ∀ z ∈ K, ‖g_seq n w z‖ ≤ M_g)
    (hf_tube : ∀ z ∈ K, ∀ w ∈ enlargedTube a b d_B s, (f w z).re ≤ Real.pi * s)
    (hf_bdry : ∀ z ∈ K, ∀ w ∈ enlargedTube a b d_B s,
      (∃ j, d_B / 2 ≤ |(w j).re - x₀ j|) → (f w z).re ≤ -γ)
    (hp_im : ∀ z ∈ K, ∀ j, |(p z j).im| ≤ s) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖(((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (∑ x ∈ latticePoints a b n,
            g_seq n (ofRealVec x) z * Complex.exp ((n : ℂ) * f (ofRealVec x) z)) -
        (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (n : ℝ) : ℂ) ^ k *
          ∫ x in closedBox (fun j ↦ halfInt (⌊(n : ℝ) * a j⌋ + 1) n)
              (fun j ↦ halfInt ⌈(n : ℝ) * b j⌉ n),
            g_seq n (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z *
              Complex.exp ((n : ℂ) * f (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z))‖ <
        ε / 2 := by
  set C_π : ℝ := ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹
  have hCπ_pos : 0 < C_π := inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hCπ_norm : ‖(((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹‖ = C_π := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  set L_box : ℝ := max 1 (3 * δ₀)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  set A_ap : ℝ := C_π * (k : ℝ) * L_box ^ k * M_g; have hA_ap_pos : 0 < A_ap := by positivity
  obtain ⟨N_end, hN_end⟩ := exists_nat_gt (2 / d_B)
  obtain ⟨N_exp, hN_exp⟩ := exists_nat_gt (1 / (Real.pi * s))
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N_end,
    Filter.eventually_ge_atTop N_exp, hgn_bd,
    (tendsto_sqrt_pow_mul_exp_neg k hγ).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (4 * A_ap * (6 * s)))),
    (tendsto_sqrt_pow_mul_exp_neg k (by positivity : 0 < Real.pi * s)).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (16 * A_ap)))]
    with n hn1 hn_end hn_exp hgn hγ_ev hs_ev z hz
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  have hbox_n := fun j ↦ halfInt_box_props hd_B hdb_box
    (hN_end.trans_le (Nat.cast_le.mpr hn_end)) j
  let m₁ : Fin k → ℤ := fun j ↦ ⌊(n : ℝ) * a j⌋ + 1
  let m₂ : Fin k → ℤ := fun j ↦ ⌈(n : ℝ) * b j⌉
  let Tn : Set (Fin k → ℂ) :=
    Set.univ.pi fun j ↦ Set.Icc (halfInt (m₁ j) n) (halfInt (m₂ j) n) ×ℂ Set.Icc (-s) s
  have hTn_sub : Tn ⊆ enlargedTube a b d_B s := fun w hw j _ ↦
    ⟨⟨(hbox_n j).1.1.trans (hw j trivial).1.1, (hw j trivial).1.2.trans (hbox_n j).2.1.2⟩,
      (hw j trivial).2⟩
  let S_n : ℂ := ∑ x ∈ latticePoints a b n,
    g_seq n (ofRealVec x) z * Complex.exp ((n : ℂ) * f (ofRealVec x) z)
  let I_n : ℂ := ∫ x in closedBox (fun j ↦ halfInt (m₁ j) n) (fun j ↦ halfInt (m₂ j) n),
    g_seq n (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z *
      Complex.exp ((n : ℂ) * f (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z)
  have hsum_eq : S_n = ∑ m ∈ Fintype.piFinset (fun j ↦ Finset.Ico (m₁ j) (m₂ j)),
      g_seq n (fun j ↦ (((m j : ℝ) / (n : ℝ) : ℝ) : ℂ)) z *
        Complex.exp ((n : ℂ) * f (fun j ↦ (((m j : ℝ) / (n : ℝ) : ℝ) : ℂ)) z) := by
    dsimp only [S_n]; rw [sum_latticePoints_eq a b hn_pos.ne']
    simp only [latticeIntPoints, hn_pos.ne', ↓reduceIte, m₁, m₂]; rfl
  have hAP := abelPlana_shift_bound_pi hn_pos (fun j ↦ (hbox_n j).2.2) hs (le_max_left 1 (3 * δ₀))
    (by positivity : 0 ≤ M_g * Real.exp (-(n : ℝ) * γ))
    (by positivity : 0 ≤ M_g * Real.exp (Real.pi * (n : ℝ) * s))
    (fun j ↦ (by linarith [(hbox_n j).1.1, (hbox_n j).2.1.2, (hbox_dist j).1, (hbox_dist j).2,
      hdb_le] : _ ≤ 3 * δ₀).trans (le_max_right _ _)) (hp_im z hz)
    (H := fun w ↦ g_seq n w z * Complex.exp ((n : ℂ) * f w z))
    (((hg_diff n z hz).mono hTn_sub).mul
      (Complex.differentiable_exp.comp_differentiableOn
        (differentiableOn_const _ |>.mul ((hf_diff z hz).mono hTn_sub))))
    (fun w hw ⟨j, hj⟩ ↦ by
      rw [norm_mul, Complex.norm_exp, show ((n : ℂ) * f w z).re = (n : ℝ) * (f w z).re by
        simp [Complex.mul_re]]
      have hdist : d_B / 2 ≤ |(w j).re - x₀ j| := by
        rcases hj with hj | hj
        · rw [abs_sub_comm]
          exact le_trans (by linarith [(hbox_n j).1.2, (hdb_box j).1]) (le_abs_self _)
        · exact le_trans (by linarith [(hbox_n j).2.1.1, (hdb_box j).2]) (le_abs_self _)
      exact mul_le_mul (hgn w (hTn_sub hw) z hz)
        (Real.exp_le_exp.mpr (by nlinarith [hf_bdry z hz w (hTn_sub hw) ⟨j, hdist⟩]))
        (Real.exp_nonneg _) hMg.le)
    (fun w hw ↦ by
      rw [norm_mul, Complex.norm_exp, show ((n : ℂ) * f w z).re = (n : ℝ) * (f w z).re by
        simp [Complex.mul_re]]
      exact mul_le_mul (hgn w (hTn_sub hw) z hz)
        (Real.exp_le_exp.mpr (by nlinarith [hf_tube z hz w (hTn_sub hw)]))
        (Real.exp_nonneg _) hMg.le)
  have h2pin_fac : (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℂ) ^ k) := by
    exact_mod_cast (show (2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) =
        (2 * Real.pi) ^ ((k : ℝ) / 2) * (Real.sqrt (n : ℝ)) ^ k by
      rw [Real.mul_rpow (by positivity) hnr_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast _ k, ← Real.rpow_mul hnr_pos.le]; congr 2; ring)
  have hnk_fac : ((Real.sqrt (n : ℝ) : ℂ) ^ k)⁻¹ * (n : ℂ) ^ k = (Real.sqrt (n : ℝ) : ℂ) ^ k := by
    rw [show (n : ℂ) ^ k = (Real.sqrt (n : ℝ) : ℂ) ^ k * (Real.sqrt (n : ℝ) : ℂ) ^ k by
        rw [← mul_pow, ← sq]; congr 1; exact_mod_cast (Real.sq_sqrt hnr_pos.le).symm,
      inv_mul_cancel_left₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hsq_pos.ne'))]
  change ‖(((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * S_n -
      (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (n : ℝ) : ℂ) ^ k * I_n)‖ < _
  rw [show (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * S_n -
        (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (n : ℝ) : ℂ) ^ k * I_n) =
        (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * (S_n - (n : ℂ) ^ k * I_n) by
      rw [mul_sub]; congr 1; rw [h2pin_fac, mul_inv, mul_assoc]; congr 1; rw [← mul_assoc, hnk_fac],
    hsum_eq, norm_mul, h2pin_fac, mul_inv, norm_mul, hCπ_norm, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
  set E2 : ℝ := 2 * Real.exp (-2 * Real.pi * (n : ℝ) * s) /
    (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))
  have hE2_le :
      E2 * Real.exp (Real.pi * (n : ℝ) * s) ≤ 4 * Real.exp (-(Real.pi * s) * (n : ℝ)) := by
    have h2 : (2 : ℝ) ≤ 2 * Real.pi * (n : ℝ) * s := by
      have := (div_lt_iff₀ (by positivity : 0 < Real.pi * s)).mp
        (hN_exp.trans_le (Nat.cast_le.mpr hn_exp)); nlinarith
    have hexp2 : Real.exp (-2 * Real.pi * (n : ℝ) * s) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith : -2 * Real.pi * (n : ℝ) * s ≤ -2)).trans <| by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have hexp_mul : Real.exp (-2 * Real.pi * (n : ℝ) * s) * Real.exp (Real.pi * (n : ℝ) * s) =
        Real.exp (-(Real.pi * s) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    simp only [E2]; rw [div_mul_eq_mul_div, mul_assoc, hexp_mul, div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_nonneg (-(Real.pi * s) * (n : ℝ))]
  have hsq_nk : ((Real.sqrt (n : ℝ)) ^ k)⁻¹ * (n : ℝ) ^ k = (Real.sqrt (n : ℝ)) ^ k := by
    rw [show (n : ℝ) ^ k = (Real.sqrt (n : ℝ)) ^ k * (Real.sqrt (n : ℝ)) ^ k by
      rw [← mul_pow, ← sq, Real.sq_sqrt hnr_pos.le]]
    exact inv_mul_cancel_left₀ (pow_ne_zero k hsq_pos.ne') _
  have h1 := mul_le_mul_of_nonneg_left hAP (by positivity : 0 ≤ C_π * ((Real.sqrt (n : ℝ)) ^ k)⁻¹)
  have hbound : C_π * ((Real.sqrt (n : ℝ)) ^ k)⁻¹ * ((k : ℝ) * (n : ℝ) ^ k * L_box ^ k *
      (6 * s * (M_g * Real.exp (-(n : ℝ) * γ)) + E2 * (M_g * Real.exp (Real.pi * (n : ℝ) * s)))) ≤
      A_ap * (6 * s) * ((Real.sqrt (n : ℝ)) ^ k * Real.exp (-γ * (n : ℝ))) +
        4 * A_ap * ((Real.sqrt (n : ℝ)) ^ k * Real.exp (-(Real.pi * s) * (n : ℝ))) := by
    have hmul_eq : C_π * ((Real.sqrt (n : ℝ)) ^ k)⁻¹ * ((k : ℝ) * (n : ℝ) ^ k * L_box ^ k) =
        C_π * (k : ℝ) * L_box ^ k * (Real.sqrt (n : ℝ)) ^ k := by
      calc _ = C_π * (k : ℝ) * L_box ^ k * (((Real.sqrt (n : ℝ)) ^ k)⁻¹ * (n : ℝ) ^ k) := by ring
        _ = _ := by rw [hsq_nk]
    have hinner : 6 * s * (M_g * Real.exp (-(n : ℝ) * γ)) +
        E2 * (M_g * Real.exp (Real.pi * (n : ℝ) * s)) ≤
        M_g * (6 * s * Real.exp (-γ * (n : ℝ)) + 4 * Real.exp (-(Real.pi * s) * (n : ℝ))) := by
      rw [show -(n : ℝ) * γ = -γ * (n : ℝ) by ring]; nlinarith [hE2_le]
    rw [← mul_assoc, hmul_eq]
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by simp only [A_ap]; ring)
  rw [lt_div_iff₀ (by positivity : 0 < 4 * A_ap * (6 * s))] at hγ_ev
  rw [lt_div_iff₀ (by positivity : 0 < 16 * A_ap)] at hs_ev
  linarith [h1.trans hbound]

private lemma pointwise_gaussian_approx {g_n g_w g_p exp_f ψ rem : ℂ} {M_g δ : ℝ}
    (hMg : 0 ≤ M_g) (hδ : 0 ≤ δ) (hexp_le : ‖exp_f‖ ≤ 1) (hψ_le : ‖ψ‖ ≤ 1)
    (hgp : ‖g_p‖ ≤ M_g) (hP1 : ‖g_n - g_w‖ ≤ δ) (hP2 : ‖g_w - g_p‖ ≤ δ)
    (hrem1 : ‖rem‖ ≤ 1) (hrem2 : 2 * M_g * ‖rem‖ ≤ δ) (hexp_eq : exp_f = ψ * Complex.exp rem) :
    ‖g_n * exp_f - g_p * ψ‖ ≤ 3 * δ := by
  have hP3 : ‖g_p * (exp_f - ψ)‖ ≤ δ := by
    rw [hexp_eq, show ψ * Complex.exp rem - ψ = ψ * (Complex.exp rem - 1) by ring,
      norm_mul, norm_mul]
    exact (mul_le_mul hgp (mul_le_mul hψ_le (Complex.norm_exp_sub_one_le hrem1)
      (norm_nonneg _) zero_le_one) (by positivity) hMg).trans (by linarith)
  rw [show g_n * exp_f - g_p * ψ =
      (g_n - g_w) * exp_f + (g_w - g_p) * exp_f + g_p * (exp_f - ψ) by ring]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_mul (g_n - g_w), norm_mul (g_w - g_p)]
  exact (add_le_add (add_le_add (mul_le_mul hP1 hexp_le (norm_nonneg _) hδ)
    (mul_le_mul hP2 hexp_le (norm_nonneg _) hδ)) hP3).trans_eq (by ring)

private lemma rescaled_integral_gaussian_limit {k k_par : ℕ}
    {a b x₀ : Fin k → ℝ} {δ₀ d_B s c₀ C₃ M_g ε : ℝ}
    (hd_B : 0 < d_B) (hc₀ : 0 < c₀) (hC₃ : 0 ≤ C₃) (hMg : 0 < M_g) (hε : 0 < ε) (hdb_le : d_B ≤ δ₀)
    (hbox_dist : ∀ j, x₀ j - a j ≤ δ₀ ∧ b j - x₀ j ≤ δ₀)
    (hdb_box : ∀ j, d_B ≤ x₀ j - a j ∧ d_B ≤ b j - x₀ j)
    {f : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    {g_seq : ℕ → (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    {g : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    {p : (Fin k_par → ℂ) → (Fin k → ℂ)}
    {H : (Fin k_par → ℂ) → Matrix (Fin k) (Fin k) ℂ}
    {K : Set (Fin k_par → ℂ)} (hK : IsCompact K)
    (hf_diff : ∀ z ∈ K, DifferentiableOn ℂ (fun w ↦ f w z) (enlargedTube a b d_B s))
    (hg_diff : ∀ n, ∀ z ∈ K, DifferentiableOn ℂ (fun w ↦ g_seq n w z) (enlargedTube a b d_B s))
    (hg_unif : TendstoUniformlyOn (fun n ↦ Function.uncurry (g_seq n)) (Function.uncurry g) atTop
      (enlargedTube a b d_B s ×ˢ K))
    (hg_cont : ContinuousOn (Function.uncurry g) (enlargedTube a b d_B s ×ˢ K))
    (hg_bd : ∀ w ∈ enlargedTube a b d_B s, ∀ z ∈ K, ‖g w z‖ ≤ M_g)
    (hgn_bd : ∀ᶠ n in atTop, ∀ w ∈ enlargedTube a b d_B s, ∀ z ∈ K, ‖g_seq n w z‖ ≤ M_g)
    (hp_close : ∀ z ∈ K, ∀ j, |(p z j).re - x₀ j| ≤ d_B / 4 ∧ |(p z j).im| ≤ s)
    (hf_real_ub : ∀ z ∈ K, ∀ u : Fin k → ℝ, ‖u‖ ≤ 2 * δ₀ →
      (f (p z + ofRealVec u) z).re ≤ -(c₀ / 8) * ∑ i, u i ^ 2)
    (hf_taylor : ∀ z ∈ K, ∀ u : Fin k → ℝ, ‖u‖ ≤ 2 * δ₀ →
      ‖f (p z + ofRealVec u) z + (1 / 2 : ℂ) * complexQuadForm (H z) u‖ ≤ C₃ * ‖u‖ ^ 3)
    (hH_lb : ∀ z ∈ K, ∀ u : Fin k → ℝ,
      (c₀ / 2) * ∑ i, u i ^ 2 ≤ dotProduct u (((H z).map Complex.re).mulVec u)) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖(((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (n : ℝ) : ℂ) ^ k *
          ∫ x in closedBox (fun j ↦ halfInt (⌊(n : ℝ) * a j⌋ + 1) n)
              (fun j ↦ halfInt ⌈(n : ℝ) * b j⌉ n),
            g_seq n (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z *
              Complex.exp ((n : ℂ) * f (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z)) -
        (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * (g (p z) z *
          ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (H z) u))‖ < ε / 2 := by
  have hT_comp : IsCompact (enlargedTube a b d_B s) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc.reProdIm isCompact_Icc
  have hp_mem_T : ∀ z ∈ K, p z ∈ enlargedTube a b d_B s := fun z hz j _ ↦
    ⟨⟨by linarith [(abs_le.mp (hp_close z hz j).1).1, (hdb_box j).1],
      by linarith [(abs_le.mp (hp_close z hz j).1).2, (hdb_box j).2]⟩,
      abs_le.mp (hp_close z hz j).2⟩
  set C_π : ℝ := ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹
  have hCπ_pos : 0 < C_π := inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hCπ_norm : ‖(((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹‖ = C_π := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  let env : (Fin k → ℝ) → ℝ := fun u ↦ M_g * Real.exp (-(c₀ / 8) * ∑ i, u i ^ 2)
  have henv_nn : ∀ u, 0 ≤ env u := fun _ ↦ by positivity
  have henv_int : Integrable env :=
    (integrable_exp_neg_mul_sum_sq (by positivity : 0 < c₀ / 8)).const_mul M_g
  obtain ⟨R, hR1, hR_tail⟩ := exists_closedBall_tail_integral_lt
    (fun u ↦ mul_nonneg zero_le_two (henv_nn u)) (henv_int.const_mul 2)
    (by positivity : 0 < ε / (4 * C_π))
  have hR_pos : 0 < R := by linarith
  set δ_ball : ℝ := ε / (12 * C_π * (2 * R) ^ k); have hδ_ball_pos : 0 < δ_ball := by positivity
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hT_comp.prod hK).uniformContinuousOn_of_continuous hg_cont) δ_ball hδ_ball_pos
  obtain ⟨N_end, hN_end⟩ := exists_nat_gt (2 / d_B)
  obtain ⟨N_ball, hN_ball⟩ := exists_nat_gt ((2 * R / d_B) ^ 2)
  obtain ⟨N_uc, hN_uc⟩ := exists_nat_gt ((R / η_uc) ^ 2)
  obtain ⟨N_tay1, hN_tay1⟩ := exists_nat_gt ((C₃ * R ^ 3) ^ 2)
  obtain ⟨N_tay2, hN_tay2⟩ := exists_nat_gt ((2 * M_g * C₃ * R ^ 3 / δ_ball) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N_end,
    Filter.eventually_ge_atTop N_ball, Filter.eventually_ge_atTop N_uc,
    Filter.eventually_ge_atTop N_tay1, Filter.eventually_ge_atTop N_tay2, hgn_bd,
    Metric.tendstoUniformlyOn_iff.mp hg_unif δ_ball hδ_ball_pos]
    with n hn1 hn_end hn_ball hn_uc hn_tay1 hn_tay2 hgn hunif z hz
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  set s_n : ℝ := (Real.sqrt (n : ℝ))⁻¹; have hsn_pos : 0 < s_n := inv_pos.mpr hsq_pos
  have hbox_n := fun j ↦ halfInt_box_props hd_B hdb_box
    (hN_end.trans_le (Nat.cast_le.mpr hn_end)) j
  let a_n : Fin k → ℝ := fun j ↦ halfInt (⌊(n : ℝ) * a j⌋ + 1) n
  let b_n : Fin k → ℝ := fun j ↦ halfInt ⌈(n : ℝ) * b j⌉ n
  let y : Fin k → ℝ := fun j ↦ (p z j).re
  let E_n : Set (Fin k → ℝ) :=
    closedBox (fun j ↦ (a_n j - y j) / s_n) (fun j ↦ (b_n j - y j) / s_n)
  let Φ_n : (Fin k → ℝ) → ℂ := fun u ↦
    g_seq n (p z + ofRealVec (s_n • u)) z * Complex.exp ((n : ℂ) * f (p z + ofRealVec (s_n • u)) z)
  let Ψ : (Fin k → ℝ) → ℂ := fun u ↦ Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (H z) u)
  have hresc : (Real.sqrt (n : ℝ) : ℂ) ^ k *
      (∫ x in closedBox a_n b_n,
        g_seq n (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z *
          Complex.exp ((n : ℂ) * f (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z)) =
      ∫ u in E_n, Φ_n u := by
    have h1 := integral_closedBox_affine_rescale hsn_pos y a_n b_n
      (fun x ↦ g_seq n (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z *
        Complex.exp ((n : ℂ) * f (fun j ↦ (x j : ℂ) + ((p z j).im : ℂ) * I) z))
    have h2 : ∀ u : Fin k → ℝ,
        (fun j ↦ (((y + s_n • u) j : ℝ) : ℂ) + ((p z j).im : ℂ) * I) =
        p z + ofRealVec (s_n • u) := fun u ↦ by
      ext j; apply Complex.ext <;> simp [y, ofRealVec]
    simp_rw [h2] at h1
    rw [h1, ← mul_assoc, show (s_n : ℂ) ^ k = ((Real.sqrt (n : ℝ) : ℂ) ^ k)⁻¹ by
      simp [s_n, Complex.ofReal_inv, inv_pow],
      mul_inv_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hsq_pos.ne')), one_mul]
  have hEn_meas : MeasurableSet E_n := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hEn_coord : ∀ u ∈ E_n, ∀ j, a_n j - y j ≤ s_n * u j ∧ s_n * u j ≤ b_n j - y j :=
    fun u hu j ↦ by
      have hju := hu j trivial
      simp only [Set.mem_Icc, div_le_iff₀ hsn_pos, le_div_iff₀ hsn_pos] at hju
      exact ⟨by linarith, by linarith⟩
  have hEn_mem_T : ∀ u ∈ E_n, p z + ofRealVec (s_n • u) ∈ enlargedTube a b d_B s :=
    fun u hu j _ ↦ by
      have hc := hEn_coord u hu j; have hb := hbox_n j
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [y, ofRealVec] using (by linarith [hb.1.1] : a j - d_B / 4 ≤ y j + s_n * u j)
      · simpa [y, ofRealVec] using (by linarith [hb.2.1.2] : y j + s_n * u j ≤ b j + d_B / 4)
      · simpa [ofRealVec] using abs_le.mp (hp_close z hz j).2
  have hEn_norm : ∀ u ∈ E_n, ‖s_n • u‖ ≤ 2 * δ₀ := fun u hu ↦
    (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j ↦ by
      have hc := hEn_coord u hu j; have hy := abs_le.mp (hp_close z hz j).1
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hbox_n j).1.1, (hbox_dist j).1, hdb_le],
        by linarith [(hbox_n j).2.1.2, (hbox_dist j).2, hdb_le]⟩
  have hΦ_env : ∀ u ∈ E_n, ‖Φ_n u‖ ≤ env u := fun u hu ↦ by
    rw [norm_mul, Complex.norm_exp,
      show ((n : ℂ) * f (p z + ofRealVec (s_n • u)) z).re =
        (n : ℝ) * (f (p z + ofRealVec (s_n • u)) z).re by simp [Complex.mul_re]]
    have hf_u := hf_real_ub z hz (s_n • u) (hEn_norm u hu)
    rw [show ∑ i : Fin k, ((s_n • u) i) ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin k, u i ^ 2 by
      simp only [s_n, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hnr_pos.le,
        ← Finset.mul_sum]] at hf_u
    exact mul_le_mul (hgn _ (hEn_mem_T u hu) z hz) (Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_left hf_u hnr_pos.le).trans_eq (by field_simp [hnr_pos.ne']))
      (Real.exp_nonneg _) hMg.le
  have hΨ_env : ∀ u : Fin k → ℝ, ‖g (p z) z * Ψ u‖ ≤ env u := fun u ↦ by
    rw [norm_mul, Complex.norm_exp, show (-(1 / 2 : ℂ) * complexQuadForm (H z) u).re =
      -(1 / 2) * dotProduct u (((H z).map Complex.re).mulVec u) by
        rw [← re_complexQuadForm]; simp [Complex.mul_re, Complex.neg_re]]
    have hsum_nn : 0 ≤ ∑ i : Fin k, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact mul_le_mul (hg_bd (p z) (hp_mem_T z hz) z hz)
      (Real.exp_le_exp.mpr (by nlinarith [hH_lb z hz u])) (Real.exp_nonneg _) hMg.le
  have hΦ_int : Integrable (E_n.indicator Φ_n) := by
    have hmap : Continuous (fun u : Fin k → ℝ ↦ p z + ofRealVec (s_n • u)) :=
      continuous_const.add (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_apply j)))
    exact ((((hg_diff n z hz).continuousOn.comp hmap.continuousOn hEn_mem_T).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((hf_diff z hz).continuousOn.comp hmap.continuousOn
          hEn_mem_T)))).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).integrable_indicator hEn_meas
  have hΨ_int : Integrable (fun u ↦ g (p z) z * Ψ u) :=
    henv_int.mono' (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_complexQuadForm (H z))))).aestronglyMeasurable
      (Eventually.of_forall hΨ_env)
  have hdiff_env : ∀ u : Fin k → ℝ, ‖E_n.indicator Φ_n u - g (p z) z * Ψ u‖ ≤ 2 * env u :=
    fun u ↦ (norm_sub_le _ _).trans <| by
      have h1 : ‖E_n.indicator Φ_n u‖ ≤ env u := by
        by_cases hu : u ∈ E_n
        · rw [Set.indicator_of_mem hu]; exact hΦ_env u hu
        · rw [Set.indicator_of_notMem hu, norm_zero]; exact henv_nn u
      linarith [hΨ_env u]
  have hball_sub : closedBall (0 : Fin k → ℝ) R ⊆ E_n := fun u hu j _ ↦ by
    have hR_le : R ≤ Real.sqrt (n : ℝ) * (d_B / 2) := by
      have := (div_lt_iff₀ hd_B).mp
        ((Real.lt_sqrt (by positivity)).mpr (hN_ball.trans_le (Nat.cast_le.mpr hn_ball)))
      linarith
    have huj' := abs_le.mp (by
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm u j).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hu))
    have hy := abs_le.mp (hp_close z hz j).1
    have h1 : y j - a_n j ≥ d_B / 2 := by linarith [(hbox_n j).1.2, (hdb_box j).1]
    have h2 : b_n j - y j ≥ d_B / 2 := by linarith [(hbox_n j).2.1.1, (hdb_box j).2]
    simp only [Set.mem_Icc, s_n, div_inv_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
  have hball_pt : ∀ u ∈ closedBall (0 : Fin k → ℝ) R,
      ‖E_n.indicator Φ_n u - g (p z) z * Ψ u‖ ≤ 3 * δ_ball := fun u hu ↦ by
    have huE : u ∈ E_n := hball_sub hu; rw [Set.indicator_of_mem huE]
    let w_n : Fin k → ℂ := p z + ofRealVec (s_n • u)
    have hwT : w_n ∈ enlargedTube a b d_B s := hEn_mem_T u huE
    have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hnorm_u : ‖s_n • u‖ ≤ R / Real.sqrt (n : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hsn_pos.le]; simp only [s_n, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right huR hsq_pos.le
    have hdist_w : ‖w_n - p z‖ ≤ R / Real.sqrt (n : ℝ) := by
      simpa [w_n, Pi.norm_def, ofRealVec] using hnorm_u
    have hqf : complexQuadForm (H z) (s_n • u) = (n : ℂ)⁻¹ * complexQuadForm (H z) u := by
      simp only [complexQuadForm, dotProduct, Matrix.mulVec, ofRealVec, Pi.smul_apply,
        smul_eq_mul, s_n, Complex.ofReal_mul, Complex.ofReal_inv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq2 : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hnr_pos.le
      rw [← hsq2]; field_simp [Complex.ofReal_ne_zero.mpr hsq_pos.ne']
    let rem : ℂ := (n : ℂ) * (f w_n z + (1 / 2 : ℂ) * complexQuadForm (H z) (s_n • u))
    have hrem_norm : ‖rem‖ ≤ C₃ * R ^ 3 / Real.sqrt (n : ℝ) := by
      have ht_bd := (hf_taylor z hz (s_n • u) (hEn_norm u huE)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_u 3) hC₃)
      have hsq_eq :
          (n : ℝ) * (C₃ * (R / Real.sqrt (n : ℝ)) ^ 3) = C₃ * R ^ 3 / Real.sqrt (n : ℝ) := by
        conv_lhs => arg 1; rw [(Real.sq_sqrt hnr_pos.le).symm]
        rw [div_pow]; field_simp [hsq_pos.ne']
      rw [show ‖rem‖ = (n : ℝ) * ‖f w_n z + (1 / 2 : ℂ) * complexQuadForm (H z) (s_n • u)‖ by
        simp [rem]]
      exact (mul_le_mul_of_nonneg_left ht_bd hnr_pos.le).trans_eq hsq_eq
    refine pointwise_gaussian_approx (g_w := g w_n z) (M_g := M_g) (δ := δ_ball) (rem := rem)
      hMg.le hδ_ball_pos.le ?_ ?_ (hg_bd (p z) (hp_mem_T z hz) z hz) ?_ ?_ ?_ ?_ ?_
    · rw [Complex.norm_exp, show ((n : ℂ) * f w_n z).re = (n : ℝ) * (f w_n z).re by
        simp [Complex.mul_re]]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hnr_pos.le
        ((hf_real_ub z hz (s_n • u) (hEn_norm u huE)).trans
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))))
    · rw [Complex.norm_exp, show (-(1 / 2 : ℂ) * complexQuadForm (H z) u).re =
        -(1 / 2) * dotProduct u (((H z).map Complex.re).mulVec u) by
          rw [← re_complexQuadForm]; simp [Complex.mul_re, Complex.neg_re]]
      have hsum_nn : 0 ≤ ∑ i : Fin k, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      exact Real.exp_le_one_iff.mpr (by nlinarith [hH_lb z hz u])
    · have := hunif (w_n, z) ⟨hwT, hz⟩; rw [dist_comm, dist_eq_norm] at this; exact this.le
    · have hsq : R / η_uc < Real.sqrt (n : ℝ) :=
        (Real.lt_sqrt (by positivity)).mpr (hN_uc.trans_le (Nat.cast_le.mpr hn_uc))
      have hdist_lt : dist (w_n, z) (p z, z) < η_uc := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact hdist_w.trans_lt ((div_lt_iff₀ hsq_pos).mpr
          (by have := (div_lt_iff₀ hη_uc_pos).mp hsq; linarith))
      simpa [Function.uncurry, dist_eq_norm] using
        (hη_uc (w_n, z) ⟨hwT, hz⟩ (p z, z) ⟨hp_mem_T z hz, hz⟩ hdist_lt).le
    · exact hrem_norm.trans ((div_le_one hsq_pos).mpr
        ((Real.lt_sqrt (by positivity)).mpr (hN_tay1.trans_le (Nat.cast_le.mpr hn_tay1))).le)
    · have hsq : 2 * M_g * C₃ * R ^ 3 / δ_ball < Real.sqrt (n : ℝ) :=
        (Real.lt_sqrt (by positivity)).mpr (hN_tay2.trans_le (Nat.cast_le.mpr hn_tay2))
      have h1 : 2 * M_g * ‖rem‖ ≤ 2 * M_g * C₃ * R ^ 3 / Real.sqrt (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hrem_norm (by positivity)).trans_eq (by ring)
      exact h1.trans ((div_le_iff₀ hsq_pos).mpr
        (by have := (div_lt_iff₀ hδ_ball_pos).mp hsq; linarith))
    · rw [← Complex.exp_add]; congr 1; simp only [rem, hqf]
      field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']; ring
  have hsplit : ∫ u : Fin k → ℝ, (E_n.indicator Φ_n u - g (p z) z * Ψ u) =
      (∫ u in closedBall (0 : Fin k → ℝ) R, (E_n.indicator Φ_n u - g (p z) z * Ψ u)) +
      ∫ u in (closedBall (0 : Fin k → ℝ) R)ᶜ, (E_n.indicator Φ_n u - g (p z) z * Ψ u) :=
    (MeasureTheory.integral_add_compl measurableSet_closedBall (hΦ_int.sub hΨ_int)).symm
  rw [← mul_sub, norm_mul, hCπ_norm, hresc, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_indicator hEn_meas, ← MeasureTheory.integral_sub hΦ_int hΨ_int, hsplit]
  have hball_int : ‖∫ u in closedBall (0 : Fin k → ℝ) R,
      (E_n.indicator Φ_n u - g (p z) z * Ψ u)‖ ≤ ε / (4 * C_π) := by
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := closedBall (0 : Fin k → ℝ) R) (C := 3 * δ_ball)
      (isCompact_closedBall _ _).measure_lt_top hball_pt
    rw [measureReal_def, volume_closedBall_zero hR_pos.le] at hle
    exact hle.trans_eq (by
      simp only [δ_ball]; field_simp [hCπ_pos.ne', (by positivity : (2 * R) ^ k ≠ 0)]; ring)
  have htail_int : ‖∫ u in (closedBall (0 : Fin k → ℝ) R)ᶜ,
      (E_n.indicator Φ_n u - g (p z) z * Ψ u)‖ < ε / (4 * C_π) :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans_lt <|
      (MeasureTheory.setIntegral_mono_on (hΦ_int.sub hΨ_int).norm.integrableOn
        (henv_int.const_mul 2).integrableOn measurableSet_closedBall.compl
        (fun u _ ↦ hdiff_env u)).trans_lt hR_tail
  have hsum_lt := (norm_add_le _ _).trans_lt <|
    (add_lt_add_of_le_of_lt hball_int htail_int).trans_eq (by ring : _ = ε / (2 * C_π))
  exact (mul_lt_mul_of_pos_left hsum_lt hCπ_pos).trans_eq (by field_simp [hCπ_pos.ne'])

private lemma real_tube_bound_at_base {k : ℕ} {x₀ a b : Fin k → ℝ}
    {δ₀ d_B s c₀ C₃ R₁ : ℝ} (hδ₀ : 0 < δ₀) (hs : 0 < s) (hc₀ : 0 < c₀) (hC₃ : 0 ≤ C₃)
    (hdb_le : d_B ≤ δ₀) (hs_le : s ≤ δ₀) (h3δ₀ : 3 * δ₀ ≤ R₁ / 8) (h8C₃ : 8 * C₃ * δ₀ ≤ c₀ / 4)
    (hbox_dist : ∀ j, x₀ j - a j ≤ δ₀ ∧ b j - x₀ j ≤ δ₀)
    {φ : (Fin k → ℂ) → ℂ} {H₀ : Matrix (Fin k) (Fin k) ℂ}
    (hIm : ∀ i j, (H₀ i j).im = 0)
    (hA₀_lb : ∀ u : Fin k → ℝ, c₀ * ∑ i, u i ^ 2 ≤ dotProduct u ((H₀.map Complex.re).mulVec u))
    (htay : ∀ u : Fin k → ℂ, ‖u‖ ≤ R₁ / 8 →
      ‖φ (ofRealVec x₀ + u) + (1 / 2 : ℂ) * dotProduct u (H₀.mulVec u)‖ ≤ C₃ * ‖u‖ ^ 3)
    {w : Fin k → ℂ} (hw : w ∈ enlargedTube a b d_B s) :
    (φ w).re ≤ -(c₀ / 4) * ∑ i, ((w i).re - x₀ i) ^ 2 +
      ((1 / 2) * (∑ i, ∑ j, |(H₀ i j).re|) + 4 * C₃ * δ₀ + 1) * s ^ 2 := by
  let v : Fin k → ℝ := fun j ↦ (w j).re - x₀ j
  let y : Fin k → ℝ := fun j ↦ (w j).im
  have hv_norm : ‖v‖ ≤ 2 * δ₀ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
    have hj := (hw j trivial).1; have hb := hbox_dist j
    simp only [v, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hj.1, hb.1, hdb_le], by linarith [hj.2, hb.2, hdb_le]⟩
  have hy_norm : ‖y‖ ≤ s := (pi_norm_le_iff_of_nonneg hs.le).mpr fun j ↦ by
    simp only [y, Real.norm_eq_abs, abs_le]; exact (hw j trivial).2
  let u : Fin k → ℂ := ofRealVec v + I • ofRealVec y
  have hw_eq : ofRealVec x₀ + u = w := by ext j; apply Complex.ext <;> simp [u, v, y, ofRealVec]
  have hu_norm : ‖u‖ ≤ ‖v‖ + ‖y‖ := (norm_add_le _ _).trans <| by
    rw [show ‖ofRealVec v‖ = ‖v‖ by simp [Pi.norm_def, ofRealVec], norm_smul, Complex.norm_I,
      one_mul, show ‖ofRealVec y‖ = ‖y‖ by simp [Pi.norm_def, ofRealVec]]
  have hre_rem : (φ w).re + (1 / 2) * (dotProduct u (H₀.mulVec u)).re ≤ C₃ * ‖u‖ ^ 3 := by
    have h1 := (Complex.re_le_norm _).trans (htay u (hu_norm.trans (by linarith)))
    rw [hw_eq] at h1; simpa [Complex.add_re, Complex.mul_re] using h1
  have hcube : ‖u‖ ^ 3 ≤ 4 * (‖v‖ ^ 3 + ‖y‖ ^ 3) :=
    (pow_le_pow_left₀ (norm_nonneg _) hu_norm 3).trans
      (by nlinarith [sq_nonneg (‖v‖ - ‖y‖), norm_nonneg v, norm_nonneg y])
  have hv_cube : 4 * C₃ * ‖v‖ ^ 3 ≤ (c₀ / 4) * ∑ i, v i ^ 2 := by
    have h1 : ‖v‖ ^ 3 ≤ (2 * δ₀) * ‖v‖ ^ 2 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hv_norm (sq_nonneg _)
    exact (by nlinarith : 4 * C₃ * ‖v‖ ^ 3 ≤ (8 * C₃ * δ₀) * ‖v‖ ^ 2).trans
      (mul_le_mul h8C₃ (pi_norm_sq_le_sum_sq v) (sq_nonneg _) (by positivity))
  have hy_cube : 4 * C₃ * ‖y‖ ^ 3 ≤ 4 * C₃ * δ₀ * s ^ 2 := by
    have h1 : ‖y‖ ^ 3 ≤ δ₀ * s ^ 2 := by
      rw [show ‖y‖ ^ 3 = ‖y‖ * ‖y‖ ^ 2 by ring]
      exact mul_le_mul (hy_norm.trans hs_le) (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)
        (sq_nonneg _) hδ₀.le
    nlinarith
  have hy_quad : dotProduct y ((H₀.map Complex.re).mulVec y) ≤
      (∑ i, ∑ j, |(H₀ i j).re|) * s ^ 2 :=
    (abs_le.mp (abs_dotProduct_mulVec_le (H₀.map Complex.re) y)).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  change (φ w).re ≤ -(c₀ / 4) * ∑ i, v i ^ 2 + _
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  nlinarith [hre_rem, re_dotProduct_mulVec_add_I hIm v y, hA₀_lb v,
    hy_quad, hcube, hv_cube, hy_cube]

/-- **Lemma C.1** (`lem:complex-discrete-laplace`, Complex discrete Laplace method):
Let `D ⊆ ℂ^k` and `U ⊆ ℂ^{k_par}` be open neighborhoods of `x₀ ∈ ℝ^k` and `t ∈ ℝ^{k_par}`.
Suppose `f, g_n` are holomorphic on `D × U` with `g_n → g` locally uniformly on `D × U`,
`p : U → D` is holomorphic with `p(t) = x₀`, `f(p(z), z) = 0`, and `∇_x f(p(z), z) = 0`,
`f(x, t)` is real for real `x` near `x₀`, and `H(t) = -D_x^2 f(x₀, t)` is positive definite.
Then for every sufficiently small open coordinate box `B = ∏_j (a_j, b_j)` containing `x₀`,
there exist an open neighborhood `U_B ⊆ U` of `t` and a holomorphic square-root branch
`sqrtDetH : U_B → ℂ` with `sqrtDetH(z)^2 = det H(z)` and `sqrtDetH(t) = √(det H(t)) > 0`
such that
`(2π n)^(-k/2) ∑_{x ∈ B ∩ n⁻¹ ℤ^k} g_n(x, z) exp(n f(x, z)) → g(p(z), z) / sqrtDetH(z)`
locally uniformly for `z ∈ U_B`. -/
theorem complex_discrete_laplace {k k_par : ℕ}
    {D : Set (Fin k → ℂ)} {U : Set (Fin k_par → ℂ)}
    (hD : IsOpen D) (hU : IsOpen U) {x₀ : Fin k → ℝ} {t : Fin k_par → ℝ}
    (hx₀ : ofRealVec x₀ ∈ D) (ht : ofRealVec t ∈ U)
    {f : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    {g_seq : ℕ → (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ} {g : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ (Function.uncurry f) (D ×ˢ U))
    (hg_diff : ∀ n, DifferentiableOn ℂ (Function.uncurry (g_seq n)) (D ×ˢ U))
    (hg_tendsto : TendstoLocallyUniformlyOn (fun n ↦ Function.uncurry (g_seq n))
      (Function.uncurry g) atTop (D ×ˢ U))
    {p : (Fin k_par → ℂ) → (Fin k → ℂ)}
    (hp : DifferentiableOn ℂ p U) (hp_maps : Set.MapsTo p U D)
    (hp_t : p (ofRealVec t) = ofRealVec x₀)
    (hf_zero : ∀ z ∈ U, f (p z) z = 0)
    (hf_crit : ∀ z ∈ U, fderiv ℂ (fun u ↦ f u z) (p z) = 0)
    (hf_real : ∀ᶠ x in 𝓝 x₀, (f (ofRealVec x) (ofRealVec t)).im = 0)
    (hH_posDef : ((-complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec x₀)).map
      Complex.re).PosDef) :
    ∃ δ₀ > 0, ∀ a b : Fin k → ℝ, x₀ ∈ openBox a b → openBox a b ⊆ Metric.ball x₀ δ₀ →
      ∃ (U_B : Set (Fin k_par → ℂ)) (sqrtDetH : (Fin k_par → ℂ) → ℂ),
        IsOpen U_B ∧ ofRealVec t ∈ U_B ∧ U_B ⊆ U ∧
        DifferentiableOn ℂ sqrtDetH U_B ∧
        (∀ z ∈ U_B, sqrtDetH z ≠ 0) ∧
        (∀ z ∈ U_B, sqrtDetH z ^ 2 = (-complexHessian (fun u ↦ f u z) (p z)).det) ∧
        sqrtDetH (ofRealVec t) =
          (Real.sqrt ((-complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec x₀)).map
            Complex.re).det : ℂ) ∧
        TendstoLocallyUniformlyOn
          (fun (n : ℕ) z ↦ (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
            ∑ x ∈ latticePoints a b n,
              g_seq n (ofRealVec x) z * Complex.exp ((n : ℂ) * f (ofRealVec x) z))
          (fun z ↦ g (p z) z / sqrtDetH z)
          atTop U_B := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun a b _ _ ↦ ⟨U, fun _ ↦ 1, hU, ht, subset_rfl, differentiableOn_const 1,
      fun _ _ ↦ one_ne_zero, fun _ _ ↦ by simp [Matrix.det_isEmpty],
      by simp [Matrix.det_isEmpty], ?_⟩⟩
    have hg_comp : TendstoLocallyUniformlyOn (fun n z ↦ g_seq n (p z) z) (fun z ↦ g (p z) z)
        atTop U :=
      hg_tendsto.comp (fun z ↦ (p z, z)) (fun z hz ↦ ⟨hp_maps hz, hz⟩)
        (hp.continuousOn.prodMk continuousOn_id)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hg_comp ⊢
    intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg_comp K hKU hK) ε hε,
      Filter.eventually_ge_atTop 1] with n hn_u hn1 z hz
    have hn0 : n ≠ 0 := by omega
    have hlat : latticeIntPoints a b n = {Fin.elim0} := by
      ext m
      simp only [latticeIntPoints, hn0, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim m Fin.elim0, fun _ j ↦ j.elim0⟩
    have hsum : (∑ x ∈ latticePoints a b n,
        g_seq n (ofRealVec x) z * Complex.exp ((n : ℂ) * f (ofRealVec x) z)) = g_seq n (p z) z := by
      rw [sum_latticePoints_eq a b hn0, hlat, Finset.sum_singleton,
        show ofRealVec (fun j : Fin 0 ↦ ((Fin.elim0 j : ℤ) : ℝ) / (n : ℝ)) = p z from
          Subsingleton.elim _ _, hf_zero z (hKU hz), mul_zero, Complex.exp_zero, mul_one]
    simpa [hsum] using hn_u z hz
  have hne_k : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let z₀ : Fin k_par → ℂ := ofRealVec t; let w₀ : Fin k → ℂ := ofRealVec x₀
  let H : (Fin k_par → ℂ) → Matrix (Fin k) (Fin k) ℂ :=
    fun z ↦ -complexHessian (fun u ↦ f u z) (p z)
  let A₀ : Matrix (Fin k) (Fin k) ℝ := (H z₀).map Complex.re
  have hA₀ : A₀.PosDef := by simpa [A₀, H, z₀, hp_t] using hH_posDef
  obtain ⟨c₀, hc₀, hc₀_lb⟩ := posDef_quadForm_lower_bound hA₀
  have hH₀_im : ∀ i j, (H z₀ i j).im = 0 := fun i j ↦ by
    have hf0 : DifferentiableOn ℂ (fun u ↦ f u z₀) D :=
      hf.comp (differentiableOn_id.prodMk (differentiableOn_const z₀)) fun u hu ↦ ⟨hu, ht⟩
    simpa [H, z₀, hp_t] using complexHessian_im_eq_zero_of_eventually_real hD hf0 hx₀ hf_real i j
  have hH_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) U := fun i j ↦
    (differentiableOn_complexHessian_entry hD hU hf hp hp_maps i j).neg
  have hH_symm : ∀ z ∈ U, (H z).IsSymm := fun z hz ↦
    (complexHessian_isSymm hD (hf.comp (differentiableOn_id.prodMk (differentiableOn_const z))
      fun u hu ↦ ⟨hu, hz⟩) (hp_maps hz)).neg
  obtain ⟨rD, hrD, hballD⟩ := Metric.isOpen_iff.mp hD w₀ hx₀
  set R₁ : ℝ := rD / 2; have hR₁ : 0 < R₁ := by positivity
  have hcbD : closedBall w₀ R₁ ⊆ D :=
    (Metric.closedBall_subset_ball (by simp only [R₁]; linarith)).trans hballD
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hU z₀ ht
  obtain ⟨rp, hrp, hp_ball⟩ := Metric.continuousAt_iff.mp
    (hp.continuousOn.continuousAt (hU.mem_nhds ht)) (R₁ / 8) (by positivity)
  set r₁ : ℝ := min (rU / 2) (rp / 2); have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hcbU : closedBall z₀ r₁ ⊆ U :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hballU
  have hp_close1 : ∀ z ∈ closedBall z₀ r₁, p z ∈ ball w₀ (R₁ / 8) := fun z hz ↦ by
    simpa [hp_t] using hp_ball ((Metric.mem_closedBall.mp hz).trans_lt
      (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
  obtain ⟨M_f0, hM_f0⟩ := ((isCompact_closedBall w₀ R₁).prod
    (isCompact_closedBall z₀ r₁)).exists_bound_of_continuousOn
    (hf.continuousOn.mono (Set.prod_mono hcbD hcbU))
  set M_f : ℝ := max M_f0 0; set C₃ : ℝ := 16 * M_f / (R₁ / 2) ^ 3
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have htaylor : ∀ z ∈ closedBall z₀ r₁, ∀ w : Fin k → ℂ, ‖w‖ ≤ R₁ / 8 →
      ‖f (p z + w) z + (1 / 2 : ℂ) * dotProduct w ((H z).mulVec w)‖ ≤ C₃ * ‖w‖ ^ 3 :=
    fun z hz w hw ↦ by
      have hball_sub : ball (p z) (R₁ / 2) ⊆ closedBall w₀ R₁ := fun u hu ↦
        Metric.mem_closedBall.mpr (by
          linarith [dist_triangle u (p z) w₀, Metric.mem_ball.mp hu,
            Metric.mem_ball.mp (hp_close1 z hz)])
      have hfz : DifferentiableOn ℂ (fun u ↦ f u z) (ball (p z) (R₁ / 2)) :=
        hf.comp (differentiableOn_id.prodMk (differentiableOn_const z))
          fun u hu ↦ ⟨hcbD (hball_sub hu), hcbU hz⟩
      simpa [H, Matrix.neg_mulVec, dotProduct_neg, sub_eq_add_neg] using cubic_taylor_bound
        (by positivity : 0 < R₁ / 2) hfz
        (fun u hu ↦ (hM_f0 (u, z) ⟨hball_sub hu, hz⟩).trans (le_max_left _ _))
        (hf_zero z (hcbU hz)) (hf_crit z (hcbU hz)) (w := w) (by linarith)
  let F_H : (Fin k_par → ℂ) → (Fin k × Fin k → ℝ) := fun z q ↦ (H z q.1 q.2).re
  obtain ⟨rH, hrH, hFH_ball⟩ := Metric.continuousAt_iff.mp
    (continuousAt_pi.mpr fun q ↦ Complex.continuous_re.continuousAt.comp
      ((hH_diff q.1 q.2).continuousOn.continuousAt (hU.mem_nhds ht)) : ContinuousAt F_H z₀)
    (c₀ / (2 * (k : ℝ) ^ 2)) (by positivity)
  set r₂ : ℝ := min r₁ (rH / 2); have hr₂ : 0 < r₂ := lt_min hr₁ (by positivity)
  have hr₂_le : r₂ ≤ r₁ := min_le_left _ _
  have hH_re_lb : ∀ z ∈ closedBall z₀ r₂, ∀ u : Fin k → ℝ,
      (c₀ / 2) * ∑ i, u i ^ 2 ≤ dotProduct u (((H z).map Complex.re).mulVec u) := fun z hz u ↦ by
    have hz_rH : dist z z₀ < rH :=
      (Metric.mem_closedBall.mp hz).trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    let Δ : Matrix (Fin k) (Fin k) ℝ := (H z).map Complex.re - A₀
    have hΔ_sum : ∑ i : Fin k, ∑ j : Fin k, |Δ i j| ≤ c₀ / 2 :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        simpa [Δ, F_H, A₀, Real.dist_eq] using
          ((dist_le_pi_dist (F_H z) (F_H z₀) (i, j)).trans_lt (hFH_ball hz_rH)).le).trans_eq
        (by simp; field_simp [hk_pos.ne'])
    have hΔ_le : |dotProduct u (Δ.mulVec u)| ≤ (c₀ / 2) * ∑ i, u i ^ 2 :=
      (abs_dotProduct_mulVec_le Δ u).trans
        (mul_le_mul hΔ_sum (pi_norm_sq_le_sum_sq u) (sq_nonneg _) (by positivity))
    have hdiff_eq : dotProduct u (((H z).map Complex.re).mulVec u) - dotProduct u (A₀.mulVec u) =
        dotProduct u (Δ.mulVec u) := by simp [Δ, Matrix.sub_mulVec, dotProduct_sub]
    linarith [(abs_le.mp hΔ_le).1, hc₀_lb u]
  have hH_re_posDef : ∀ z ∈ closedBall z₀ r₂, ((H z).map Complex.re).PosDef := fun z hz ↦
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrArg Complex.re
        ((hH_symm z (hcbU (Metric.closedBall_subset_closedBall hr₂_le hz))).apply i j),
      fun u hu ↦ by
        simp only [star_trivial]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
        have hsum_pos : 0 < ∑ j : Fin k, u j ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))
        linarith [hH_re_lb z hz u, mul_pos (by positivity : 0 < c₀ / 2) hsum_pos]⟩
  set δ₀ : ℝ := min (R₁ / 32) (c₀ / (32 * (C₃ + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have h2δ₀_le : 2 * δ₀ ≤ R₁ / 8 := by linarith [min_le_left (R₁ / 32) (c₀ / (32 * (C₃ + 1)))]
  have h3δ₀_le : 3 * δ₀ ≤ R₁ / 8 := by linarith [min_le_left (R₁ / 32) (c₀ / (32 * (C₃ + 1)))]
  have h8C₃δ₀ : 8 * C₃ * δ₀ ≤ c₀ / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [show 8 * C₃ * (c₀ / (32 * (C₃ + 1))) = (C₃ / (C₃ + 1)) * (c₀ / 4) by
      field_simp [(by positivity : C₃ + 1 ≠ 0)]; ring]
    nlinarith [(div_le_one (by positivity : 0 < C₃ + 1)).mpr (by linarith : C₃ ≤ C₃ + 1)]
  refine ⟨δ₀, hδ₀, fun a b hx₀_box hbox_sub ↦ ?_⟩
  have hbox_dist := box_dist_le_of_subset_ball hx₀_box hbox_sub
  let d_B : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ min (x₀ j - a j) (b j - x₀ j)
  have hd_B : 0 < d_B := (Finset.lt_inf'_iff _).mpr fun j _ ↦
    lt_min (sub_pos.mpr (hx₀_box j trivial).1) (sub_pos.mpr (hx₀_box j trivial).2)
  have hdb_box : ∀ j, d_B ≤ x₀ j - a j ∧ d_B ≤ b j - x₀ j := fun j ↦
    ⟨(Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _),
      (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)⟩
  have hdb_le : d_B ≤ δ₀ := by obtain ⟨j0⟩ := hne_k; exact (hdb_box j0).1.trans (hbox_dist j0).1
  set K_y : ℝ := (1 / 2) * (∑ i : Fin k, ∑ j : Fin k, |(H z₀ i j).re|) + 4 * C₃ * δ₀ + 1
  have hKy_pos : 0 < K_y := by
    have : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, |(H z₀ i j).re| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  set γ : ℝ := (c₀ / 32) * (d_B / 2) ^ 2; have hγ : 0 < γ := by positivity
  set s : ℝ := min δ₀ (min (Real.pi / (2 * K_y)) (Real.sqrt (γ / K_y)))
  have hs : 0 < s := lt_min hδ₀ (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hs_le_δ₀ : s ≤ δ₀ := min_le_left _ _
  have hKys2_pi : K_y * s ^ 2 ≤ (Real.pi / 2) * s := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * K_y)).mp
      ((min_le_right _ _).trans (min_le_left _ _) : s ≤ Real.pi / (2 * K_y))]
  have hKys2_γ : K_y * s ^ 2 ≤ γ := by
    have hsq : s ^ 2 ≤ γ / K_y := (pow_le_pow_left₀ hs.le
      ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith [(le_div_iff₀ hKy_pos).mp hsq]
  have hT_comp : IsCompact (enlargedTube a b d_B s) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc.reProdIm isCompact_Icc
  have hT_sub_D : enlargedTube a b d_B s ⊆ closedBall w₀ R₁ := fun w hw ↦
    Metric.mem_closedBall.mpr <| (dist_eq_norm w w₀).trans_le <|
      (pi_norm_le_iff_of_nonneg hR₁.le).mpr fun j ↦ by
      have hj := hw j trivial; have hb := hbox_dist j
      have hre : |(w j).re - x₀ j| ≤ 2 * δ₀ :=
        abs_le.mpr ⟨by linarith [hj.1.1, hb.1, hdb_le], by linarith [hj.1.2, hb.2, hdb_le]⟩
      have hnorm : ‖(w - w₀) j‖ ≤ |(w j).re - x₀ j| + |(w j).im| := by
        rw [show (w - w₀) j = (((w j).re - x₀ j : ℝ) : ℂ) + ((w j).im : ℂ) * I by
          apply Complex.ext <;> simp [w₀, ofRealVec]]
        exact (norm_add_le _ _).trans_eq
          (by simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs])
      linarith [hnorm, hre, abs_le.mpr hj.2, h3δ₀_le, hs_le_δ₀, hR₁]
  have hf_z0_bound : ∀ w ∈ enlargedTube a b d_B s,
      (f w z₀).re ≤ -(c₀ / 4) * ∑ i, ((w i).re - x₀ i) ^ 2 + K_y * s ^ 2 := fun w hw ↦
    real_tube_bound_at_base (φ := fun u ↦ f u z₀) hδ₀ hs hc₀ hC₃_nn hdb_le hs_le_δ₀ h3δ₀_le
      h8C₃δ₀ hbox_dist hH₀_im hc₀_lb
      (fun u hu ↦ by simpa [z₀, hp_t] using htaylor z₀ (Metric.mem_closedBall_self hr₁.le) u hu) hw
  set ε_f : ℝ := min ((Real.pi / 2) * s) γ
  obtain ⟨rf, hrf, hf_close⟩ := Metric.uniformContinuousOn_iff.mp
    ((hT_comp.prod (isCompact_closedBall z₀ r₂)).uniformContinuousOn_of_continuous
      (hf.continuousOn.mono (Set.prod_mono (hT_sub_D.trans hcbD)
        ((Metric.closedBall_subset_closedBall hr₂_le).trans hcbU)))) ε_f (lt_min (by positivity) hγ)
  obtain ⟨rp2, hrp2, hp_close2⟩ := Metric.continuousAt_iff.mp
    (hp.continuousOn.continuousAt (hU.mem_nhds ht)) (min (d_B / 4) s) (lt_min (by positivity) hs)
  set r_B : ℝ := min r₂ (min rf rp2); have hr_B : 0 < r_B := lt_min hr₂ (lt_min hrf hrp2)
  let U_B : Set (Fin k_par → ℂ) := ball z₀ r_B
  have hUB_sub_r2 : U_B ⊆ closedBall z₀ r₂ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans Metric.ball_subset_closedBall
  have hUB_sub_U : U_B ⊆ U :=
    hUB_sub_r2.trans ((Metric.closedBall_subset_closedBall hr₂_le).trans hcbU)
  let G : (Fin k_par → ℂ) → ℂ :=
    fun z ↦ ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (H z) u)
  let sqrtDetH : (Fin k_par → ℂ) → ℂ := fun z ↦ (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ) / G z
  obtain ⟨hsqrt_diff, hsqrt_ne, hsqrt_sq, hsqrt_z0⟩ :=
    sqrtDetH_props isOpen_ball (Metric.mem_ball_self hr_B)
      (fun i j ↦ (hH_diff i j).mono hUB_sub_U) (fun z hz ↦ hH_symm z (hUB_sub_U hz))
      (fun z hz ↦ hH_re_posDef z (hUB_sub_r2 hz)) (by positivity : 0 < c₀ / 2)
      (fun z hz u ↦ hH_re_lb z (hUB_sub_r2 hz) u) hH₀_im
  refine ⟨U_B, sqrtDetH, isOpen_ball, Metric.mem_ball_self hr_B, hUB_sub_U, hsqrt_diff, hsqrt_ne,
    hsqrt_sq, hsqrt_z0.trans (by simp [H, z₀, hp_t]), ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_comp
  have hg_unif_TK : TendstoUniformlyOn (fun n ↦ Function.uncurry (g_seq n)) (Function.uncurry g)
      atTop (enlargedTube a b d_B s ×ˢ K) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (hD.prod hU)).mp hg_tendsto _
      (Set.prod_mono (hT_sub_D.trans hcbD) (hK_sub.trans hUB_sub_U)) (hT_comp.prod hK_comp)
  have hg_cont_TK : ContinuousOn (Function.uncurry g) (enlargedTube a b d_B s ×ˢ K) :=
    hg_unif_TK.continuousOn (Eventually.of_forall fun n ↦ (hg_diff n).continuousOn.mono
      (Set.prod_mono (hT_sub_D.trans hcbD) (hK_sub.trans hUB_sub_U))).frequently
  obtain ⟨M_g0, hM_g0⟩ := (hT_comp.prod hK_comp).exists_bound_of_continuousOn hg_cont_TK
  set M_g : ℝ := max M_g0 0 + 1; have hMg_pos : 0 < M_g := by positivity
  have hg_bd : ∀ w ∈ enlargedTube a b d_B s, ∀ z ∈ K, ‖g w z‖ ≤ M_g := fun w hw z hz ↦
    (hM_g0 (w, z) ⟨hw, hz⟩).trans (by linarith [le_max_left M_g0 0])
  have hgn_bd : ∀ᶠ n in atTop, ∀ w ∈ enlargedTube a b d_B s, ∀ z ∈ K, ‖g_seq n w z‖ ≤ M_g := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg_unif_TK 1 one_pos] with n hn w hw z hz
    have h1 : ‖g w z - g_seq n w z‖ < 1 := by
      simpa [Function.uncurry, dist_eq_norm] using hn (w, z) ⟨hw, hz⟩
    have hM : ‖g w z‖ ≤ M_g0 := hM_g0 (w, z) ⟨hw, hz⟩
    have h2 : ‖g_seq n w z‖ ≤ ‖g w z‖ + ‖g w z - g_seq n w z‖ := by
      simpa using norm_sub_le (g w z) (g w z - g_seq n w z)
    linarith [le_max_left M_g0 0]
  have hf_diff_z : ∀ z ∈ K, DifferentiableOn ℂ (fun w ↦ f w z) (enlargedTube a b d_B s) :=
    fun z hz ↦ hf.comp (differentiableOn_id.prodMk (differentiableOn_const z))
      fun w hw ↦ ⟨hcbD (hT_sub_D hw), hUB_sub_U (hK_sub hz)⟩
  have hg_diff_z : ∀ n, ∀ z ∈ K, DifferentiableOn ℂ (fun w ↦ g_seq n w z)
      (enlargedTube a b d_B s) := fun n z hz ↦
    (hg_diff n).comp (differentiableOn_id.prodMk (differentiableOn_const z))
      fun w hw ↦ ⟨hcbD (hT_sub_D hw), hUB_sub_U (hK_sub hz)⟩
  have hf_re_close : ∀ z ∈ K, ∀ w ∈ enlargedTube a b d_B s, (f w z).re - (f w z₀).re ≤ ε_f :=
    fun z hz w hw ↦ by
      have hz_rf : dist (w, z) (w, z₀) < rf := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact (Metric.mem_ball.mp (hK_sub hz)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hcl := hf_close (w, z) ⟨hw, hUB_sub_r2 (hK_sub hz)⟩ (w, z₀)
        ⟨hw, Metric.mem_closedBall_self hr₂.le⟩ hz_rf
      simpa [Complex.sub_re] using (Complex.re_le_norm (f w z - f w z₀)).trans
        (by simpa [Function.uncurry, dist_eq_norm] using hcl.le)
  have hp_cl : ∀ z ∈ K, ∀ j, |(p z j).re - x₀ j| ≤ d_B / 4 ∧ |(p z j).im| ≤ s := fun z hz j ↦ by
    have hpz := hp_close2 ((Metric.mem_ball.mp (hK_sub hz)).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hp_t] at hpz
    have hj_lt : ‖p z j - w₀ j‖ < min (d_B / 4) s :=
      (dist_eq_norm (p z j) (w₀ j)).symm.trans_lt ((dist_le_pi_dist (p z) w₀ j).trans_lt hpz)
    have hre : |(p z j).re - x₀ j| ≤ ‖p z j - w₀ j‖ := by
      simpa [w₀, ofRealVec, Complex.sub_re] using Complex.abs_re_le_norm (p z j - w₀ j)
    have him : |(p z j).im| ≤ ‖p z j - w₀ j‖ := by
      simpa [w₀, ofRealVec, Complex.sub_im] using Complex.abs_im_le_norm (p z j - w₀ j)
    exact ⟨(hre.trans hj_lt.le).trans (min_le_left _ _),
      (him.trans hj_lt.le).trans (min_le_right _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hAP_ev := abelPlana_lattice_error_bound hk hd_B hs hγ hMg_pos hε hdb_le hbox_dist hdb_box
    hf_diff_z hg_diff_z hgn_bd
    (fun z hz w hw ↦ by
      have hneg : -(c₀ / 4) * ∑ i : Fin k, ((w i).re - x₀ i) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      linarith [hf_re_close z hz w hw, hf_z0_bound w hw, hKys2_pi,
        min_le_left ((Real.pi / 2) * s) γ])
    (fun z hz w hw ⟨j, hj⟩ ↦ by
      have hsum_ge : (d_B / 2) ^ 2 ≤ ∑ i : Fin k, ((w i).re - x₀ i) ^ 2 :=
        ((pow_le_pow_left₀ (by positivity) hj 2).trans_eq (sq_abs _)).trans
          (Finset.single_le_sum (f := fun i : Fin k ↦ ((w i).re - x₀ i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
      have hmin : ε_f ≤ γ := min_le_right _ _
      have hγ_def : γ = (c₀ / 32) * (d_B / 2) ^ 2 := rfl
      nlinarith [hf_re_close z hz w hw, hf_z0_bound w hw, hKys2_γ])
    (fun z hz j ↦ (hp_cl z hz j).2)
  have hG_ev := rescaled_integral_gaussian_limit hd_B hc₀ hC₃_nn hMg_pos hε hdb_le hbox_dist
    hdb_box hK_comp hf_diff_z hg_diff_z hg_unif_TK hg_cont_TK hg_bd hgn_bd hp_cl
    (fun z hz u hu ↦ by
      have hof_n : ‖ofRealVec u‖ = ‖u‖ := by simp [Pi.norm_def, ofRealVec]
      have hre1 : (f (p z + ofRealVec u) z).re + (1 / 2) * (complexQuadForm (H z) u).re ≤
          C₃ * ‖u‖ ^ 3 := by
        have h1 := (Complex.re_le_norm _).trans (htaylor z
          (Metric.closedBall_subset_closedBall hr₂_le (hUB_sub_r2 (hK_sub hz)))
          (ofRealVec u) (by rw [hof_n]; exact hu.trans h2δ₀_le))
        rw [hof_n] at h1; simpa [complexQuadForm, Complex.add_re, Complex.mul_re] using h1
      have hcube : C₃ * ‖u‖ ^ 3 ≤ (c₀ / 8) * ∑ i, u i ^ 2 := by
        have h1 : ‖u‖ ^ 3 ≤ (2 * δ₀) * ‖u‖ ^ 2 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
        exact (by nlinarith : C₃ * ‖u‖ ^ 3 ≤ (2 * C₃ * δ₀) * ‖u‖ ^ 2).trans
          (mul_le_mul (by linarith [h8C₃δ₀]) (pi_norm_sq_le_sum_sq u) (sq_nonneg _) (by positivity))
      rw [re_complexQuadForm] at hre1; linarith [hH_re_lb z (hUB_sub_r2 (hK_sub hz)) u])
    (fun z hz u hu ↦ by
      have hof_n : ‖ofRealVec u‖ = ‖u‖ := by simp [Pi.norm_def, ofRealVec]
      simpa [complexQuadForm, hof_n] using
        htaylor z (Metric.closedBall_subset_closedBall hr₂_le (hUB_sub_r2 (hK_sub hz)))
          (ofRealVec u) (by rw [hof_n]; exact hu.trans h2δ₀_le))
    (fun z hz u ↦ hH_re_lb z (hUB_sub_r2 (hK_sub hz)) u)
  filter_upwards [hAP_ev, hG_ev] with n hn_ap hn_g z hz
  rw [show g (p z) z / sqrtDetH z =
      (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * (g (p z) z * G z) by
    simp only [sqrtDetH, div_eq_mul_inv, mul_inv, inv_inv]; ring, dist_comm, dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hn_ap z hz) (hn_g z hz)).trans_eq (add_halves ε))

end Papers.arxiv_2610_40510
