/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.NormalTrace
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Papers.arxiv_2611_07837.CollisionFunctional
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Sections 4.1–4.3 & 5.1: Dense Incompressible Stream-Function Formulation

Formalizes the dense incompressible regime (`m ≡ 1`, `div v = 0`), the operator
`TD²ψ = (2ψ_{xy}, ψ_{xx} - ψ_{yy})`, the admissible classes `𝒜`, `𝒳_T(Ω)`, and `ℬ`, the energies
`J[ψ]` and `𝒥[ψ]`, their Lebesgue decomposition and consistency on `𝒜`, and the exact `BD(Ω)`
norm identity `\eqref{eq:dense_BD_norm}` linking `D^⊥ψ` to `TD²ψ`.

## Main declarations

* `perpVec`, `perpGrad`: `D^⊥ψ = (ψ_y, -ψ_x)` on vectors and `W^{1,1}(Ω)` functions.
* `td2ToSymmMatCLM`: the linear map `(a, b) ↦ [[a/2, -b/2], [-b/2, -a/2]]` with exact Frobenius
  norm `‖td2ToSymmMatCLM v‖ = (1/√2) ‖v‖`.
* `td2Classical`, `symmVelGradStream`: classical `TD²ψ` and `A[ψ]` for smooth `ψ`.
* `AdmissibleDomain`, `FiniteEnergyLifting`: Assumptions 2 (`ass:dense_boundary`) and 3
  (`ass:dense_lifting`).
* `HasDistTD2Measure`, `HasDistTD2L1`: distributional `TD²ψ` as a finite `ℝ²`-valued Radon measure
  or `L¹(Ω; ℝ²)` field, with uniqueness.
* `XT`, `AdmissibleA`, `AdmissibleB`, `denseEnergyJ`, `relaxedEnergy`.
* `hasSymmDeriv_perpGrad_iff_hasDistTD2Measure`, `bdNorm_perpGrad_eq`: exact bridge to `BD(Ω)`
  and `\eqref{eq:dense_BD_norm}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
  NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Orthogonal Rotation `D^⊥` and the Algebraic `TD²`–Symmetric-Matrix Bridge -/

/-- Planar clockwise rotation `(a, b) ↦ (b, -a)`, matching `D^⊥ψ = (ψ_y, -ψ_x)`. -/
def perpVec (v : R2) : R2 :=
  mkR2 (v 1) (-(v 0))

@[simp]
theorem perpVec_apply_zero (v : R2) : perpVec v 0 = v 1 := by simp [perpVec]

@[simp]
theorem perpVec_apply_one (v : R2) : perpVec v 1 = -(v 0) := by simp [perpVec]

/-- `perpVec` as a linear isometry equivalence on `ℝ²`. -/
def perpVecLIE : R2 ≃ₗᵢ[ℝ] R2 where
  toFun := perpVec
  invFun v := mkR2 (-(v 1)) (v 0)
  left_inv v := by ext i; fin_cases i <;> simp [perpVec]
  right_inv v := by ext i; fin_cases i <;> simp [perpVec]
  map_add' u v := by ext i; fin_cases i <;> simp [perpVec]; ring
  map_smul' c v := by ext i; fin_cases i <;> simp [perpVec]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖mkR2 (v 1) (-(v 0))‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_mkR2, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring

@[simp]
theorem norm_perpVec (v : R2) : ‖perpVec v‖ = ‖v‖ :=
  perpVecLIE.norm_map v

/-- The unit tangent vector `τ := (-ν₂, ν₁)` associated to outer unit normal `ν = (ν₁, ν₂)`. -/
def tangentVec (ν : R2) : R2 :=
  mkR2 (-(ν 1)) (ν 0)

@[simp]
theorem tangentVec_apply_zero (ν : R2) : tangentVec ν 0 = -(ν 1) := by simp [tangentVec]

@[simp]
theorem tangentVec_apply_one (ν : R2) : tangentVec ν 1 = ν 0 := by simp [tangentVec]

theorem inner_perpVec_eq_inner_tangentVec (g ν : R2) :
    ⟪perpVec g, ν⟫_ℝ = ⟪g, tangentVec ν⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, perpVec, tangentVec]
  ring

/-- The linear map sending `TD²ψ = (a, b)` to `E(D^⊥ψ) = [[a/2, -b/2], [-b/2, -a/2]]`. -/
def td2ToSymmMatLM : R2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := Matrix.of ![![v 0 / 2, -(v 1) / 2], ![-(v 1) / 2, -(v 0) / 2]]
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring

/-- Frobenius norm squared helper for `2 × 2` real matrices. -/
private lemma frobenius_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  have hdef : ‖M‖ = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact_mod_cast Real.rpow_two (‖M i j‖)
  rw [hdef, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

/-- Frobenius norm identity: `‖td2ToSymmMatLM v‖_F = (1 / √2) ‖v‖₂`. -/
theorem frobenius_norm_td2ToSymmMatLM (v : R2) :
    ‖td2ToSymmMatLM v‖ = (1 / Real.sqrt 2) * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), frobenius_norm_sq_fin_two,
    mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    td2ToSymmMatLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `td2ToSymmMatLM` as a continuous linear map. -/
def td2ToSymmMatCLM : R2 →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mkContinuous td2ToSymmMatLM (1 / Real.sqrt 2) fun v ↦
    (frobenius_norm_td2ToSymmMatLM v).le

@[simp]
theorem td2ToSymmMatCLM_apply (v : R2) (i j : Fin 2) :
    td2ToSymmMatCLM v i j = td2ToSymmMatLM v i j := by
  change (td2ToSymmMatLM.mkContinuous _ _) v i j = td2ToSymmMatLM v i j
  rw [LinearMap.mkContinuous_apply]

theorem frobenius_norm_td2ToSymmMatCLM (v : R2) :
    ‖td2ToSymmMatCLM v‖ = (1 / Real.sqrt 2) * ‖v‖ := by
  change ‖td2ToSymmMatLM v‖ = _
  exact frobenius_norm_td2ToSymmMatLM v

theorem td2ToSymmMatCLM_isSymm (v : R2) : (td2ToSymmMatCLM v).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, td2ToSymmMatCLM_apply, td2ToSymmMatCLM_apply]
  fin_cases i <;> fin_cases j <;> simp [td2ToSymmMatLM]

/-- Left inverse mapping a symmetric `2 × 2` matrix `M` to `(M₀₀ - M₁₁, -(M₀₁ + M₁₀))`. -/
def symmMatToTD2LM : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] R2 where
  toFun M := mkR2 (M 0 0 - M 1 1) (-(M 0 1 + M 1 0))
  map_add' M N := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c M := by ext i; fin_cases i <;> simp <;> ring

/-- Continuous linear map sending a `2 × 2` matrix `M` to
`(M₀₀ - M₁₁, -(M₀₁ + M₁₀)) ∈ ℝ²`. -/
def symmMatToTD2CLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] R2 :=
  symmMatToTD2LM.toContinuousLinearMap

@[simp]
theorem symmMatToTD2CLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmMatToTD2CLM M = mkR2 (M 0 0 - M 1 1) (-(M 0 1 + M 1 0)) := by
  change symmMatToTD2LM M = _
  rfl

theorem symmMatToTD2CLM_td2ToSymmMatCLM (v : R2) :
    symmMatToTD2CLM (td2ToSymmMatCLM v) = v := by
  ext i
  fin_cases i <;>
    simp [symmMatToTD2CLM_apply, td2ToSymmMatCLM_apply, td2ToSymmMatLM]; ring

theorem td2ToSymmMatCLM_symmMatToTD2CLM_of_isSymm_traceless {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M.IsSymm) (htr : M.trace = 0) :
    td2ToSymmMatCLM (symmMatToTD2CLM M) = M := by
  have h10 : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  have h11 : M 1 1 = -M 0 0 := by
    have : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    linarith
  ext i j
  rw [td2ToSymmMatCLM_apply, symmMatToTD2CLM_apply]
  fin_cases i <;> fin_cases j <;> simp [td2ToSymmMatLM, h10, h11]

/-- Exact variation scaling: `|td2ToSymmMatCLM ∘ μ| = (1 / √2) |μ|`. -/
theorem variation_mapRangeL_td2ToSymmMatCLM {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X R2) (s : Set X) :
    (VectorMeasure.mapRangeL td2ToSymmMatCLM μ).variation s =
      ENNReal.ofReal (1 / Real.sqrt 2) * μ.variation s := by
  set ν := VectorMeasure.mapRangeL td2ToSymmMatCLM μ
  have hle1 : ν.variation ≤ ENNReal.ofReal (1 / Real.sqrt 2) • μ.variation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
    change ‖td2ToSymmMatCLM (μ E)‖ₑ ≤ ENNReal.ofReal (1 / Real.sqrt 2) * μ.variation E
    have hsc : ‖td2ToSymmMatCLM (μ E)‖ₑ = ENNReal.ofReal (1 / Real.sqrt 2) * ‖μ E‖ₑ := by
      rw [← ofReal_norm, frobenius_norm_td2ToSymmMatCLM,
        ENNReal.ofReal_mul (show 0 ≤ 1 / Real.sqrt 2 by positivity), ofReal_norm]
    rw [hsc]
    exact mul_le_mul_right (VectorMeasure.eNorm_measure_le_variation μ E) _
  have hle2 : μ.variation ≤ ENNReal.ofReal (Real.sqrt 2) • ν.variation := by
    have hnorm : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ‖symmMatToTD2CLM M‖ ≤ Real.sqrt 2 * ‖M‖ := by
      intro M
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), symmMatToTD2CLM_apply,
        norm_sq_mkR2, frobenius_norm_sq_fin_two]
      nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 1 - M 1 0)]
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
    have hinv : symmMatToTD2CLM (ν E) = μ E := by
      rw [show ν E = td2ToSymmMatCLM (μ E) from VectorMeasure.mapRangeL_apply _ _ _,
        symmMatToTD2CLM_td2ToSymmMatCLM]
    calc ‖μ E‖ₑ = ‖symmMatToTD2CLM (ν E)‖ₑ := by rw [hinv]
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * ‖ν E‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
          exact ENNReal.ofReal_le_ofReal (hnorm (ν E))
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * ν.variation E :=
          mul_le_mul_right (VectorMeasure.eNorm_measure_le_variation ν E) _
  have hmul : ENNReal.ofReal (1 / Real.sqrt 2) * ENNReal.ofReal (Real.sqrt 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    simp [hpos]
  refine le_antisymm (by simpa using hle1 s) ?_
  have h2 : μ.variation s ≤ ENNReal.ofReal (Real.sqrt 2) * ν.variation s := by
    simpa using hle2 s
  calc ENNReal.ofReal (1 / Real.sqrt 2) * μ.variation s
      ≤ ENNReal.ofReal (1 / Real.sqrt 2) * (ENNReal.ofReal (Real.sqrt 2) * ν.variation s) :=
        mul_le_mul_right h2 _
    _ = ν.variation s := by rw [← mul_assoc, hmul, one_mul]

/-! ### 2. Classical `TD²`, `A[ψ]`, and the `C²` Influx Limit -/

/-- Classical partial derivative in coordinate `i : Fin 2`. -/
@[expose]
def partialDeriv (i : Fin 2) (f : R2 → ℝ) (x : R2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Classical second partial derivative `∂_{ij} f(x)`. -/
@[expose]
def partialDeriv2 (i j : Fin 2) (f : R2 → ℝ) (x : R2) : ℝ :=
  fderiv ℝ (partialDeriv j f) x (EuclideanSpace.single i 1)

/-- Classical orthogonal gradient `D^⊥ψ(x) = (ψ_y(x), -ψ_x(x))`. -/
def perpGradFn (ψ : R2 → ℝ) (x : R2) : R2 :=
  mkR2 (partialDeriv 1 ψ x) (-(partialDeriv 0 ψ x))

theorem perpGradFn_def (ψ : R2 → ℝ) (x : R2) :
    perpGradFn ψ x = mkR2 (partialDeriv 1 ψ x) (-(partialDeriv 0 ψ x)) := by rfl

/-- Classical operator `TD²ψ(x) := (2 ψ_{xy}(x), ψ_{xx}(x) - ψ_{yy}(x))`
(`\eqref{eq:TD2_definition_dense}`). -/
@[expose]
def td2Classical (ψ : R2 → ℝ) (x : R2) : R2 :=
  mkR2 (2 * partialDeriv2 0 1 ψ x) (partialDeriv2 0 0 ψ x - partialDeriv2 1 1 ψ x)

/-- Symmetric velocity gradient `A[ψ]` associated with `v = D^⊥ψ`. -/
def symmVelGradStream (ψ : R2 → ℝ) (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmVelGrad (perpGradFn ψ) x

theorem symmVelGradStream_eq_td2ToSymmMat {ψ : R2 → ℝ} {x : R2}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    symmVelGradStream ψ x = td2ToSymmMatCLM (td2Classical ψ x) := by
  -- Symmetry of mixed second partials for `C²` functions.
  have hsym_clm : ∀ u w : R2,
      fderiv ℝ (fderiv ℝ ψ) x u w = fderiv ℝ (fderiv ℝ ψ) x w u := by
    intro u w
    have h := hψ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact h.eq u w
  have hpd_eq : ∀ i j : Fin 2,
      partialDeriv2 i j ψ x =
        fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    unfold partialDeriv2 partialDeriv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      hψ.fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num)
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
      x hdiff.hasFDerivAt
    exact congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hcomp.fderiv
  have hperp_j : ∀ j : Fin 2,
      fderiv ℝ (perpGradFn ψ) x (EuclideanSpace.single j 1) =
        mkR2 (partialDeriv2 j 1 ψ x) (-(partialDeriv2 j 0 ψ x)) := by
    intro j
    let e0 : R2 := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : R2 := EuclideanSpace.single 1 (1 : ℝ)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      hψ.fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num)
    have hd1 : DifferentiableAt ℝ (partialDeriv 1 ψ) x :=
      (ContinuousLinearMap.apply ℝ ℝ e1).differentiableAt.comp x hdiff
    have hd0 : DifferentiableAt ℝ (partialDeriv 0 ψ) x :=
      (ContinuousLinearMap.apply ℝ ℝ e0).differentiableAt.comp x hdiff
    have hfun : perpGradFn ψ =
        (fun y ↦ partialDeriv 1 ψ y • e0) + (fun y ↦ (-partialDeriv 0 ψ) y • e1) := by
      funext y; ext i; fin_cases i <;> simp [perpGradFn, e0, e1]
    rw [hfun]
    have hfa := (hd1.hasFDerivAt.smul_const e0).add (hd0.hasFDerivAt.neg.smul_const e1)
    rw [hfa.fderiv]
    ext i
    fin_cases i <;> simp [partialDeriv2, e0, e1]
  have h10 : partialDeriv2 1 0 ψ x = partialDeriv2 0 1 ψ x := by
    rw [hpd_eq, hpd_eq, hsym_clm]
  ext i j
  rw [td2ToSymmMatCLM_apply]
  change symmVelGrad (perpGradFn ψ) x i j = td2ToSymmMatLM (td2Classical ψ x) i j
  rw [symmVelGrad_apply, fderivMatrix_apply, fderivMatrix_apply, hperp_j i, hperp_j j]
  fin_cases i <;> fin_cases j <;>
    simp [td2ToSymmMatLM, td2Classical, h10] <;> ring

theorem collisionIntegral_symmVelGradStream {ψ : R2 → ℝ} {x : R2}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    collisionIntegral (symmVelGradStream ψ x) = ‖td2Classical ψ x‖ := by
  rw [symmVelGradStream_eq_td2ToSymmMat hψ]
  set M := td2ToSymmMatCLM (td2Classical ψ x)
  have hsym : M.IsSymm := td2ToSymmMatCLM_isSymm _
  have htr : M.trace = 0 := by
    simp only [M, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, td2ToSymmMatCLM_apply,
      td2ToSymmMatLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [remark_3_3_traceless_collision_integral M hsym htr]
  have hdet : -M.det = (‖td2Classical ψ x‖ / 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [M, td2ToSymmMatCLM_apply, td2ToSymmMatLM, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  rw [hdet, Real.sqrt_sq (by positivity)]
  ring

theorem localCollisionIntensity_perpGrad_eq {ψ : R2 → ℝ} {x : R2}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    localCollisionIntensity (fun _ ↦ 1) (perpGradFn ψ) x =
      (1 / π) * ‖td2Classical ψ x‖ := by
  rw [localCollisionIntensity_def]
  change 1 ^ 2 / π * collisionIntegral (symmVelGradStream ψ x) = _
  rw [collisionIntegral_symmVelGradStream hψ]
  ring

/-- Section 4.2 remark: for `m ≡ 1` and `v = D^⊥ψ` with `ψ ∈ C²` at `x ∈ Ω`, the small-radius
influx limit still holds and equals `(1 / π) |TD²ψ(x)|`. -/
theorem section_4_2_c2_influx_limit {Ω : Opens R2} {ψ : R2 → ℝ} {x : R2}
    (_hx : x ∈ (Ω : Set R2)) (hψ : ContDiffAt ℝ 2 ψ x) :
    Tendsto (fun r : ℝ ↦ influxRadius (fun _ ↦ 1) (perpGradFn ψ) x r / (π * r ^ 2))
      (𝓝[>] 0) (𝓝 ((1 / π) * ‖td2Classical ψ x‖)) := by
  let e0 : R2 := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : R2 := EuclideanSpace.single 1 (1 : ℝ)
  have hv_diff : DifferentiableAt ℝ (perpGradFn ψ) x := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      hψ.fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num)
    have hd1 : DifferentiableAt ℝ (partialDeriv 1 ψ) x :=
      (ContinuousLinearMap.apply ℝ ℝ e1).differentiableAt.comp x hdiff
    have hd0 : DifferentiableAt ℝ (partialDeriv 0 ψ) x :=
      (ContinuousLinearMap.apply ℝ ℝ e0).differentiableAt.comp x hdiff
    have hfun : perpGradFn ψ = fun y ↦
        partialDeriv 1 ψ y • e0 + (-(partialDeriv 0 ψ y)) • e1 := by
      funext y; ext i; fin_cases i <;> simp [perpGradFn, e0, e1]
    rw [hfun]
    exact (hd1.smul_const e0).add (hd0.neg.smul_const e1)
  have hgoal_eq : (1 / π) * ‖td2Classical ψ x‖ =
      (1 / π) * ∫ θ in (0 : ℝ)..(2 * π),
        negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ := by
    rw [← collisionIntegral_symmVelGradStream hψ, collisionIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [symmVelGradStream, inner_fderiv_eTheta_eq]
  rw [hgoal_eq, tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by linarith
  have hlittle := hv_diff.hasFDerivAt.isLittleO
  have hbound_ev : ∀ᶠ y in 𝓝 x,
      ‖perpGradFn ψ y - perpGradFn ψ x - fderiv ℝ (perpGradFn ψ) x (y - x)‖ ≤
        (ε / 4) * ‖y - x‖ := by
    simpa [Asymptotics.isLittleO_iff] using hlittle.bound hε'
  have hcont_ev : ∀ᶠ y in 𝓝 x, ContinuousAt (perpGradFn ψ) y := by
    filter_upwards [hψ.eventually (by simp)] with y hy
    have hdiff : ContinuousAt (fderiv ℝ ψ) y :=
      (hy.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hd1 : ContinuousAt (partialDeriv 1 ψ) y :=
      (ContinuousLinearMap.apply ℝ ℝ e1).continuous.continuousAt.comp hdiff
    have hd0 : ContinuousAt (partialDeriv 0 ψ) y :=
      (ContinuousLinearMap.apply ℝ ℝ e0).continuous.continuousAt.comp hdiff
    have hfun : perpGradFn ψ = fun z ↦
        partialDeriv 1 ψ z • e0 + (-(partialDeriv 0 ψ z)) • e1 := by
      funext z; ext i; fin_cases i <;> simp [perpGradFn, e0, e1]
    rw [hfun]
    exact (hd1.smul continuousAt_const).add (hd0.neg.smul continuousAt_const)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp (hbound_ev.and hcont_ev)
  filter_upwards [Ioo_mem_nhdsGT hρ_pos] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_lt : r < ρ := hr.2
  have hcont1 : Continuous fun θ : ℝ ↦
      posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ) * r := by
    have hmap : Continuous fun θ : ℝ ↦ x + r • eTheta θ :=
      continuous_const.add (continuous_eTheta.const_smul r)
    have hball : ∀ θ : ℝ, x + r • eTheta θ ∈ Metric.ball x ρ := by
      intro θ
      simp [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr_pos, norm_eTheta, hr_lt]
    have hcont_v : ContinuousOn (perpGradFn ψ) (Metric.ball x ρ) :=
      fun y hy ↦ (hρ hy).2.continuousWithinAt
    have hv_θ : Continuous fun θ : ℝ ↦ perpGradFn ψ (x + r • eTheta θ) :=
      hcont_v.comp_continuous hmap hball
    exact (((hv_θ.sub continuous_const).inner continuous_eTheta).neg.max
      continuous_const).mul continuous_const
  have hcont2 : Continuous fun θ : ℝ ↦
      r ^ 2 * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ :=
    continuous_const.mul (continuous_negPart.comp
      (((fderiv ℝ (perpGradFn ψ) x).continuous.comp continuous_eTheta).inner continuous_eTheta))
  have hpt : ∀ θ : ℝ,
      |posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ) * r -
          r ^ 2 * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ| ≤
        (ε / 4) * r ^ 2 := by
    intro θ
    let y := x + r • eTheta θ
    have hy_dist : dist y x < ρ := by
      simp [y, dist_eq_norm, norm_smul, abs_of_pos hr_pos, norm_eTheta, hr_lt]
    have hrem := (hρ hy_dist).1
    have hnorm_yx : ‖y - x‖ = r := by
      simp [y, norm_smul, abs_of_pos hr_pos, norm_eTheta]
    rw [hnorm_yx] at hrem
    have hpos_eq : r * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ =
        posPart (-r * ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ) := by
      simpa [neg_mul] using (posPart_neg_mul_eq r
        ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ hr_pos.le).symm
    have hdiff : |posPart (-⟪perpGradFn ψ y - perpGradFn ψ x, eTheta θ⟫_ℝ) -
        r * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ| ≤ (ε / 4) * r := by
      rw [hpos_eq]
      calc |posPart (-⟪perpGradFn ψ y - perpGradFn ψ x, eTheta θ⟫_ℝ) -
              posPart (-r * ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ)|
          ≤ |-⟪perpGradFn ψ y - perpGradFn ψ x, eTheta θ⟫_ℝ -
              (-r * ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ)| :=
            abs_posPart_sub_posPart_le _ _
        _ = |⟪perpGradFn ψ y - perpGradFn ψ x -
              fderiv ℝ (perpGradFn ψ) x (y - x), eTheta θ⟫_ℝ| := by
            have : -⟪perpGradFn ψ y - perpGradFn ψ x, eTheta θ⟫_ℝ -
                (-r * ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ) =
                -⟪perpGradFn ψ y - perpGradFn ψ x - fderiv ℝ (perpGradFn ψ) x (y - x),
                  eTheta θ⟫_ℝ := by
              simp only [y, add_sub_cancel_left, map_smul, real_inner_smul_left, inner_sub_left]
              ring
            rw [this, abs_neg]
        _ ≤ ‖perpGradFn ψ y - perpGradFn ψ x - fderiv ℝ (perpGradFn ψ) x (y - x)‖ *
              ‖eTheta θ‖ := abs_real_inner_le_norm _ _
        _ = ‖perpGradFn ψ y - perpGradFn ψ x - fderiv ℝ (perpGradFn ψ) x (y - x)‖ := by
            rw [norm_eTheta, mul_one]
        _ ≤ (ε / 4) * r := hrem
    have hrew : posPart (-⟪perpGradFn ψ y - perpGradFn ψ x, eTheta θ⟫_ℝ) * r -
          r ^ 2 * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ =
        (posPart (-⟪perpGradFn ψ y - perpGradFn ψ x, eTheta θ⟫_ℝ) -
          r * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ) * r := by ring
    rw [hrew, abs_mul, abs_of_pos hr_pos]
    calc _ ≤ ((ε / 4) * r) * r := mul_le_mul_of_nonneg_right hdiff hr_pos.le
      _ = (ε / 4) * r ^ 2 := by ring
  have heq : influxRadius (fun _ ↦ 1) (perpGradFn ψ) x r / (π * r ^ 2) -
        (1 / π) * ∫ θ in (0 : ℝ)..(2 * π),
          negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ =
      (∫ θ in (0 : ℝ)..(2 * π),
        (posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ) * r -
          r ^ 2 * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ)) / (π * r ^ 2) := by
    have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
    have hr_ne : r ≠ 0 := hr_pos.ne'
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, influxRadius_def]
    simp only [one_mul]
    rw [show (fun θ : ℝ ↦
        posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ) * r) =
      fun θ : ℝ ↦ r * posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ)
      from funext fun _ ↦ mul_comm _ _]
    field_simp
  rw [dist_zero_right, norm_norm, Real.norm_eq_abs, heq, abs_div,
    abs_of_pos (show 0 < π * r ^ 2 by positivity)]
  have hint_le : |∫ θ in (0 : ℝ)..(2 * π),
      (posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ) * r -
        r ^ 2 * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ)| ≤
      2 * π * ((ε / 4) * r ^ 2) := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * π),
            |posPart (-⟪perpGradFn ψ (x + r • eTheta θ) - perpGradFn ψ x, eTheta θ⟫_ℝ) * r -
              r ^ 2 * negPart ⟪fderiv ℝ (perpGradFn ψ) x (eTheta θ), eTheta θ⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (ε / 4) * r ^ 2 :=
          intervalIntegral.integral_mono_on (by positivity)
            ((hcont1.sub hcont2).abs.intervalIntegrable _ _) intervalIntegrable_const
            (fun θ _ ↦ hpt θ)
      _ = 2 * π * ((ε / 4) * r ^ 2) := by simp [smul_eq_mul]; ring
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  calc _ ≤ (2 * π * ((ε / 4) * r ^ 2)) / (π * r ^ 2) :=
        div_le_div_of_nonneg_right hint_le (by positivity)
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

/-! ### 3. Standing Domain Assumptions, Distributional `TD²`, and Admissible Classes -/

/-- Assumption 2 (`ass:dense_boundary`) domain predicate: nonempty, bounded, connected,
simply-connected open set `Ω ⊂ ℝ²` with Lipschitz boundary. -/
structure AdmissibleDomain (Ω : Opens R2) : Prop where
  nonempty : (Ω : Set R2).Nonempty
  isLipschitz : IsBoundedLipschitzDomain (Ω : Set R2)
  isConnected : IsConnected (Ω : Set R2)
  isSimplyConnected : SimplyConnectedSpace (Ω : Set R2)

theorem AdmissibleDomain.isBounded {Ω : Opens R2} (h : AdmissibleDomain Ω) :
    Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp h.isLipschitz).1

theorem AdmissibleDomain.isFiniteMeasure {Ω : Opens R2} (h : AdmissibleDomain Ω) :
    IsFiniteMeasure (volume.restrict (Ω : Set R2)) :=
  ⟨by simpa using h.isBounded.measure_lt_top (μ := volume)⟩

/-- Boundary flux compatibility (`\eqref{eq:dense_flux_compatibility}`): `j ∈ L¹(∂*Ω)` with
`∫_{∂*Ω} j dℋ¹ = 0`. -/
def CompatibleBoundaryFlux (Ω : Opens R2) (j : R2 → ℝ) : Prop :=
  IntegrableOn j (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2))
    (μHE[1] : Measure R2) ∧
  ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
    j y ∂(μHE[1] : Measure R2) = 0

/-- Second-order test-function operator `2 ∂_{xy} φ` for `φ ∈ 𝓓(Ω, ℝ)`. -/
@[expose]
def td2Test0 (Ω : Opens R2) (φ : 𝓓(Ω, ℝ)) (x : R2) : ℝ :=
  2 * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
    x (EuclideanSpace.single 0 1)

/-- Second-order test-function operator `(∂_{xx} - ∂_{yy}) φ` for `φ ∈ 𝓓(Ω, ℝ)`. -/
@[expose]
def td2Test1 (Ω : Opens R2) (φ : 𝓓(Ω, ℝ)) (x : R2) : ℝ :=
  lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
    x (EuclideanSpace.single 0 1) -
  lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
    x (EuclideanSpace.single 1 1)

/-- The `i`-th coordinate signed measure of an `ℝ²`-valued vector measure `μ`. -/
def coordSignedMeasure {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X R2) (i : Fin 2) :
    SignedMeasure X :=
  VectorMeasure.mapRangeL (EuclideanSpace.proj i) μ

@[simp]
theorem coordSignedMeasure_apply {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X R2)
    (i : Fin 2) (s : Set X) : coordSignedMeasure μ i s = μ s i := by
  change (VectorMeasure.mapRangeL (EuclideanSpace.proj i) μ) s = μ s i
  rw [VectorMeasure.mapRangeL_apply]
  rfl

/-- Distributional `TD²ψ = μ` for `ψ ∈ W^{1,1}(Ω)` and `μ : VectorMeasure Ω R2` of bounded
variation, matching
`⟨TD²ψ, Φ⟩ = ∫_Ω ψ (2 ∂_{xy} Φ₁ + (∂_{xx} - ∂_{yy}) Φ₂) dx dy`. -/
@[expose]
def HasDistTD2Measure (Ω : Opens R2) (ψ : W1p volume Ω 1)
    (μ : VectorMeasure Ω R2) : Prop :=
  VectorMeasure.HasBoundedVariation μ ∧
    (∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x =
        ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) ∧
    (∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x =
        ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])

/-- Uniqueness of the distributional measure `TD²ψ`. -/
theorem HasDistTD2Measure.unique {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {μ₁ μ₂ : VectorMeasure Ω R2}
    (h₁ : HasDistTD2Measure Ω ψ μ₁) (h₂ : HasDistTD2Measure Ω ψ μ₂) :
    μ₁ = μ₂ := by
  have hcoord : ∀ i : Fin 2, coordSignedMeasure μ₁ i = coordSignedMeasure μ₂ i := by
    intro i
    apply VectorMeasure.ext_of_forall_testFunction_integral_eq
    intro φ
    fin_cases i
    · simpa using (h₁.2.1 φ).symm.trans (h₂.2.1 φ)
    · simpa using (h₁.2.2 φ).symm.trans (h₂.2.2 φ)
  ext s hs i
  have hi := congrArg (fun ν : SignedMeasure Ω ↦ ν s) (hcoord i)
  simpa [coordSignedMeasure_apply] using hi

/-- Distributional `TD²ψ = g ∈ L¹(Ω; ℝ²)`. -/
@[expose]
def HasDistTD2L1 (Ω : Opens R2) (ψ : W1p volume Ω 1)
    (g : Lp R2 1 (volume.restrict (Ω : Set R2))) : Prop :=
  (∀ φ : 𝓓(Ω, ℝ),
    ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x =
      ∫ x in (Ω : Set R2), φ x * (g x 0)) ∧
  (∀ φ : 𝓓(Ω, ℝ),
    ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x =
      ∫ x in (Ω : Set R2), φ x * (g x 1))

/-- Associated `ℝ²`-valued Radon measure `g ℒ²` on `Ω` for `g ∈ L¹(Ω; ℝ²)`. -/
def l1ToVectorMeasure (Ω : Opens R2) (g : Lp R2 1 (volume.restrict (Ω : Set R2))) :
    VectorMeasure Ω R2 :=
  (volume.comap (Subtype.val : Ω → R2)).withDensityᵥ (fun x : Ω ↦ g x.1)

theorem hasDistTD2Measure_of_hasDistTD2L1 {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {g : Lp R2 1 (volume.restrict (Ω : Set R2))} (hg : HasDistTD2L1 Ω ψ g) :
    HasDistTD2Measure Ω ψ (l1ToVectorMeasure Ω g) := by
  let ν : Measure Ω := volume.comap (Subtype.val : Ω → R2)
  have hmp : MeasurePreserving (Subtype.val : Ω → R2) ν (volume.restrict (Ω : Set R2)) :=
    measurePreserving_subtype_coe Ω.isOpen.measurableSet
  have hg_int : Integrable g (volume.restrict (Ω : Set R2)) :=
    memLp_one_iff_integrable.mp (Lp.memLp g)
  have hint : Integrable (fun x : Ω ↦ g x.1) ν :=
    hmp.integrable_comp_of_integrable hg_int
  have hcoord_eq : ∀ i : Fin 2, coordSignedMeasure (l1ToVectorMeasure Ω g) i =
      ν.withDensityᵥ (fun x : Ω ↦ g x.1 i) := by
    intro i
    ext s hs
    rw [coordSignedMeasure_apply, l1ToVectorMeasure,
      withDensityᵥ_apply hint hs,
      show (ν.withDensityᵥ fun x : Ω ↦ g x.1 i) =
        ν.withDensityᵥ (fun x : Ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (g x.1)) from rfl,
      withDensityᵥ_apply ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint) hs]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint.integrableOn).symm
  have hint_pair : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)),
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (l1ToVectorMeasure Ω g) i] =
        ∫ x in (Ω : Set R2), φ x * (g x i) := by
    intro i φ
    rw [hcoord_eq i]
    have hgi : Integrable (fun x : Ω ↦ g x.1 i) ν :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    have hφ_int : (ν.withDensityᵥ (fun x : Ω ↦ g x.1 i)).Integrable (fun x : Ω ↦ φ x) :=
      VectorMeasure.integrable_withDensityᵥ_of_bound
        (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC x.1)
    rw [VectorMeasure.integral_withDensityᵥ _ hgi hφ_int]
    change ∫ x : Ω, φ x.1 * g x.1 i ∂ν = ∫ x in (Ω : Set R2), φ x * g x i
    exact hmp.integral_comp (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)
      (fun x : R2 ↦ φ x * g x i)
  refine ⟨?_, ?_, ?_⟩
  · rw [VectorMeasure.hasBoundedVariation_iff, l1ToVectorMeasure]
    have hv := Measure.variation_withDensityᵥ hint
    rw [hv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint.hasFiniteIntegral
  · intro φ
    rw [hg.1 φ, hint_pair 0 φ]
  · intro φ
    rw [hg.2 φ, hint_pair 1 φ]

/-- The space `𝒳_T(Ω) := {ψ ∈ W^{1,1}(Ω) : TD²ψ ∈ ℳ(Ω; ℝ²)}` (`\eqref{eq:XT_definition}`). -/
def XT (Ω : Opens R2) : Set (W1p volume Ω 1) :=
  {ψ | ∃ μ : VectorMeasure Ω R2, HasDistTD2Measure Ω ψ μ}

theorem mem_XT_iff {Ω : Opens R2} {ψ : W1p volume Ω 1} :
    ψ ∈ XT Ω ↔ ∃ μ : VectorMeasure Ω R2, HasDistTD2Measure Ω ψ μ := Iff.rfl

/-- Canonical distributional measure `TD²ψ` when `ψ ∈ 𝒳_T(Ω)`, else `0`. -/
def td2Measure (Ω : Opens R2) (ψ : W1p volume Ω 1) : VectorMeasure Ω R2 := by
  classical exact if h : ψ ∈ XT Ω then h.choose else 0

theorem td2Measure_eq {Ω : Opens R2} {ψ : W1p volume Ω 1} {μ : VectorMeasure Ω R2}
    (h : HasDistTD2Measure Ω ψ μ) : td2Measure Ω ψ = μ := by
  classical
  have hmem : ψ ∈ XT Ω := ⟨μ, h⟩
  simp only [td2Measure, dite_eq_left hmem]
  exact hmem.choose_spec.unique h

theorem hasDistTD2Measure_td2Measure {Ω : Opens R2} {ψ : W1p volume Ω 1} (h : ψ ∈ XT Ω) :
    HasDistTD2Measure Ω ψ (td2Measure Ω ψ) := by
  classical simpa only [td2Measure, dite_eq_left h] using h.choose_spec

/-- The unrelaxed admissible class
`𝒜 := {ψ ∈ W^{1,1}(Ω) : TD²ψ ∈ L¹(Ω; ℝ²), ψ - ψ_b ∈ W^{1,1}_0(Ω)}`
(`\eqref{eq:unrelaxed_class_A}`). -/
def AdmissibleA (Ω : Opens R2) (ψb : W1p volume Ω 1) : Set (W1p volume Ω 1) :=
  {ψ | (∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω ψ g) ∧
    ψ - ψb ∈ w1p0Submodule volume Ω 1}

theorem mem_admissibleA_iff {Ω : Opens R2} {ψb ψ : W1p volume Ω 1} :
    ψ ∈ AdmissibleA Ω ψb ↔
      (∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω ψ g) ∧
      ψ - ψb ∈ w1p0Submodule volume Ω 1 := Iff.rfl

/-- The relaxed admissible class
`ℬ := {ψ ∈ 𝒳_T(Ω) : ψ - ψ_b ∈ W^{1,1}_0(Ω)}` (`\eqref{eq:relaxed_class_B}`). -/
def AdmissibleB (Ω : Opens R2) (ψb : W1p volume Ω 1) : Set (W1p volume Ω 1) :=
  {ψ | ψ ∈ XT Ω ∧ ψ - ψb ∈ w1p0Submodule volume Ω 1}

theorem mem_admissibleB_iff {Ω : Opens R2} {ψb ψ : W1p volume Ω 1} :
    ψ ∈ AdmissibleB Ω ψb ↔ ψ ∈ XT Ω ∧ ψ - ψb ∈ w1p0Submodule volume Ω 1 := Iff.rfl

theorem admissibleA_subset_admissibleB {Ω : Opens R2} {ψb : W1p volume Ω 1} :
    AdmissibleA Ω ψb ⊆ AdmissibleB Ω ψb := by
  intro ψ ⟨⟨g, hg⟩, htrace⟩
  exact ⟨⟨l1ToVectorMeasure Ω g, hasDistTD2Measure_of_hasDistTD2L1 hg⟩, htrace⟩

/-- Assumption 3 (`ass:dense_lifting`): finite-energy lifting `ψ_b ∈ W^{1,1}(Ω)` with
`TD²ψ_b ∈ L¹(Ω; ℝ²)`. -/
def FiniteEnergyLifting (Ω : Opens R2) (ψb : W1p volume Ω 1) : Prop :=
  ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω ψb g

theorem finiteEnergyLifting_iff {Ω : Opens R2} {ψb : W1p volume Ω 1} :
    FiniteEnergyLifting Ω ψb ↔
      ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω ψb g := Iff.rfl

theorem FiniteEnergyLifting.mem_admissibleA {Ω : Opens R2} {ψb : W1p volume Ω 1}
    (h : FiniteEnergyLifting Ω ψb) : ψb ∈ AdmissibleA Ω ψb :=
  ⟨h, by simp⟩

theorem FiniteEnergyLifting.mem_admissibleB {Ω : Opens R2} {ψb : W1p volume Ω 1}
    (h : FiniteEnergyLifting Ω ψb) : ψb ∈ AdmissibleB Ω ψb :=
  admissibleA_subset_admissibleB h.mem_admissibleA

/-- The relaxed collision energy `𝒥[ψ] := (1 / π) |TD²ψ|(Ω)`. -/
def relaxedEnergy (Ω : Opens R2) (ψ : W1p volume Ω 1) : ℝ :=
  (1 / π) * ((td2Measure Ω ψ).variation Set.univ).toReal

theorem relaxedEnergy_def (Ω : Opens R2) (ψ : W1p volume Ω 1) :
    relaxedEnergy Ω ψ = (1 / π) * ((td2Measure Ω ψ).variation Set.univ).toReal := by rfl

/-- The unrelaxed collision energy `J[ψ] := (1 / π) ∫_Ω |g| dx dy` for `TD²ψ = g ∈ L¹(Ω; ℝ²)`. -/
def denseEnergyL1 (Ω : Opens R2) (g : Lp R2 1 (volume.restrict (Ω : Set R2))) : ℝ :=
  (1 / π) * ∫ x in (Ω : Set R2), ‖g x‖

theorem denseEnergyL1_def (Ω : Opens R2) (g : Lp R2 1 (volume.restrict (Ω : Set R2))) :
    denseEnergyL1 Ω g = (1 / π) * ∫ x in (Ω : Set R2), ‖g x‖ := by rfl

theorem relaxedEnergy_nonneg (Ω : Opens R2) (ψ : W1p volume Ω 1) :
    0 ≤ relaxedEnergy Ω ψ :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

theorem denseEnergyL1_nonneg (Ω : Opens R2) (g : Lp R2 1 (volume.restrict (Ω : Set R2))) :
    0 ≤ denseEnergyL1 Ω g :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- On `𝒜`, the relaxed energy `𝒥[ψ]` agrees with the unrelaxed `L¹` energy `J[ψ]`. -/
theorem relaxedEnergy_eq_denseEnergyL1 {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {g : Lp R2 1 (volume.restrict (Ω : Set R2))} (hg : HasDistTD2L1 Ω ψ g) :
    relaxedEnergy Ω ψ = denseEnergyL1 Ω g := by
  rw [relaxedEnergy, td2Measure_eq (hasDistTD2Measure_of_hasDistTD2L1 hg),
    denseEnergyL1, l1ToVectorMeasure]
  congr 1
  let ν : Measure Ω := volume.comap (Subtype.val : Ω → R2)
  have hmp : MeasurePreserving (Subtype.val : Ω → R2) ν (volume.restrict (Ω : Set R2)) :=
    measurePreserving_subtype_coe Ω.isOpen.measurableSet
  have hint : Integrable (fun x : Ω ↦ g x.1) ν :=
    hmp.integrable_comp_of_integrable (memLp_one_iff_integrable.mp (Lp.memLp g))
  rw [Measure.variation_withDensityᵥ hint,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [show (∫⁻ x : Ω, ‖g x.1‖ₑ ∂ν).toReal = ∫ x : Ω, ‖g x.1‖ ∂ν from
    (integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable).symm]
  exact hmp.integral_comp (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)
    (fun x : R2 ↦ ‖g x‖)

/-- Lebesgue decomposition energy identity (Section 5.1): if `TD²ψ = g ℒ² + μ_s` with
`|μ_s| ⊥ ℒ²`, then `𝒥[ψ] = (1 / π) ∫_Ω |g| dx dy + (1 / π) |μ_s|(Ω)`. -/
theorem relaxedEnergy_lebesgue_decomp {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {g : Lp R2 1 (volume.restrict (Ω : Set R2))} {μs : VectorMeasure Ω R2}
    (hμs : VectorMeasure.HasBoundedVariation μs)
    (hdecomp : td2Measure Ω ψ = l1ToVectorMeasure Ω g + μs)
    (hsing : μs.variation ⟂ₘ volume.comap (Subtype.val : Ω → R2)) :
    relaxedEnergy Ω ψ =
      denseEnergyL1 Ω g + (1 / π) * (μs.variation Set.univ).toReal := by
  let ν : Measure Ω := volume.comap (Subtype.val : Ω → R2)
  have hmp : MeasurePreserving (Subtype.val : Ω → R2) ν (volume.restrict (Ω : Set R2)) :=
    measurePreserving_subtype_coe Ω.isOpen.measurableSet
  have hint : Integrable (fun x : Ω ↦ g x.1) ν :=
    hmp.integrable_comp_of_integrable (memLp_one_iff_integrable.mp (Lp.memLp g))
  have hvar_ac : (l1ToVectorMeasure Ω g).variation = ν.withDensity (fun x : Ω ↦ ‖g x.1‖ₑ) :=
    Measure.variation_withDensityᵥ hint
  have hmut : (l1ToVectorMeasure Ω g).variation ⟂ₘ μs.variation := by
    rw [hvar_ac]
    exact hsing.symm.mono_ac (withDensity_absolutelyContinuous ν _)
      Measure.AbsolutelyContinuous.rfl
  obtain ⟨S, hS_meas, hS_ac, hS_s⟩ := hmut
  have hvar_eq : (l1ToVectorMeasure Ω g + μs).variation Set.univ =
      (l1ToVectorMeasure Ω g).variation Set.univ + μs.variation Set.univ := by
    have hadd : ∀ (a b : VectorMeasure Ω R2) (t : Set Ω),
        (a + b).variation t ≤ a.variation t + b.variation t :=
      fun a b t ↦ VectorMeasure.variation_add_le (μ := a) (ν := b) t
    refine le_antisymm (hadd _ _ Set.univ) ?_
    have h1 : (l1ToVectorMeasure Ω g).variation Sᶜ =
        (l1ToVectorMeasure Ω g + μs).variation Sᶜ := by
      refine le_antisymm ?_ ?_
      · calc (l1ToVectorMeasure Ω g).variation Sᶜ
            = ((l1ToVectorMeasure Ω g + μs) + (-μs)).variation Sᶜ := by simp
          _ ≤ (l1ToVectorMeasure Ω g + μs).variation Sᶜ + (-μs).variation Sᶜ :=
              hadd _ _ Sᶜ
          _ = (l1ToVectorMeasure Ω g + μs).variation Sᶜ := by
              rw [VectorMeasure.variation_neg, hS_s, add_zero]
      · calc (l1ToVectorMeasure Ω g + μs).variation Sᶜ
            ≤ (l1ToVectorMeasure Ω g).variation Sᶜ + μs.variation Sᶜ := hadd _ _ Sᶜ
          _ = (l1ToVectorMeasure Ω g).variation Sᶜ := by rw [hS_s, add_zero]
    have h2 : μs.variation S = (l1ToVectorMeasure Ω g + μs).variation S := by
      refine le_antisymm ?_ ?_
      · calc μs.variation S
            = ((l1ToVectorMeasure Ω g + μs) + (-(l1ToVectorMeasure Ω g))).variation S := by simp
          _ ≤ (l1ToVectorMeasure Ω g + μs).variation S +
                (-(l1ToVectorMeasure Ω g)).variation S := hadd _ _ S
          _ = (l1ToVectorMeasure Ω g + μs).variation S := by
              rw [VectorMeasure.variation_neg, hS_ac, add_zero]
      · calc (l1ToVectorMeasure Ω g + μs).variation S
            ≤ (l1ToVectorMeasure Ω g).variation S + μs.variation S := hadd _ _ S
          _ = μs.variation S := by rw [hS_ac, zero_add]
    have hu1 : (l1ToVectorMeasure Ω g).variation Set.univ =
        (l1ToVectorMeasure Ω g).variation Sᶜ := by
      rw [← measure_add_measure_compl hS_meas, hS_ac, zero_add]
    have hu2 : μs.variation Set.univ = μs.variation S := by
      rw [← measure_add_measure_compl hS_meas, hS_s, add_zero]
    rw [hu1, hu2, h1, h2, add_comm, measure_add_measure_compl hS_meas]
  have hfin1 : (l1ToVectorMeasure Ω g).variation Set.univ ≠ (∞ : ℝ≥0∞) := by
    rw [hvar_ac, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint.hasFiniteIntegral.ne
  have hfin2 : μs.variation Set.univ ≠ (∞ : ℝ≥0∞) := hμs.variation_univ_lt_top.ne
  rw [relaxedEnergy, hdecomp, hvar_eq, ENNReal.toReal_add hfin1 hfin2, mul_add]
  congr 1
  rw [denseEnergyL1]
  congr 1
  rw [hvar_ac, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    show (∫⁻ x : Ω, ‖g x.1‖ₑ ∂ν).toReal = ∫ x : Ω, ‖g x.1‖ ∂ν from
      (integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable).symm]
  exact hmp.integral_comp (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)
    (fun x : R2 ↦ ‖g x‖)

/-! ### 4. The `BD(Ω)` Bridge and Norm Identity `\eqref{eq:dense_BD_norm}` -/

/-- Orthogonal gradient `D^⊥ψ = (∂_y ψ, -∂_x ψ)` as an integrable planar vector field. -/
def perpGrad (Ω : Opens R2) (ψ : W1p volume Ω 1) : R2 → R2 :=
  fun x ↦ perpVec (W1p.gradient ψ x)

theorem perpGrad_def (Ω : Opens R2) (ψ : W1p volume Ω 1) (x : R2) :
    perpGrad Ω ψ x = perpVec (W1p.gradient ψ x) := by rfl

theorem integrableOn_perpGrad (Ω : Opens R2) (ψ : W1p volume Ω 1) :
    IntegrableOn (perpGrad Ω ψ) Ω volume :=
  perpVecLIE.toContinuousLinearMap.integrable_comp (memLp_one_iff_integrable.mp (Lp.memLp _))

private lemma coord_integral_perpGrad_eq {Ω : Opens R2} (ψ : W1p volume Ω 1)
    (φ : 𝓓(Ω, ℝ)) (j k : Fin 2) :
    ∫ x in (Ω : Set R2),
        W1p.gradient ψ x j * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single k 1) =
      -∫ x in (Ω : Set R2),
        W1p.value ψ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single k 1))
            x (EuclideanSpace.single j 1) := by
  let ej : R2 := EuclideanSpace.single j (1 : ℝ)
  let ek : R2 := EuclideanSpace.single k (1 : ℝ)
  have hw := ((W1p.hasWeakFDerivOn ψ).hasWeakLineDerivOn
    ej).integral_lineDeriv_smul_eq_neg_integral_smul
    (LineDeriv.lineDerivOp ek φ)
  have h1 : ∀ x : R2,
      (LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) x = lineDeriv ℝ (φ : R2 → ℝ) x ek :=
    fun x ↦ TestFunction.lineDerivOp_apply φ ek x
  have h2 : ∀ x : R2,
      lineDeriv ℝ ((LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) : R2 → ℝ) x ej =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y ek) x ej := by
    intro x
    congr 1
    funext y
    exact h1 y
  have hinner : ∀ x : R2, ⟪ej, W1p.gradient ψ x⟫_ℝ = W1p.gradient ψ x j := by
    intro x
    simp [ej, EuclideanSpace.inner_single_left]
  simp only [smul_eq_mul] at hw
  have hlhs : ∫ x : R2, lineDeriv ℝ ((LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) : R2 → ℝ) x ej *
        W1p.value ψ x =
      ∫ x in (Ω : Set R2), W1p.value ψ x *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y ek) x ej := by
    have hzero : ∀ x : R2, x ∉ (Ω : Set R2) →
        lineDeriv ℝ ((LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) : R2 → ℝ) x ej = 0 :=
      fun x hx ↦ TauCeti.lineDeriv_of_notMem_tsupport
        (fun h ↦ hx ((LineDeriv.lineDerivOp ek φ).tsupport_subset h)) ej
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set R2))
      (fun x hx ↦ by simp [hzero x hx])]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [h2 x, mul_comm])
  have hrhs : ∫ x : R2, ((LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) : R2 → ℝ) x *
        ((innerSL ℝ) (W1p.gradient ψ x)) ej =
      ∫ x in (Ω : Set R2), W1p.gradient ψ x j * lineDeriv ℝ (φ : R2 → ℝ) x ek := by
    have hzero : ∀ x : R2, x ∉ (Ω : Set R2) →
        ((LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) : R2 → ℝ) x = 0 :=
      fun x hx ↦ image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx ((LineDeriv.lineDerivOp ek φ).tsupport_subset h))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set R2))
      (fun x hx ↦ by simp [hzero x hx])]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [h1 x, innerSL_apply_apply, real_inner_comm, hinner x, mul_comm])
  rw [hlhs, hrhs] at hw
  exact by linarith

private lemma lineDeriv_comm_test {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (j k : Fin 2) (x : R2) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single k 1))
      x (EuclideanSpace.single j 1) =
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single k 1) := by
  have h := TestFunction.lineDeriv_lineDerivOp_comm φ (EuclideanSpace.single k (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ)) x
  have hrew : ∀ (v : R2),
      ((LineDeriv.lineDerivOp v φ : 𝓓(Ω, ℝ)) : R2 → ℝ) = fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y v :=
    fun v ↦ funext fun y ↦ TestFunction.lineDerivOp_apply φ v y
  rw [hrew, hrew] at h
  exact h

private lemma matrixEntry_td2_apply {Ω : Opens R2} (μ : VectorMeasure Ω R2)
    (j k : Fin 2) (φ : 𝓓(Ω, ℝ)) :
    ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
        (VectorMeasure.mapRangeL td2ToSymmMatCLM μ).matrixEntry j k] =
      if j = 0 ∧ k = 0 then
        (1 / 2 : ℝ) * ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]
      else if j = 1 ∧ k = 1 then
        -(1 / 2 : ℝ) * ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]
      else
        -(1 / 2 : ℝ) * ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1] := by
  have hentry : (VectorMeasure.mapRangeL td2ToSymmMatCLM μ).matrixEntry j k =
      if j = 0 ∧ k = 0 then (1 / 2 : ℝ) • coordSignedMeasure μ 0
      else if j = 1 ∧ k = 1 then (-(1 / 2 : ℝ)) • coordSignedMeasure μ 0
      else (-(1 / 2 : ℝ)) • coordSignedMeasure μ 1 := by
    ext s hs
    rw [VectorMeasure.matrixEntry_apply, VectorMeasure.mapRangeL_apply]
    fin_cases j <;> fin_cases k <;>
      simp [td2ToSymmMatCLM_apply, td2ToSymmMatLM, coordSignedMeasure_apply] <;> ring
  rw [hentry]
  split_ifs
  · rw [VectorMeasure.integral_smul_vectorMeasure]; rfl
  · rw [VectorMeasure.integral_smul_vectorMeasure]; simp [smul_eq_mul]
  · rw [VectorMeasure.integral_smul_vectorMeasure]; simp [smul_eq_mul]

/-- Exact distributional identity linking `TD²ψ` and `E(D^⊥ψ)`. -/
theorem hasSymmDeriv_perpGrad_iff_hasDistTD2Measure {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {μ : VectorMeasure Ω R2} :
    HasSymmDeriv Ω (perpGrad Ω ψ) (VectorMeasure.mapRangeL td2ToSymmMatCLM μ) ↔
      HasDistTD2Measure Ω ψ μ := by
  have hLHS : ∀ (φ : 𝓓(Ω, ℝ)) (j k : Fin 2),
      (1 / 2 : ℝ) * ∫ x in (Ω : Set R2),
          (perpGrad Ω ψ x j * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single k 1) +
            perpGrad Ω ψ x k * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1)) =
        if j = 0 ∧ k = 0 then
          -(1 / 2 : ℝ) * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x
        else if j = 1 ∧ k = 1 then
          (1 / 2 : ℝ) * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x
        else
          (1 / 2 : ℝ) * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x := by
    intro φ j k
    have hint_term : ∀ a b : Fin 2,
        IntegrableOn (fun x ↦ W1p.gradient ψ x a *
          lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single b 1)) Ω volume := by
      intro a b
      let eb : R2 := EuclideanSpace.single b (1 : ℝ)
      have hrew : ((LineDeriv.lineDerivOp eb φ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
          fun x ↦ lineDeriv ℝ (φ : R2 → ℝ) x eb :=
        funext fun x ↦ TestFunction.lineDerivOp_apply φ eb x
      have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : R2 → ℝ) x eb) := by
        have := (LineDeriv.lineDerivOp eb φ).continuous
        rwa [hrew] at this
      have hld_cpt : HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : R2 → ℝ) x eb) := by
        have := (LineDeriv.lineDerivOp eb φ).hasCompactSupport
        rwa [hrew] at this
      obtain ⟨C, hC⟩ := hld_cpt.exists_bound_of_continuous hld_cont
      have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp
        (memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient ψ)))).bdd_mul
        hld_cont.aestronglyMeasurable (ae_of_all _ hC)
      exact hmul.congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hint_ψ : ∀ a b : Fin 2,
        IntegrableOn (fun x ↦ W1p.value ψ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single b 1))
            x (EuclideanSpace.single a 1)) Ω volume := by
      intro a b
      let ea : R2 := EuclideanSpace.single a (1 : ℝ)
      let eb : R2 := EuclideanSpace.single b (1 : ℝ)
      let η : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp ea (LineDeriv.lineDerivOp eb φ)
      have hrew : ((LineDeriv.lineDerivOp eb φ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
          fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y eb :=
        funext fun y ↦ TestFunction.lineDerivOp_apply φ eb y
      have hη_eq : ∀ x, W1p.value ψ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single b 1))
            x (EuclideanSpace.single a 1) = W1p.value ψ x * η x := by
        intro x
        congr 1
        change _ = (LineDeriv.lineDerivOp ea (LineDeriv.lineDerivOp eb φ) : 𝓓(Ω, ℝ)) x
        rw [TestFunction.lineDerivOp_apply, hrew]
      obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
      exact ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value ψ))).bdd_mul
        η.continuous.aestronglyMeasurable (ae_of_all _ hC)).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [mul_comm, hη_eq x])
    fin_cases j <;> fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, true_and, ↓reduceIte, perpGrad, perpVec_apply_zero]
      rw [show (fun x ↦ W1p.gradient ψ x 1 *
              lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1) +
            W1p.gradient ψ x 1 * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1)) =
          fun x ↦ 2 * (W1p.gradient ψ x 1 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1)) by funext x; ring,
        integral_const_mul, coord_integral_perpGrad_eq ψ φ 1 0]
      simp_rw [lineDeriv_comm_test φ 1 0]
      unfold td2Test0
      simp_rw [show ∀ x, W1p.value ψ x *
          (2 * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
            x (EuclideanSpace.single 0 1)) =
          2 * (W1p.value ψ x *
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
              x (EuclideanSpace.single 0 1)) by intro x; ring,
        integral_const_mul]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
        false_and, true_and, ↓reduceIte, perpGrad, perpVec_apply_zero, perpVec_apply_one, neg_mul]
      have hrew_l : (fun x ↦ W1p.gradient ψ x 1 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1) +
            -(W1p.gradient ψ x 0 * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1))) =
          fun x ↦ W1p.gradient ψ x 1 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1) -
          W1p.gradient ψ x 0 * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1) := by
        funext x; ring
      rw [hrew_l, integral_sub (hint_term 1 1) (hint_term 0 0),
        coord_integral_perpGrad_eq ψ φ 1 1, coord_integral_perpGrad_eq ψ φ 0 0]
      unfold td2Test1
      have hsub := integral_sub (hint_ψ 0 0) (hint_ψ 1 1)
      have hrew : (fun x ↦ W1p.value ψ x *
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
              x (EuclideanSpace.single 0 1) -
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
              x (EuclideanSpace.single 1 1))) =
          fun x ↦ W1p.value ψ x *
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
              x (EuclideanSpace.single 0 1) -
          W1p.value ψ x *
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
              x (EuclideanSpace.single 1 1) := by funext x; ring
      rw [hrew, hsub]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, and_false,
        false_and, ↓reduceIte, perpGrad, perpVec_apply_zero, perpVec_apply_one, neg_mul]
      have hrew_l : (fun x ↦ -(W1p.gradient ψ x 0 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1)) +
            W1p.gradient ψ x 1 * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1)) =
          fun x ↦ W1p.gradient ψ x 1 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1) -
          W1p.gradient ψ x 0 * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 0 1) := by
        funext x; ring
      rw [hrew_l, integral_sub (hint_term 1 1) (hint_term 0 0),
        coord_integral_perpGrad_eq ψ φ 1 1, coord_integral_perpGrad_eq ψ φ 0 0]
      unfold td2Test1
      have hsub := integral_sub (hint_ψ 0 0) (hint_ψ 1 1)
      have hrew : (fun x ↦ W1p.value ψ x *
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
              x (EuclideanSpace.single 0 1) -
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
              x (EuclideanSpace.single 1 1))) =
          fun x ↦ W1p.value ψ x *
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
              x (EuclideanSpace.single 0 1) -
          W1p.value ψ x *
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
              x (EuclideanSpace.single 1 1) := by funext x; ring
      rw [hrew, hsub]
      ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, perpGrad,
        perpVec_apply_one, neg_mul]
      rw [show (fun x ↦ -(W1p.gradient ψ x 0 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1)) +
            -(W1p.gradient ψ x 0 * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1))) =
          fun x ↦ -2 * (W1p.gradient ψ x 0 *
            lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1)) by funext x; ring,
        integral_const_mul, coord_integral_perpGrad_eq ψ φ 0 1]
      unfold td2Test0
      simp_rw [show ∀ x, W1p.value ψ x *
          (2 * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
            x (EuclideanSpace.single 0 1)) =
          2 * (W1p.value ψ x *
            lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
              x (EuclideanSpace.single 0 1)) by intro x; ring,
        integral_const_mul]
      ring
  rw [hasSymmDeriv_iff_testFunction]
  constructor
  · rintro ⟨_, _, hpair⟩
    have hbv : VectorMeasure.HasBoundedVariation μ := by
      rw [VectorMeasure.hasBoundedVariation_iff]
      have hfin : (VectorMeasure.mapRangeL td2ToSymmMatCLM μ).variation Set.univ < (∞ : ℝ≥0∞) := by
        have := VectorMeasure.isFiniteMeasure_variation_matrix
          (VectorMeasure.mapRangeL td2ToSymmMatCLM μ)
        exact measure_lt_top _ _
      rw [variation_mapRangeL_td2ToSymmMatCLM] at hfin
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / Real.sqrt 2) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      by_contra htop
      rw [not_lt_top_iff] at htop
      rw [htop, ENNReal.mul_top hpos.ne'] at hfin
      exact (lt_irrefl (∞ : ℝ≥0∞)) hfin
    refine ⟨hbv, ?_, ?_⟩
    · intro φ
      have h00 := hpair φ 0 0
      rw [hLHS φ 0 0, matrixEntry_td2_apply μ 0 0 φ] at h00
      simp only [true_and, ↓reduceIte] at h00
      linarith
    · intro φ
      have h01 := hpair φ 0 1
      rw [hLHS φ 0 1, matrixEntry_td2_apply μ 0 1 φ] at h01
      simp only [Fin.isValue, true_and, false_and, zero_ne_one, one_ne_zero, ↓reduceIte] at h01
      linarith
  · rintro ⟨_, h0, h1⟩
    refine ⟨integrableOn_perpGrad Ω ψ, fun s ↦ td2ToSymmMatCLM_isSymm (μ s), ?_⟩
    intro φ j k
    rw [hLHS φ j k, matrixEntry_td2_apply μ j k φ]
    split_ifs <;> linarith [h0 φ, h1 φ]

/-- Every `ψ ∈ 𝒳_T(Ω)` satisfies `D^⊥ψ ∈ BD(Ω)`. -/
theorem memBD_perpGrad_of_mem_XT {Ω : Opens R2} {ψ : W1p volume Ω 1} (hψ : ψ ∈ XT Ω) :
    MemBD Ω (perpGrad Ω ψ) :=
  (hasSymmDeriv_perpGrad_iff_hasDistTD2Measure.mpr (hasDistTD2Measure_td2Measure hψ)).memBD

/-- **Equation (4.12) (`\eqref{eq:dense_BD_norm}`)**: for every `ψ ∈ 𝒳_T(Ω)`,
`‖D^⊥ψ‖_{BD(Ω)} = ‖Dψ‖_{L¹(Ω)} + (1 / √2) |TD²ψ|(Ω)`. -/
theorem bdNorm_perpGrad_eq {Ω : Opens R2} {ψ : W1p volume Ω 1} (hψ : ψ ∈ XT Ω) :
    bdNorm Ω (perpGrad Ω ψ) =
      (∫ x in (Ω : Set R2), ‖W1p.gradient ψ x‖) +
        (1 / Real.sqrt 2) * ((td2Measure Ω ψ).variation Set.univ).toReal := by
  rw [bdNorm_def]
  have hL1 : ∫ x in (Ω : Set R2), ‖perpGrad Ω ψ x‖ = ∫ x in (Ω : Set R2), ‖W1p.gradient ψ x‖ := by
    simp only [perpGrad, norm_perpVec]
  rw [hL1]
  congr 1
  have hsd := hasSymmDeriv_perpGrad_iff_hasDistTD2Measure.mpr (hasDistTD2Measure_td2Measure hψ)
  rw [symmDeriv_eq hsd, variation_mapRangeL_td2ToSymmMatCLM,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2611_07837
