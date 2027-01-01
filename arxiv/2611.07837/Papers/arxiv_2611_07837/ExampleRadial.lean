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

public import Papers.arxiv_2611_07837.ExampleRadialDomain

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.RectifiableBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Section 6.1 (Part 2): Exact Minimum on an Annular Sector

Formalizes Proposition 6.1 (`prop:radial_sector_minimum`, `arXiv:2611.07837v2`):

* `radialCalibrationZ x = (-(x₀² - x₁²) / r², 2 x₀ x₁ / r²)`: unit-norm calibration field on
  `ℝ² \ {0}` solving `smoothELOp Z = 0` and `smoothBC Z ν = 0` on both circular arcs and both
  radial sides of `annularSector ρ R α`.
* `radialStream κ α x = κ * sectorAngle α x`: exact minimizer in both `𝒜` and `ℬ` with minimum
  energy `(2 |κ| α / π) log (R / ρ)` (and `|κ| log (R / ρ)` for `α = π / 2`), valid for all
  `κ ∈ ℝ` (including `κ < 0`) and all `0 < α < 2π` (including non-convex sectors `α ≥ π`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Radial Calibration Field `Z` and Stream Function `ψ_* = κ θ` -/

/-- The unit calibration field `Z(x, y) = (-(x² - y²) / (x² + y²), 2xy / (x² + y²))`. -/
@[expose]
def radialCalibrationZ (x : R2) : R2 :=
  mkR2 (-(x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2))
       (2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2))

/-- The radial-flow stream function `ψ_*(x) = κ θ(x)` on `sectorSlit α`. -/
@[expose]
def radialStream (κ α : ℝ) (x : R2) : ℝ := κ * sectorAngle α x

theorem contDiffOn_radialStream (κ α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialStream κ α) (sectorSlit α) :=
  contDiffOn_const.mul (contDiffOn_sectorAngle α)

theorem r2_sq_pos {x : R2} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [← hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)

theorem norm_radialCalibrationZ {x : R2} (hx : x ≠ 0) : ‖radialCalibrationZ x‖ = 1 := by
  have hr : 0 < x 0 ^ 2 + x 1 ^ 2 := r2_sq_pos hx
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [radialCalibrationZ, mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
  field_simp; ring

theorem contDiffOn_radialCalibrationZ :
    ContDiffOn ℝ (⊤ : ℕ∞) radialCalibrationZ ({0}ᶜ : Set R2) := by
  have hc : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ x 0 ^ 2 + x 1 ^ 2) :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have h0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : R2 ↦ -(x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2)) ({0}ᶜ : Set R2) :=
    (((hc 0).pow 2).sub ((hc 1).pow 2)).neg.contDiffOn.div hr.contDiffOn
      fun x hx ↦ (r2_sq_pos hx).ne'
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : R2 ↦ 2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)) ({0}ᶜ : Set R2) :=
    ((contDiff_const.mul (hc 0)).mul (hc 1)).contDiffOn.div hr.contDiffOn
      fun x hx ↦ (r2_sq_pos hx).ne'
  have heq : radialCalibrationZ = fun x : R2 ↦
      (-(x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext x; ext i; fin_cases i <;> simp [radialCalibrationZ]
  rw [heq]
  exact (h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)

private lemma hasFDerivAt_div_fn {f g : R2 → ℝ} {f' g' : R2 →L[ℝ] ℝ} {x : R2}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgn : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      (f x • -(g x ^ 2)⁻¹ • g' + (g x)⁻¹ • f') x :=
  (hf.mul ((hasDerivAt_inv hgn).comp_hasFDerivAt x hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

/-- Exact interior Euler–Lagrange equation `smoothELOp radialCalibrationZ = 0` on `ℝ² \ {0}`. -/
theorem smoothELOp_radialCalibrationZ {x : R2} (hx : x ≠ 0) :
    smoothELOp radialCalibrationZ x = 0 := by
  have hopen : IsOpen ({0}ᶜ : Set R2) := isOpen_compl_singleton
  have hp_Z0 : ∀ j : Fin 2, ∀ y : R2, y ≠ 0 →
      partialDeriv j (fun p : R2 ↦ radialCalibrationZ p 0) y =
        match j with
        | 0 => -4 * y 0 * y 1 ^ 2 / (y 0 ^ 2 + y 1 ^ 2) ^ 2
        | 1 => 4 * y 0 ^ 2 * y 1 / (y 0 ^ 2 + y 1 ^ 2) ^ 2 := fun j y hy ↦ by
    have hr := (r2_sq_pos hy).ne'
    have h0 : HasFDerivAt (fun p : R2 ↦ p 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have h1 : HasFDerivAt (fun p : R2 ↦ p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hnum := ((h0.pow 2).sub (h1.pow 2)).neg
    have hden := (h0.pow 2).add (h1.pow 2)
    have hfd := hasFDerivAt_div_fn hnum hden hr
    have hfd' : fderiv ℝ (fun p : R2 ↦ -(p 0 ^ 2 - p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2)) y = _ :=
      hfd.fderiv
    simp only [partialDeriv, radialCalibrationZ, mkR2_apply_zero]
    rw [hfd']
    fin_cases j <;> simp <;> field_simp <;> ring
  have hp_Z1 : ∀ j : Fin 2, ∀ y : R2, y ≠ 0 →
      partialDeriv j (fun p : R2 ↦ radialCalibrationZ p 1) y =
        match j with
        | 0 => 2 * y 1 * (y 1 ^ 2 - y 0 ^ 2) / (y 0 ^ 2 + y 1 ^ 2) ^ 2
        | 1 => 2 * y 0 * (y 0 ^ 2 - y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2) ^ 2 := fun j y hy ↦ by
    have hr := (r2_sq_pos hy).ne'
    have h0 : HasFDerivAt (fun p : R2 ↦ p 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have h1 : HasFDerivAt (fun p : R2 ↦ p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hnum := (h0.const_mul 2).mul h1
    have hden := (h0.pow 2).add (h1.pow 2)
    have hfd := hasFDerivAt_div_fn hnum hden hr
    have hfd' : fderiv ℝ (fun p : R2 ↦ 2 * p 0 * p 1 / (p 0 ^ 2 + p 1 ^ 2)) y = _ :=
      hfd.fderiv
    simp only [partialDeriv, radialCalibrationZ, mkR2_apply_one]
    rw [hfd']
    fin_cases j <;> simp <;> field_simp <;> ring
  have hr := (r2_sq_pos hx).ne'
  have h0 : HasFDerivAt (fun p : R2 ↦ p 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun p : R2 ↦ p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hden2 := ((h0.pow 2).add (h1.pow 2)).pow 2
  have hden2_ne : (x 0 ^ 2 + x 1 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hZ0_01 : partialDeriv2 0 1 (fun p ↦ radialCalibrationZ p 0) x =
      (-8 * x 0 ^ 3 * x 1 + 8 * x 0 * x 1 ^ 3) / (x 0 ^ 2 + x 1 ^ 2) ^ 3 := by
    have hev : partialDeriv 1 (fun p ↦ radialCalibrationZ p 0) =ᶠ[𝓝 x]
        fun y : R2 ↦ 4 * y 0 ^ 2 * y 1 / (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hx] with y hy; exact hp_Z0 1 y hy
    have hfd := hasFDerivAt_div_fn (((h0.pow 2).const_mul 4).mul h1) hden2 hden2_ne
    have hfd' : fderiv ℝ (fun y : R2 ↦ 4 * y 0 ^ 2 * y 1 / (y 0 ^ 2 + y 1 ^ 2) ^ 2) x = _ :=
      hfd.fderiv
    change fderiv ℝ (partialDeriv 1 (fun p ↦ radialCalibrationZ p 0)) x
      (EuclideanSpace.single 0 1) = _
    rw [hev.fderiv_eq, hfd']; simp; field_simp; ring
  have hZ1_00 : partialDeriv2 0 0 (fun p ↦ radialCalibrationZ p 1) x =
      (4 * x 0 ^ 3 * x 1 - 12 * x 0 * x 1 ^ 3) / (x 0 ^ 2 + x 1 ^ 2) ^ 3 := by
    have hev : partialDeriv 0 (fun p ↦ radialCalibrationZ p 1) =ᶠ[𝓝 x]
        fun y : R2 ↦ 2 * y 1 * (y 1 ^ 2 - y 0 ^ 2) / (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hx] with y hy; exact hp_Z1 0 y hy
    have hfd := hasFDerivAt_div_fn
      ((h1.const_mul 2).mul ((h1.pow 2).sub (h0.pow 2))) hden2 hden2_ne
    have hfd' : fderiv ℝ (fun y : R2 ↦
        2 * y 1 * (y 1 ^ 2 - y 0 ^ 2) / (y 0 ^ 2 + y 1 ^ 2) ^ 2) x = _ := hfd.fderiv
    change fderiv ℝ (partialDeriv 0 (fun p ↦ radialCalibrationZ p 1)) x
      (EuclideanSpace.single 0 1) = _
    rw [hev.fderiv_eq, hfd']; simp; field_simp; ring
  have hZ1_11 : partialDeriv2 1 1 (fun p ↦ radialCalibrationZ p 1) x =
      (-12 * x 0 ^ 3 * x 1 + 4 * x 0 * x 1 ^ 3) / (x 0 ^ 2 + x 1 ^ 2) ^ 3 := by
    have hev : partialDeriv 1 (fun p ↦ radialCalibrationZ p 1) =ᶠ[𝓝 x]
        fun y : R2 ↦ 2 * y 0 * (y 0 ^ 2 - y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hx] with y hy; exact hp_Z1 1 y hy
    have hfd := hasFDerivAt_div_fn
      ((h0.const_mul 2).mul ((h0.pow 2).sub (h1.pow 2))) hden2 hden2_ne
    have hfd' : fderiv ℝ (fun y : R2 ↦
        2 * y 0 * (y 0 ^ 2 - y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2) ^ 2) x = _ := hfd.fderiv
    change fderiv ℝ (partialDeriv 1 (fun p ↦ radialCalibrationZ p 1)) x
      (EuclideanSpace.single 1 1) = _
    rw [hev.fderiv_eq, hfd']; simp; field_simp; ring
  simp only [smoothELOp, hZ0_01, hZ1_00, hZ1_11]
  field_simp; ring

/-- Exact formula `TD²(κ θ)(x) = (2 κ / r²) Z(x)` on `sectorSlit α`. -/
theorem td2Classical_radialStream (κ α : ℝ) {x : R2} (hx : x ∈ sectorSlit α) :
    td2Classical (radialStream κ α) x =
      (2 * κ / (x 0 ^ 2 + x 1 ^ 2)) • radialCalibrationZ x := by
  have hp_ang : ∀ y ∈ sectorSlit α,
      partialDeriv 0 (sectorAngle α) y = -y 1 / (y 0 ^ 2 + y 1 ^ 2) ∧
      partialDeriv 1 (sectorAngle α) y = y 0 / (y 0 ^ 2 + y 1 ^ 2) := fun y hy ↦ by
    let r2cL : R2 →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Complex.I
    have hr2c : r2ToComplex = r2cL := funext fun w ↦ by
      apply Complex.ext <;> simp [r2cL, r2ToComplex_re, r2ToComplex_im]
    have hl : HasFDerivAt r2ToComplex r2cL (rotR2 (-α / 2) y) := hr2c ▸ r2cL.hasFDerivAt
    have hf : HasFDerivAt (fun w : R2 ↦ r2ToComplex (rotR2 (-α / 2) w))
        (r2cL.comp (rotR2 (-α / 2)).toContinuousLinearMap) y :=
      hl.comp y (rotR2 (-α / 2)).toContinuousLinearMap.hasFDerivAt
    have harg := (hasDerivAt_id (r2ToComplex (rotR2 (-α / 2) y))).hasFDerivAt_arg hy
    have hcomp := (harg.comp y hf).add (hasFDerivAt_const (𝕜 := ℝ) (α / 2) y)
    have hr := (r2_sq_pos (ne_zero_of_mem_sectorSlit hy)).ne'
    have hval : ∀ v : R2,
        fderiv ℝ (sectorAngle α) y v =
          (-y 1 * v 0 + y 0 * v 1) / (y 0 ^ 2 + y 1 ^ 2) := fun v ↦ by
      have hfd_eq : sectorAngle α = fun w ↦ Complex.arg (r2ToComplex (rotR2 (-α / 2) w)) + α / 2 :=
        funext (sectorAngle_def α)
      have hcomp' : fderiv ℝ (fun w ↦ Complex.arg (r2ToComplex (rotR2 (-α / 2) w)) + α / 2) y = _ :=
        hcomp.fderiv
      rw [hfd_eq, hcomp']
      simp only [ContinuousLinearMap.comp_apply, add_zero, Complex.imCLM_apply, one_div,
        ← hr2c, id_eq]
      change (r2ToComplex (rotR2 (-α / 2) v) • (r2ToComplex (rotR2 (-α / 2) y))⁻¹).im = _
      rw [smul_eq_mul, r2ToComplex_rotR2, r2ToComplex_rotR2]
      have hexp_ne : Complex.exp ((-α / 2 : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hz_ne : r2ToComplex y ≠ 0 := by
        intro h0
        have := congrArg norm h0; rw [r2ToComplex_norm, norm_zero] at this
        exact ne_zero_of_mem_sectorSlit hy (norm_eq_zero.mp this)
      rw [show (Complex.exp ((-α / 2 : ℝ) * Complex.I) * r2ToComplex v) *
          (Complex.exp ((-α / 2 : ℝ) * Complex.I) * r2ToComplex y)⁻¹ =
          r2ToComplex v / r2ToComplex y by field_simp [hexp_ne, hz_ne]]
      rw [Complex.div_im, Complex.normSq_apply]
      simp [r2ToComplex_re, r2ToComplex_im]; field_simp; ring
    exact ⟨by simpa [partialDeriv] using hval (EuclideanSpace.single 0 1),
      by simpa [partialDeriv] using hval (EuclideanSpace.single 1 1)⟩
  have hne : x ≠ 0 := ne_zero_of_mem_sectorSlit hx
  have hr := (r2_sq_pos hne).ne'
  have hp_ψ : ∀ k : Fin 2, partialDeriv k (radialStream κ α) =ᶠ[𝓝 x]
      fun y : R2 ↦ κ * match k with
        | 0 => -y 1 / (y 0 ^ 2 + y 1 ^ 2)
        | 1 => y 0 / (y 0 ^ 2 + y 1 ^ 2) := fun k ↦ by
    filter_upwards [(isOpen_sectorSlit α).mem_nhds hx] with y hy
    have hd := ((contDiffOn_sectorAngle α).contDiffAt
      ((isOpen_sectorSlit α).mem_nhds hy)).differentiableAt (by norm_num)
    have h1 : partialDeriv k (radialStream κ α) y = κ * partialDeriv k (sectorAngle α) y := by
      have hf := (hd.hasFDerivAt.const_mul κ).fderiv
      change fderiv ℝ (fun w ↦ κ * sectorAngle α w) y (EuclideanSpace.single k 1) = _
      rw [hf]; simp [partialDeriv]
    rw [h1]
    fin_cases k
    · exact congrArg (κ * ·) (hp_ang y hy).1
    · exact congrArg (κ * ·) (hp_ang y hy).2
  have h0 : HasFDerivAt (fun p : R2 ↦ p 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun p : R2 ↦ p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hden := (h0.pow 2).add (h1.pow 2)
  have h01 : partialDeriv2 0 1 (radialStream κ α) x =
      κ * (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    have hfd := (hasFDerivAt_div_fn h0 hden hr).const_mul κ
    have hfd' : fderiv ℝ (fun y : R2 ↦ κ * (y 0 / (y 0 ^ 2 + y 1 ^ 2))) x = _ := hfd.fderiv
    change fderiv ℝ (partialDeriv 1 (radialStream κ α)) x (EuclideanSpace.single 0 1) = _
    rw [(hp_ψ 1).fderiv_eq, hfd']; simp; field_simp; ring
  have h00 : partialDeriv2 0 0 (radialStream κ α) x =
      2 * κ * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    have hfd := (hasFDerivAt_div_fn h1.neg hden hr).const_mul κ
    have hfd' : fderiv ℝ (fun y : R2 ↦ κ * (-y 1 / (y 0 ^ 2 + y 1 ^ 2))) x = _ := hfd.fderiv
    change fderiv ℝ (partialDeriv 0 (radialStream κ α)) x (EuclideanSpace.single 0 1) = _
    rw [(hp_ψ 0).fderiv_eq, hfd']; simp; field_simp
  have h11 : partialDeriv2 1 1 (radialStream κ α) x =
      -2 * κ * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    have hfd := (hasFDerivAt_div_fn h0 hden hr).const_mul κ
    have hfd' : fderiv ℝ (fun y : R2 ↦ κ * (y 0 / (y 0 ^ 2 + y 1 ^ 2))) x = _ := hfd.fderiv
    change fderiv ℝ (partialDeriv 1 (radialStream κ α)) x (EuclideanSpace.single 1 1) = _
    rw [(hp_ψ 1).fderiv_eq, hfd']; simp; field_simp
  ext i; fin_cases i <;> simp [td2Classical, h01, h00, h11, radialCalibrationZ, mkR2_apply_zero,
    mkR2_apply_one] <;> field_simp; ring

/-! ### 2. Boundary Condition on `∂*(annularSector ρ R α)` -/

theorem smoothBC_radialCalibrationZ_radial {x ν : R2} (hx : x ≠ 0)
    (hν : ‖ν‖ = 1) (horth : ⟪x, ν⟫_ℝ = 0) :
    smoothBC radialCalibrationZ x ν = 0 := by
  have hr := (r2_sq_pos hx).ne'
  have hsq_x : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsq_ν : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq ν
    rw [Fin.sum_univ_two, hν] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hdot : x 0 * ν 0 + x 1 * ν 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
      using horth
  have hcross : (x 0 * ν 1 - x 1 * ν 0) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    nlinarith [hdot, hsq_ν]
  have hbc_sq : (smoothBC radialCalibrationZ x ν) =
      (2 * (x 1 ^ 2 - x 0 ^ 2) * (ν 0 * ν 1) + 2 * x 0 * x 1 * (ν 0 ^ 2 - ν 1 ^ 2)) /
        (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [smoothBC, radialCalibrationZ, mkR2_apply_zero, mkR2_apply_one]
    field_simp; ring
  rw [hbc_sq, div_eq_zero_iff]
  left
  have : 2 * (x 1 ^ 2 - x 0 ^ 2) * (ν 0 * ν 1) + 2 * x 0 * x 1 * (ν 0 ^ 2 - ν 1 ^ 2) =
      2 * (x 0 * ν 0 + x 1 * ν 1) * (x 1 * ν 0 - x 0 * ν 1) := by ring
  rw [this, hdot]; ring

theorem smoothBC_radialCalibrationZ_arc {x ν : R2} (hx : x ≠ 0)
    (hpar : ∃ t : ℝ, ν = t • x) :
    smoothBC radialCalibrationZ x ν = 0 := by
  obtain ⟨t, rfl⟩ := hpar
  have hr := (r2_sq_pos hx).ne'
  simp only [smoothBC, radialCalibrationZ, mkR2_apply_zero, mkR2_apply_one,
    PiLp.smul_apply, smul_eq_mul]
  field_simp; ring

private lemma outerNormal_parallel_of_radial {s : Set R2} {y : R2} (hy : y ≠ 0)
    (hs : ∀ e : R2 ≃ₗᵢ[ℝ] R2, e ⁻¹' s = s)
    (hyRB : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) s) :
    ∃ t : ℝ, TauCeti.outerNormal volume (⊤ : Opens R2) s y = t • y := by
  let u : R2 := ‖y‖⁻¹ • y
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hinv : ∀ z : R2, (2 * ⟪(2 * ⟪z, u⟫_ℝ) • u - z, u⟫_ℝ) • u - ((2 * ⟪z, u⟫_ℝ) • u - z) = z :=
    fun z ↦ by
      rw [inner_sub_left, real_inner_smul_left, hu_inner, mul_one]
      rw [show 2 * (2 * ⟪z, u⟫_ℝ - ⟪z, u⟫_ℝ) = 2 * ⟪z, u⟫_ℝ by ring, sub_sub_cancel]
  let e : R2 ≃ₗᵢ[ℝ] R2 :=
    { toFun := fun z ↦ (2 * ⟪z, u⟫_ℝ) • u - z
      invFun := fun z ↦ (2 * ⟪z, u⟫_ℝ) • u - z
      left_inv := hinv
      right_inv := hinv
      map_add' := fun z w ↦ by
        rw [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; ring_nf
      norm_map' := fun z ↦ by
        dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
          Real.norm_eq_abs, hu_norm, mul_one, sq_abs, real_inner_smul_left,
          real_inner_comm u z]
        ring }
  have hey : e y = y := by
    change (2 * ⟪y, u⟫_ℝ) • u - y = y
    have hyu : ⟪y, u⟫_ℝ = ‖y‖ := by
      simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hy_pos.ne']
    rw [hyu]
    simp only [u, smul_smul, show 2 * ‖y‖ * ‖y‖⁻¹ = (2 : ℝ) by field_simp [hy_pos.ne']]
    rw [two_smul, add_sub_cancel_right]
  have htop : Opens.comap (e : C(R2, R2)) (⊤ : Opens R2) = ⊤ := rfl
  have heq := TauCeti.outerNormal_preimage_lie e e.measurePreserving
    (Ω := (⊤ : Opens R2)) (s := s) (x := y) (by rwa [hey])
  rw [htop, hs e, hey] at heq
  let v := TauCeti.outerNormal volume (⊤ : Opens R2) s y
  have hv_eq : v = (2 * ⟪v, u⟫_ℝ) • u - v := heq
  refine ⟨⟪v, u⟫_ℝ * ‖y‖⁻¹, ?_⟩
  have h2v : (2 : ℝ) • v = (2 : ℝ) • (⟪v, u⟫_ℝ • u) := by
    rw [two_smul, smul_smul]
    exact eq_sub_iff_add_eq.mp hv_eq
  have hv_u : v = ⟪v, u⟫_ℝ • u := smul_right_injective R2 (two_ne_zero : (2 : ℝ) ≠ 0) h2v
  exact hv_u.trans (by simp [u, smul_smul])

theorem smoothBC_radialCalibrationZ_annularSector_ae {ρ R α : ℝ}
    (hρ : 0 < ρ) (hR : ρ < R) (hα : 0 < α) (hα2 : α < 2 * π) :
    ∀ᵐ y ∂(μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (annularSector ρ R α : Set R2)),
      smoothBC radialCalibrationZ y
        (TauCeti.outerNormal volume (⊤ : Opens R2) (annularSector ρ R α : Set R2) y) = 0 := by
  let Ω := annularSector ρ R α
  let ν := TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2)
  let RB := TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)
  have hΩ_adm := admissibleDomain_annularSector hρ hR hα hα2
  have hΩ_lfp : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn
      volume (⊤ : Opens R2) (Ω : Set R2) :=
    hΩ_adm.isLipschitz.hasLocallyFinitePerimeterOn
  have hball_lfp : ∀ r : ℝ, 0 < r →
      PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn
        volume (⊤ : Opens R2) (Metric.ball (0 : R2) r) :=
    fun r hr ↦ (isBoundedLipschitzDomain_ball (by decide : 0 < 2) 0 hr).hasLocallyFinitePerimeterOn
  have hhalf_lfp : ∀ (n : R2), ‖n‖ = 1 →
      PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn
        volume (⊤ : Opens R2) {z : R2 | ⟪z, n⟫_ℝ < 0} :=
    fun n hn ↦ hasLocallyFinitePerimeterOn_setOf_inner_lt hn 0
  let C : Set R2 :=
    {mkR2 ρ 0, mkR2 R 0,
     mkR2 (ρ * Real.cos α) (ρ * Real.sin α), mkR2 (R * Real.cos α) (R * Real.sin α)}
  have hC_zero : (μHE[1] : Measure R2) C = 0 :=
    measure_union_null (euclideanHausdorffMeasure_singleton_zero _)
      (measure_union_null (euclideanHausdorffMeasure_singleton_zero _)
        (measure_union_null (euclideanHausdorffMeasure_singleton_zero _)
          (euclideanHausdorffMeasure_singleton_zero _)))
  have hnotC : ∀ᵐ y ∂(μHE[1] : Measure R2).restrict RB, y ∉ C := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy ↦ by
      change ¬ y ∉ C at hy; exact not_not.mp hy)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hC_zero) zero_le)
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary, hnotC] with y hyRB hyC
  have hcl := closure_annularSector_subset hρ hα2
    (TauCeti.reducedBoundary_subset_frontier hyRB).1
  obtain ⟨hyS, hρy, hyR, h0y, hyα⟩ := hcl
  have hy_ne : y ≠ 0 := ne_zero_of_mem_sectorSlit hyS
  have hnot_in : y ∉ (Ω : Set R2) := fun hm ↦
    (TauCeti.reducedBoundary_subset_frontier hyRB).2 (by rwa [Ω.isOpen.interior_eq])
  by_cases hθ0 : sectorAngle α y = 0
  · have hy_pol : y = mkR2 ‖y‖ 0 := by
      have := eq_polar_of_sectorAngle (α := α) hy_ne
      simpa [hθ0] using this
    have hρ_lt : ρ < ‖y‖ := lt_of_le_of_ne hρy fun h ↦ hyC (Or.inl (by rwa [← h] at hy_pol))
    have hlt_R : ‖y‖ < R := lt_of_le_of_ne hyR fun h ↦ hyC (Or.inr (Or.inl (by rwa [h] at hy_pol)))
    obtain ⟨δ, hδ, hiff⟩ := near_lower_ray_iff (ρ := ρ) (R := R) (α := α) (r := ‖y‖)
      (lt_trans hρ hρ_lt) hα hα2
    let rU := min δ (min (‖y‖ - ρ) (R - ‖y‖))
    have hrU : 0 < rU := lt_min hδ (lt_min (sub_pos.mpr hρ_lt) (sub_pos.mpr hlt_R))
    let U : Opens R2 := ⟨Metric.ball y rU, Metric.isOpen_ball⟩
    let n₀ : R2 := EuclideanSpace.single 1 (-1)
    have hn₀ : ‖n₀‖ = 1 := by simp [n₀, PiLp.norm_single]
    have hae : (Ω : Set R2) =ᵐ[volume.restrict (U : Set R2)] {z : R2 | ⟪z, n₀⟫_ℝ < 0} := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
      have hdist : dist (euclid2ToProd z) (WithLp.toLp 2 (‖y‖, 0)) < δ := by
        have hp_eq : WithLp.toLp 2 (‖y‖, 0) = euclid2ToProd y := by
          apply (WithLp.equiv 2 (ℝ × ℝ)).injective
          change (‖y‖, (0 : ℝ)) = (y 0, y 1)
          conv_rhs => rw [hy_pol]
          apply Prod.ext <;> simp [mkR2_apply_zero, mkR2_apply_one]
        rw [hp_eq, euclid2ToProd.isometry.dist_eq]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
      have hmem := hiff (euclid2ToProd z) hdist
      have hρz : ρ < ‖z‖ := by
        have := norm_sub_norm_le y z
        rw [norm_sub_rev, ← dist_eq_norm] at this
        linarith [lt_of_lt_of_le (Metric.mem_ball.mp hz)
          ((min_le_right _ _).trans (min_le_left _ _))]
      have hzR : ‖z‖ < R := by
        have := norm_sub_norm_le z y
        rw [← dist_eq_norm] at this
        linarith [lt_of_lt_of_le (Metric.mem_ball.mp hz)
          ((min_le_right _ _).trans (min_le_right _ _))]
      have hiff_z : z ∈ (Ω : Set R2) ↔ 0 < z 1 := by
        have hnz : ‖WithLp.toLp 2 (z 0, z 1)‖ = ‖z‖ := euclid2ToProd.norm_map z
        rw [euclid2ToProd.injective.mem_set_image] at hmem
        simpa [hnz, hρz, hzR] using hmem
      have hinner_iff : ⟪z, n₀⟫_ℝ < 0 ↔ 0 < z 1 := by
        simp [n₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact hiff_z.trans hinner_iff.symm
    have hH_lfp := hhalf_lfp n₀ hn₀
    have hyH : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) {z : R2 | ⟪z, n₀⟫_ℝ < 0} := by
      have heq_rb := hΩ_lfp.reducedBoundary_inter_open_eq_of_ae_eq hH_lfp le_top hae
      have hmem : y ∈ RB ∩ U := ⟨hyRB, Metric.mem_ball_self hrU⟩
      rw [heq_rb] at hmem; exact hmem.1
    have hy_orth : ⟪y, n₀⟫_ℝ = 0 := by
      rw [hy_pol]
      simp [n₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mkR2_apply_one]
    have hνeq : ν y = n₀ :=
      (hΩ_lfp.outerNormal_eq_of_ae_eq_on_open hH_lfp le_top hae
        ⟨hyRB, Metric.mem_ball_self hrU⟩).trans
        (outerNormal_setOf_inner_lt_eq hn₀ 0 hyH hy_orth)
    change smoothBC radialCalibrationZ y (ν y) = 0
    rw [hνeq]
    exact smoothBC_radialCalibrationZ_radial hy_ne hn₀ hy_orth
  · by_cases hθα : sectorAngle α y = α
    · -- Upper radial ray: rotate via `bisectorRefl α` or directly compare to `{⟪z, n₁⟫ < 0}`
      have hy_pol : y = mkR2 (‖y‖ * Real.cos α) (‖y‖ * Real.sin α) := by
        have := eq_polar_of_sectorAngle (α := α) hy_ne
        simpa [hθα] using this
      have hρ_lt : ρ < ‖y‖ :=
        lt_of_le_of_ne hρy fun h ↦ hyC (Or.inr (Or.inr (Or.inl (by rwa [← h] at hy_pol))))
      have hlt_R : ‖y‖ < R :=
        lt_of_le_of_ne hyR fun h ↦ hyC (Or.inr (Or.inr (Or.inr (by rwa [h] at hy_pol))))
      let n₁ : R2 := mkR2 (-Real.sin α) (Real.cos α)
      have hn₁ : ‖n₁‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [n₁, mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
        nlinarith [Real.sin_sq_add_cos_sq α]
      have hinner_y : ⟪y, n₁⟫_ℝ = 0 := by
        rw [hy_pol]
        simp [n₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          mkR2_apply_zero, mkR2_apply_one]
        ring
      have hrefl_y : bisectorRefl α y = mkR2 ‖y‖ 0 := by
        conv_lhs => rw [hy_pol]
        exact bisectorRefl_apply_mkR2_polar α ‖y‖
      obtain ⟨δ, hδ, hiff⟩ := near_lower_ray_iff (ρ := ρ) (R := R) (α := α) (r := ‖y‖)
        (lt_trans hρ hρ_lt) hα hα2
      let rU := min δ (min (‖y‖ - ρ) (R - ‖y‖))
      have hrU : 0 < rU := lt_min hδ (lt_min (sub_pos.mpr hρ_lt) (sub_pos.mpr hlt_R))
      let U : Opens R2 := ⟨Metric.ball y rU, Metric.isOpen_ball⟩
      have hae : (Ω : Set R2) =ᵐ[volume.restrict (U : Set R2)] {z : R2 | ⟪z, n₁⟫_ℝ < 0} := by
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
        have hdist : dist (euclid2ToProd (bisectorRefl α z)) (WithLp.toLp 2 (‖y‖, 0)) < δ := by
          have hp_eq : WithLp.toLp 2 (‖y‖, 0) = euclid2ToProd (bisectorRefl α y) := by
            apply (WithLp.equiv 2 (ℝ × ℝ)).injective
            change (‖y‖, (0 : ℝ)) = ((bisectorRefl α y) 0, (bisectorRefl α y) 1)
            rw [hrefl_y]; simp [mkR2_apply_zero, mkR2_apply_one]
          rw [hp_eq, euclid2ToProd.isometry.dist_eq, (bisectorRefl α).isometry.dist_eq]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
        have hmem := hiff (euclid2ToProd (bisectorRefl α z)) hdist
        have hρz : ρ < ‖z‖ := by
          have := norm_sub_norm_le y z; rw [norm_sub_rev, ← dist_eq_norm] at this
          linarith [lt_of_lt_of_le (Metric.mem_ball.mp hz)
            ((min_le_right _ _).trans (min_le_left _ _))]
        have hzR : ‖z‖ < R := by
          have := norm_sub_norm_le z y; rw [← dist_eq_norm] at this
          linarith [lt_of_lt_of_le (Metric.mem_ball.mp hz)
            ((min_le_right _ _).trans (min_le_right _ _))]
        have hiff_z : z ∈ (Ω : Set R2) ↔ 0 < (bisectorRefl α z) 1 := by
          have hnz : ‖WithLp.toLp 2 ((bisectorRefl α z) 0, (bisectorRefl α z) 1)‖ = ‖z‖ := by
            rw [← (bisectorRefl α).norm_map z]; exact euclid2ToProd.norm_map (bisectorRefl α z)
          rw [← bisectorRefl_mem_annularSector_iff (ρ := ρ) (R := R) (α := α)]
          rw [euclid2ToProd.injective.mem_set_image] at hmem
          simpa [hnz, hρz, hzR] using hmem
        have hrefl_1 : (bisectorRefl α z) 1 = -⟪z, n₁⟫_ℝ := by
          rw [bisectorRefl_apply_one]
          simp [n₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          ring
        change z ∈ (Ω : Set R2) ↔ ⟪z, n₁⟫_ℝ < 0
        rw [hiff_z, hrefl_1]; constructor <;> intro h <;> linarith
      have hH_lfp := hhalf_lfp n₁ hn₁
      have hyH : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) {z : R2 | ⟪z, n₁⟫_ℝ < 0} := by
        have heq_rb := hΩ_lfp.reducedBoundary_inter_open_eq_of_ae_eq hH_lfp le_top hae
        have hmem : y ∈ RB ∩ U := ⟨hyRB, Metric.mem_ball_self hrU⟩
        rw [heq_rb] at hmem; exact hmem.1
      have hνeq : ν y = n₁ :=
        (hΩ_lfp.outerNormal_eq_of_ae_eq_on_open hH_lfp le_top hae
          ⟨hyRB, Metric.mem_ball_self hrU⟩).trans
          (outerNormal_setOf_inner_lt_eq hn₁ 0 hyH hinner_y)
      change smoothBC radialCalibrationZ y (ν y) = 0
      rw [hνeq]
      exact smoothBC_radialCalibrationZ_radial hy_ne hn₁ hinner_y
    · have hθ_ioo : 0 < sectorAngle α y ∧ sectorAngle α y < α :=
        ⟨lt_of_le_of_ne h0y (Ne.symm hθ0), lt_of_le_of_ne hyα hθα⟩
      have hrad_eq : ‖y‖ = ρ ∨ ‖y‖ = R := by
        by_contra hnot; push Not at hnot
        exact hnot_in (mem_annularSector_iff.mpr
          ⟨hyS, lt_of_le_of_ne hρy hnot.1.symm, lt_of_le_of_ne hyR hnot.2,
            hθ_ioo.1, hθ_ioo.2⟩)
      let cone : Set R2 := {z : R2 | z ∈ sectorSlit α ∧
        0 < sectorAngle α z ∧ sectorAngle α z < α}
      have hcone_open : IsOpen cone := isOpen_iff_mem_nhds.mpr fun z ⟨hzS, h0z, hzα⟩ ↦ by
        have hnhdS : sectorSlit α ∈ 𝓝 z := (isOpen_sectorSlit α).mem_nhds hzS
        have hca := (contDiffOn_sectorAngle α).continuousOn.continuousAt hnhdS
        filter_upwards [hnhdS, hca.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h0z, hzα⟩)]
          with w hwS hwA
        exact ⟨hwS, hwA.1, hwA.2⟩
      obtain ⟨δ, hδ, hball_c⟩ := Metric.isOpen_iff.mp hcone_open y ⟨hyS, hθ_ioo.1, hθ_ioo.2⟩
      rcases hrad_eq with hρ_eq | hR_eq
      · let rU := min δ (R - ρ)
        have hrU : 0 < rU := lt_min hδ (sub_pos.mpr hR)
        let U : Opens R2 := ⟨Metric.ball y rU, Metric.isOpen_ball⟩
        have hs_null : volume (Metric.sphere (0 : R2) ρ) = 0 :=
          MeasureTheory.Measure.addHaar_sphere volume 0 ρ
        have hae' : (Ω : Set R2) =ᵐ[volume.restrict (U : Set R2)]
            (Metric.ball (0 : R2) ρ)ᶜ := by
          filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
            ae_restrict_of_ae (show ∀ᵐ z : R2 ∂volume, z ∉ Metric.sphere (0 : R2) ρ by
              rw [ae_iff]
              exact measure_mono_null (fun z hz ↦ not_not.mp hz) hs_null)] with z hz hns
          have hz_c := hball_c (Metric.mem_ball.mpr
            (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)))
          have hzR : ‖z‖ < R := by
            have := norm_sub_norm_le z y; rw [← dist_eq_norm, hρ_eq] at this
            linarith [lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)]
          have hne_ρ : ‖z‖ ≠ ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hns
          change z ∈ (annularSector ρ R α : Set R2) ↔ z ∈ (Metric.ball (0 : R2) ρ)ᶜ
          rw [mem_annularSector_iff, Set.mem_compl_iff, Metric.mem_ball,
            dist_zero_right, not_lt]
          constructor
          · intro h; exact h.2.1.le
          · intro h; exact ⟨hz_c.1, lt_of_le_of_ne h hne_ρ.symm, hzR, hz_c.2.1, hz_c.2.2⟩
        have hBc_lfp : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn
            volume (⊤ : Opens R2) (Metric.ball (0 : R2) ρ)ᶜ := (hball_lfp ρ hρ).compl
        have hyB : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2)
            (Metric.ball (0 : R2) ρ)ᶜ := by
          have heq_rb := hΩ_lfp.reducedBoundary_inter_open_eq_of_ae_eq hBc_lfp le_top hae'
          have hmem : y ∈ RB ∩ U := ⟨hyRB, Metric.mem_ball_self hrU⟩
          rw [heq_rb] at hmem; exact hmem.1
        have hν_eq := hΩ_lfp.outerNormal_eq_of_ae_eq_on_open hBc_lfp le_top hae'
          ⟨hyRB, Metric.mem_ball_self hrU⟩
        rw [hν_eq]
        exact smoothBC_radialCalibrationZ_arc hy_ne
          (outerNormal_parallel_of_radial hy_ne (fun e ↦ by ext z; simp) hyB)
      · let rU := min δ (R - ρ)
        have hrU : 0 < rU := lt_min hδ (sub_pos.mpr hR)
        let U : Opens R2 := ⟨Metric.ball y rU, Metric.isOpen_ball⟩
        have hae : (Ω : Set R2) =ᵐ[volume.restrict (U : Set R2)] Metric.ball (0 : R2) R := by
          filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
          have hz_c := hball_c (Metric.mem_ball.mpr
            (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)))
          have hρz : ρ < ‖z‖ := by
            have := norm_sub_norm_le y z; rw [norm_sub_rev, ← dist_eq_norm, hR_eq] at this
            linarith [lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)]
          change z ∈ (annularSector ρ R α : Set R2) ↔ z ∈ Metric.ball (0 : R2) R
          rw [mem_annularSector_iff, Metric.mem_ball, dist_zero_right]
          exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨hz_c.1, hρz, h, hz_c.2.1, hz_c.2.2⟩⟩
        have hB_lfp := hball_lfp R (lt_trans hρ hR)
        have hyB : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2)
            (Metric.ball (0 : R2) R) := by
          have heq_rb := hΩ_lfp.reducedBoundary_inter_open_eq_of_ae_eq hB_lfp le_top hae
          have hmem : y ∈ RB ∩ U := ⟨hyRB, Metric.mem_ball_self hrU⟩
          rw [heq_rb] at hmem; exact hmem.1
        have hν_eq := hΩ_lfp.outerNormal_eq_of_ae_eq_on_open hB_lfp le_top hae
          ⟨hyRB, Metric.mem_ball_self hrU⟩
        rw [hν_eq]
        exact smoothBC_radialCalibrationZ_arc hy_ne
          (outerNormal_parallel_of_radial hy_ne (fun e ↦ by ext z; simp) hyB)

/-! ### 3. Exact Polar Integral and Proposition 6.1 -/

private lemma setIntegral_annularSector_inv_sq {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hα : 0 < α) (hα2 : α < 2 * π) :
    ∫ x in (annularSector ρ R α : Set R2), (1 / (x 0 ^ 2 + x 1 ^ 2)) =
      α * Real.log (R / ρ) := by
  let Ωr : Set R2 := (rotR2 (-α / 2)) '' (annularSector ρ R α : Set R2)
  have hrot_eq : ∫ x in (annularSector ρ R α : Set R2), (1 / (x 0 ^ 2 + x 1 ^ 2)) =
      ∫ y in Ωr, (1 / (y 0 ^ 2 + y 1 ^ 2)) := by
    have hmp := (rotR2 (-α / 2)).symm.measurePreserving
    have hpre : (rotR2 (-α / 2)).symm ⁻¹' (annularSector ρ R α : Set R2) = Ωr := by
      ext y; constructor
      · intro hy; exact ⟨(rotR2 (-α / 2)).symm y, hy, by
          exact (rotR2 (-α / 2)).apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [← hpre, ← hmp.setIntegral_preimage_emb
      (rotR2 (-α / 2)).symm.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun ?_ fun y _ ↦ ?_
    · exact ((annularSector ρ R α).isOpen.preimage (rotR2 (-α / 2)).symm.continuous).measurableSet
    · have hns := (rotR2 (-α / 2)).symm.norm_map y
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hns
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      rw [hsq]
  rw [hrot_eq]
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (euclid2ToProd.toHomeomorph.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph)
      |>.toMeasurableEquiv
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp ℝ ℝ).comp euclid2ToProd.measurePreserving
  let T' : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    (⟨p.1, p.2⟩ : ℂ) ∈ Complex.slitPlane ∧
    ρ ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
    -α / 2 < Complex.arg ⟨p.1, p.2⟩ ∧ Complex.arg ⟨p.1, p.2⟩ < α / 2}
  have hpre : e ⁻¹' T' = Ωr := by
    have hr2c : ∀ w : R2, r2ToComplex w = ⟨w 0, w 1⟩ := fun w ↦ by
      apply Complex.ext <;> simp [r2ToComplex_re, r2ToComplex_im]
    have he_eq : ∀ w : R2, e w = (w 0, w 1) := fun _ ↦ rfl
    ext y
    constructor
    · intro hy
      refine ⟨(rotR2 (-α / 2)).symm y, ?_, (rotR2 (-α / 2)).apply_symm_apply y⟩
      have hny : ‖(rotR2 (-α / 2)).symm y‖ = ‖y‖ := (rotR2 (-α / 2)).symm.norm_map y
      have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hrot_y : rotR2 (-α / 2) ((rotR2 (-α / 2)).symm y) = y :=
        (rotR2 (-α / 2)).apply_symm_apply y
      have hy' : (⟨y 0, y 1⟩ : ℂ) ∈ Complex.slitPlane ∧
          ρ ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 < R ^ 2 ∧
          -α / 2 < Complex.arg ⟨y 0, y 1⟩ ∧ Complex.arg ⟨y 0, y 1⟩ < α / 2 := by
        simpa only [Set.mem_preimage, he_eq, T', Set.mem_ofPred_eq] using hy
      refine mem_annularSector_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [mem_sectorSlit_iff, hrot_y, hr2c]; exact hy'.1
      · rw [hny, ← sq_lt_sq₀ hρ.le (norm_nonneg _), hsq]; exact hy'.2.1
      · rw [hny, ← sq_lt_sq₀ (norm_nonneg _) (lt_trans hρ hR).le, hsq]; exact hy'.2.2.1
      · rw [sectorAngle_def, hrot_y, hr2c]; linarith [hy'.2.2.2.1]
      · rw [sectorAngle_def, hrot_y, hr2c]; linarith [hy'.2.2.2.2]
    · rintro ⟨x, hx, rfl⟩
      have hx' := mem_annularSector_iff.mp hx
      have hsq : ‖rotR2 (-α / 2) x‖ ^ 2 = ‖x‖ ^ 2 := by rw [(rotR2 (-α / 2)).norm_map]
      have hns : ‖rotR2 (-α / 2) x‖ ^ 2 =
          (rotR2 (-α / 2) x) 0 ^ 2 + (rotR2 (-α / 2) x) 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      change e (rotR2 (-α / 2) x) ∈ T'
      rw [he_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [← hr2c]; exact mem_sectorSlit_iff.mp hx'.1
      · rw [← hns, hsq]; exact (sq_lt_sq₀ hρ.le (norm_nonneg _)).mpr hx'.2.1
      · rw [← hns, hsq]
        exact (sq_lt_sq₀ (norm_nonneg _) (lt_trans hρ hR).le).mpr hx'.2.2.1
      · rw [← hr2c]
        have h1 : Complex.arg (r2ToComplex (rotR2 (-α / 2) x)) = sectorAngle α x - α / 2 := by
          rw [sectorAngle_def]; ring
        linarith [hx'.2.2.2.1]
      · rw [← hr2c]
        have h1 : Complex.arg (r2ToComplex (rotR2 (-α / 2) x)) = sectorAngle α x - α / 2 := by
          rw [sectorAngle_def]; ring
        linarith [hx'.2.2.2.2]
  have hT'_meas : MeasurableSet T' := by
    have hΩr_open : IsOpen Ωr :=
      (rotR2 (-α / 2)).toHomeomorph.isOpenMap _ (annularSector ρ R α).isOpen
    rw [← hpre] at hΩr_open
    have : IsOpen T' := by
      have he_eq : T' = e.symm ⁻¹' Ωr := by ext p; simp [← hpre]
      rw [he_eq]
      exact (rotR2 (-α / 2)).toHomeomorph.isOpenMap _ (annularSector ρ R α).isOpen
        |>.preimage (euclid2ToProd.symm.continuous.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous)
    exact this.measurableSet
  have hrew : ∫ y in Ωr, (1 / (y 0 ^ 2 + y 1 ^ 2)) =
      ∫ p in T', (1 / (p.1 ^ 2 + p.2 ^ 2)) ∂(volume.prod volume) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]; rfl
  rw [hrew, ← integral_indicator hT'_meas, ← Measure.volume_eq_prod]
  rw [← integral_comp_polarCoord_symm]
  have hsimp : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • T'.indicator (fun q : ℝ × ℝ ↦ 1 / (q.1 ^ 2 + q.2 ^ 2)) (polarCoord.symm p) =
      (Ioo ρ R ×ˢ Ioo (-α / 2) (α / 2)).indicator (fun p : ℝ × ℝ ↦ 1 / p.1) p := fun p hp ↦ by
    have hr_pos : 0 < p.1 := hp.1
    have hθ_ioo : p.2 ∈ Ioo (-π) π := hp.2
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp [polarCoord_symm_apply]; nlinarith [Real.sin_sq_add_cos_sq p.2]
    have hz_eq : (⟨(polarCoord.symm p).1, (polarCoord.symm p).2⟩ : ℂ) =
        (p.1 : ℂ) * (Complex.cos (p.2 : ℂ) + Complex.sin (p.2 : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
      simp only [polarCoord_symm_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_add, zero_mul, sub_zero, and_self]
    have harg : Complex.arg ⟨(polarCoord.symm p).1, (polarCoord.symm p).2⟩ = p.2 := by
      rw [hz_eq, Complex.arg_real_mul _ hr_pos, Complex.arg_cos_add_sin_mul_I]
      exact ⟨hθ_ioo.1, hθ_ioo.2.le⟩
    have hslit : (⟨(polarCoord.symm p).1, (polarCoord.symm p).2⟩ : ℂ) ∈ Complex.slitPlane := by
      rw [hz_eq, Complex.mem_slitPlane_iff]
      by_cases h0 : p.2 = 0
      · left; simp [h0, hr_pos]
      · right
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul]
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact mul_ne_zero hr_pos.ne' (Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ_ioo.1).ne
        · exact mul_ne_zero hr_pos.ne' (Real.sin_pos_of_pos_of_lt_pi hgt hθ_ioo.2).ne'
    have hmem_iff : polarCoord.symm p ∈ T' ↔ p ∈ Ioo ρ R ×ˢ Ioo (-α / 2) (α / 2) := by
      simp only [T', Set.mem_ofPred_eq, hslit, true_and, hsq, harg, Set.mem_prod, mem_Ioo]
      rw [sq_lt_sq₀ hρ.le hr_pos.le, sq_lt_sq₀ hr_pos.le (lt_trans hρ hR).le, and_assoc]
    by_cases hm : p ∈ Ioo ρ R ×ˢ Ioo (-α / 2) (α / 2)
    · rw [indicator_of_mem (hmem_iff.mpr hm), indicator_of_mem hm, hsq, smul_eq_mul]
      field_simp
    · rw [indicator_of_notMem (mt hmem_iff.mp hm), indicator_of_notMem hm, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hsimp,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_self_of_subset_right (fun p hp ↦ by
      exact ⟨lt_trans hρ hp.1.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint : Integrable (fun p : ℝ × ℝ ↦ 1 / p.1)
      ((volume.restrict (Ioo ρ R)).prod (volume.restrict (Ioo (-α / 2) (α / 2)))) := by
    rw [Measure.prod_restrict]
    exact ((continuousOn_const.div continuous_fst.continuousOn fun p hp ↦
        (lt_of_lt_of_le hρ hp.1.1).ne' :
      ContinuousOn (fun p : ℝ × ℝ ↦ 1 / p.1) (Icc ρ R ×ˢ Icc (-α / 2) (α / 2)))
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_prod _ hint]
  simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    show α / 2 - -α / 2 = α by ring, smul_eq_mul, integral_const_mul]
  rw [ENNReal.toReal_ofReal hα.le, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  have hlog : ∫ r in ρ..R, (1 / r) = Real.log (R / ρ) := by
    simpa [one_div] using integral_inv_of_pos hρ (lt_trans hρ hR)
  rw [hlog, mul_comm]

/-- **Proposition 6.1 (`prop:radial_sector_minimum`)**: on any annular sector
`Ω = {r e(θ) : ρ < r < R, 0 < θ < α}` (`0 < ρ < R`, `0 < α < 2π`) and any `κ ∈ ℝ`, the radial-flow
stream function `ψ_* = κ θ` satisfies `TD²ψ_* = (2κ / r²) Z`, attains both the unrelaxed minimum
over `𝒜` and the relaxed minimum over `ℬ`, and yields the exact minimum collision energy
`(2 |κ| α / π) log (R / ρ)` (specializing to `|κ| log (R / ρ)` when `α = π / 2`). -/
theorem proposition_6_1_radial_sector {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hα : 0 < α) (hα2 : α < 2 * π) (κ : ℝ) :
    let Ω := annularSector ρ R α
    let hΩ := admissibleDomain_annularSector hρ hR hα hα2
    let hsub : closure (Ω : Set R2) ⊆ sectorSlit α :=
      fun _ h ↦ (closure_annularSector_subset hρ hα2 h).1
    let ψs := smoothToW1p hΩ.isBounded (isOpen_sectorSlit α) hsub (radialStream κ α)
      (contDiffOn_radialStream κ α)
    let gs := (memLp_td2Classical_of_contDiffOn hΩ.isBounded (isOpen_sectorSlit α) hsub
      (contDiffOn_radialStream κ α)).toLp (td2Classical (radialStream κ α))
    ψs ∈ AdmissibleA Ω ψs ∧
    HasDistTD2L1 Ω ψs gs ∧
    denseEnergyL1 Ω gs = (2 * |κ| * α / π) * Real.log (R / ρ) ∧
    relaxedEnergy Ω ψs = (2 * |κ| * α / π) * Real.log (R / ρ) ∧
    (∀ ψ ∈ AdmissibleB Ω ψs, (2 * |κ| * α / π) * Real.log (R / ρ) ≤ relaxedEnergy Ω ψ) ∧
    (∀ ψ ∈ AdmissibleA Ω ψs, ∀ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω ψ g → (2 * |κ| * α / π) * Real.log (R / ρ) ≤ denseEnergyL1 Ω g) ∧
    (α = π / 2 → denseEnergyL1 Ω gs = |κ| * Real.log (R / ρ)) := by
  intro Ω hΩ hsub ψs gs
  let sgn : ℝ := if 0 ≤ κ then 1 else -1
  let Z : R2 → R2 := fun x ↦ sgn • radialCalibrationZ x
  have hsgn_abs : |sgn| = 1 := by by_cases h : 0 ≤ κ <;> simp [sgn, h]
  have hsgn_mul : sgn * κ = |κ| := by
    by_cases h : 0 ≤ κ
    · simp [sgn, h, abs_of_nonneg h]
    · simp [sgn, h, abs_of_neg (not_le.mp h)]
  have hcl_ne0 : closure (Ω : Set R2) ⊆ ({0}ᶜ : Set R2) :=
    fun x hx ↦ ne_zero_of_mem_sectorSlit (hsub hx)
  have hZ_cd : ContDiffOn ℝ 2 Z ({0}ᶜ : Set R2) := by
    have hcd : ContDiffOn ℝ 2 radialCalibrationZ ({0}ᶜ : Set R2) :=
      contDiffOn_radialCalibrationZ.of_le (WithTop.coe_le_coe.mpr le_top)
    exact hcd.const_smul sgn
  have hZ_bd : ∀ x ∈ closure (Ω : Set R2), ‖Z x‖ ≤ 1 := fun x hx ↦ by
    simp only [Z, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul,
      norm_radialCalibrationZ (hcl_ne0 hx)]
    exact le_rfl
  have hZ_pde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_zero_of_mem_sectorSlit (mem_annularSector_iff.mp hx).1
    have hsm : ∀ (i j : Fin 2) (k : Fin 2),
        partialDeriv2 i j (fun p ↦ sgn * radialCalibrationZ p k) x =
          sgn * partialDeriv2 i j (fun p ↦ radialCalibrationZ p k) x := fun i j k ↦ by
      have h1 : partialDeriv j (fun p ↦ sgn * radialCalibrationZ p k) =ᶠ[𝓝 x]
          fun y ↦ sgn * partialDeriv j (fun p ↦ radialCalibrationZ p k) y := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
        have hd := ((contDiffOn_radialCalibrationZ.contDiffAt
          (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num))
        have hdk : DifferentiableAt ℝ (fun p ↦ radialCalibrationZ p k) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp y hd
        simp [partialDeriv, (hdk.hasFDerivAt.const_mul sgn).fderiv]
      have hd2 : DifferentiableAt ℝ (partialDeriv j (fun p ↦ radialCalibrationZ p k)) x :=
        ((contDiffOn_partialDeriv isOpen_compl_singleton
          ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
            (contDiffOn_radialCalibrationZ.of_le (by norm_num))) j).contDiffAt
          (isOpen_compl_singleton.mem_nhds hx0)).differentiableAt one_ne_zero
      change fderiv ℝ (partialDeriv j (fun p ↦ sgn * radialCalibrationZ p k)) x _ = _
      rw [h1.fderiv_eq, (hd2.hasFDerivAt.const_mul sgn).fderiv]
      simp [partialDeriv2]
    have heq : smoothELOp Z x = sgn * smoothELOp radialCalibrationZ x := by
      simp only [smoothELOp, Z, PiLp.smul_apply, smul_eq_mul, hsm]; ring
    rw [heq, smoothELOp_radialCalibrationZ hx0, mul_zero]
  have hZ_bc : ∀ᵐ y ∂(μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)),
      smoothBC Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y) = 0 := by
    filter_upwards [smoothBC_radialCalibrationZ_annularSector_ae hρ hR hα hα2] with y hy
    have heq : smoothBC Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y) =
        sgn * smoothBC radialCalibrationZ y
          (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y) := by
      simp only [smoothBC, Z, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq, hy, mul_zero]
  have hgs : HasDistTD2L1 Ω ψs gs :=
    hasDistTD2L1_smoothToW1p hΩ.isBounded (isOpen_sectorSlit α) hsub (radialStream κ α)
      (contDiffOn_radialStream κ α)
  have hψsA : ψs ∈ AdmissibleA Ω ψs := mem_admissibleA_iff.mpr ⟨⟨gs, hgs⟩, by simp⟩
  have hnorm_td2 : ∀ x ∈ (Ω : Set R2),
      ‖td2Classical (radialStream κ α) x‖ = 2 * |κ| * (1 / (x 0 ^ 2 + x 1 ^ 2)) := fun x hx ↦ by
    have hxS := (mem_annularSector_iff.mp hx).1
    have hx0 : x ≠ 0 := ne_zero_of_mem_sectorSlit hxS
    rw [td2Classical_radialStream κ α hxS, norm_smul, Real.norm_eq_abs,
      norm_radialCalibrationZ hx0, mul_one, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (r2_sq_pos hx0)]
    ring
  have hE : denseEnergyL1 Ω gs = (2 * |κ| * α / π) * Real.log (R / ρ) := by
    rw [denseEnergyL1_def]
    have hi : ∫ x in (Ω : Set R2), ‖gs x‖ =
        (2 * |κ|) * ∫ x in (Ω : Set R2), (1 / (x 0 ^ 2 + x 1 ^ 2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_td2Classical_of_contDiffOn hΩ.isBounded (isOpen_sectorSlit α) hsub
        (contDiffOn_radialStream κ α)).coeFn_toLp,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, hnorm_td2 x hxΩ]
    rw [hi, setIntegral_annularSector_inv_sq hρ hR hα hα2]; ring
  have hcs : vectorMeasurePairing Ω Z (td2Measure Ω ψs) =
      ((td2Measure Ω ψs).variation Set.univ).toReal := by
    rw [td2Measure_eq (hasDistTD2Measure_of_hasDistTD2L1 hgs),
      vectorMeasurePairing_l1ToVectorMeasure hgs
        ((hZ_cd.continuousOn.mono hcl_ne0).mono subset_closure)
        (fun x hx ↦ hZ_bd x (subset_closure hx))]
    have hvar_eq : ((l1ToVectorMeasure Ω gs).variation Set.univ).toReal =
        ∫ x in (Ω : Set R2), ‖gs x‖ := by
      have := relaxedEnergy_eq_denseEnergyL1 hgs
      rw [relaxedEnergy_def, denseEnergyL1_def,
        td2Measure_eq (hasDistTD2Measure_of_hasDistTD2L1 hgs)] at this
      exact mul_left_cancel₀ (by positivity : (1 / π : ℝ) ≠ 0) this
    rw [hvar_eq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_td2Classical_of_contDiffOn hΩ.isBounded (isOpen_sectorSlit α) hsub
      (contDiffOn_radialStream κ α)).coeFn_toLp,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    have hxS := (mem_annularSector_iff.mp hxΩ).1
    have hx0 : x ≠ 0 := ne_zero_of_mem_sectorSlit hxS
    rw [hx, hnorm_td2 x hxΩ, td2Classical_radialStream κ α hxS]
    simp only [Z, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_radialCalibrationZ hx0, one_pow, mul_one]
    have hsq := congrArg (· * (1 / (x 0 ^ 2 + x 1 ^ 2))) hsgn_mul
    ring_nf at hsq ⊢
    rw [hsgn_mul]; ring
  have hopt := (proposition_5_8_smooth_optimality hΩ isOpen_compl_singleton hcl_ne0
    hZ_cd hZ_bd hZ_pde hZ_bc).2 ψs ψs (admissibleA_subset_admissibleB hψsA) hcs
  refine ⟨hψsA, hgs, hE, (relaxedEnergy_eq_denseEnergyL1 hgs).trans hE,
    fun ψ hψ ↦ by rw [← hE, ← relaxedEnergy_eq_denseEnergyL1 hgs]; exact hopt.1 ψ hψ,
    fun ψ hψ g hg ↦ by rw [← hE]; exact hopt.2 gs hgs ψ hψ g hg,
    fun hαeq ↦ by rw [hE, hαeq]; have hπ : π ≠ 0 := Real.pi_ne_zero; field_simp⟩

end Papers.arxiv_2611_07837
