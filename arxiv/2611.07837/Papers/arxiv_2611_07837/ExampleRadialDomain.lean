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

public import Papers.arxiv_2611_07837.ExampleSquareDisk

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Papers.arxiv_2611_07837.PlanarLipschitzBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Planar
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Section 6.1 (Part 1): Annular Sector Domain Admissibility

Defines the annular sector
`annularSector ρ R α = {r (cos θ, sin θ) : ρ < r < R, 0 < θ < α}` (`0 < ρ < R`, `0 < α < 2π`)
together with its smooth rotated angle branch `sectorAngle α` on the slit-plane neighborhood
`sectorSlit α`, and proves that `annularSector ρ R α` satisfies Standing Assumption 2
(`AdmissibleDomain`: nonempty, bounded, connected, simply connected, and Lipschitz with constant
`2` for all `0 < α < 2π`, including non-convex sectors `α ≥ π`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Planar Rotations, Angle Branch, and Annular Sector Definition -/

/-- Counterclockwise rotation by angle `θ` on `ℝ²`. -/
def rotR2 (θ : ℝ) : R2 ≃ₗᵢ[ℝ] R2 where
  toFun x := mkR2 (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1)
  invFun x := mkR2 (Real.cos θ * x 0 + Real.sin θ * x 1) (-Real.sin θ * x 0 + Real.cos θ * x 1)
  left_inv x := by
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [mkR2_apply_zero, mkR2_apply_one]
      linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    · simp only [mkR2_apply_zero, mkR2_apply_one]
      linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  right_inv x := by
    ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [mkR2_apply_zero, mkR2_apply_one]
      linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    · simp only [mkR2_apply_zero, mkR2_apply_one]
      linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  map_add' x y := by ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one] <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkR2_apply_zero,
      mkR2_apply_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ]

@[simp]
theorem rotR2_apply_zero (θ : ℝ) (x : R2) :
    rotR2 θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  change (mkR2 (Real.cos θ * x 0 - Real.sin θ * x 1) _) 0 = _
  simp [mkR2_apply_zero]

@[simp]
theorem rotR2_apply_one (θ : ℝ) (x : R2) :
    rotR2 θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  change (mkR2 _ (Real.sin θ * x 0 + Real.cos θ * x 1)) 1 = _
  simp [mkR2_apply_one]

@[simp]
theorem rotR2_symm_apply (θ : ℝ) (x : R2) : (rotR2 θ).symm x = rotR2 (-θ) x := by
  apply (rotR2 θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simp only [rotR2_apply_zero, rotR2_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination -x 0 * Real.sin_sq_add_cos_sq θ
  · simp only [rotR2_apply_zero, rotR2_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination -x 1 * Real.sin_sq_add_cos_sq θ

/-- Map `ℝ²` to `ℂ` via `(x₀, x₁) ↦ x₀ + i x₁`. -/
def r2ToComplex (x : R2) : ℂ := ⟨x 0, x 1⟩

@[simp]
theorem r2ToComplex_re (x : R2) : (r2ToComplex x).re = x 0 := by simp [r2ToComplex]

@[simp]
theorem r2ToComplex_im (x : R2) : (r2ToComplex x).im = x 1 := by simp [r2ToComplex]

theorem r2ToComplex_norm (x : R2) : ‖r2ToComplex x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq]

theorem r2ToComplex_rotR2 (θ : ℝ) (x : R2) :
    r2ToComplex (rotR2 θ x) = Complex.exp (θ * Complex.I) * r2ToComplex x := by
  apply Complex.ext
  · simp [r2ToComplex, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  · simp [r2ToComplex, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    ring

theorem contDiff_r2ToComplex : ContDiff ℝ (⊤ : ℕ∞) r2ToComplex := by
  have heq : r2ToComplex = fun x : R2 ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [r2ToComplex]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul
      contDiff_const)

/-- The rotated slit plane `{x ∈ ℝ² : e^{-i α/2} x ∈ ℂ \ (-∞, 0]}`. -/
@[expose]
def sectorSlit (α : ℝ) : Set R2 :=
  {x : R2 | r2ToComplex (rotR2 (-α / 2) x) ∈ Complex.slitPlane}

theorem mem_sectorSlit_iff {α : ℝ} {x : R2} :
    x ∈ sectorSlit α ↔ r2ToComplex (rotR2 (-α / 2) x) ∈ Complex.slitPlane := Iff.rfl

theorem isOpen_sectorSlit (α : ℝ) : IsOpen (sectorSlit α) :=
  Complex.isOpen_slitPlane.preimage
    (contDiff_r2ToComplex.continuous.comp (rotR2 (-α / 2)).continuous)

theorem ne_zero_of_mem_sectorSlit {α : ℝ} {x : R2} (hx : x ∈ sectorSlit α) : x ≠ 0 := by
  intro h0; subst h0
  change r2ToComplex (rotR2 (-α / 2) 0) ∈ Complex.slitPlane at hx
  rw [map_zero, show r2ToComplex 0 = 0 by apply Complex.ext <;> simp] at hx
  exact Complex.zero_notMem_slitPlane hx

/-- Smooth angle branch on `sectorSlit α` taking values in `(α/2 - π, α/2 + π)` and mapping the
sector rays `θ = 0` and `θ = α` to `0` and `α` respectively. -/
@[expose]
def sectorAngle (α : ℝ) (x : R2) : ℝ :=
  Complex.arg (r2ToComplex (rotR2 (-α / 2) x)) + α / 2

theorem sectorAngle_def (α : ℝ) (x : R2) :
    sectorAngle α x = Complex.arg (r2ToComplex (rotR2 (-α / 2) x)) + α / 2 := rfl

theorem contDiffOn_sectorAngle (α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectorAngle α) (sectorSlit α) := fun x hx ↦
  (((Complex.contDiffAt_arg hx).comp x
    ((contDiff_r2ToComplex.comp (rotR2 (-α / 2)).toContinuousLinearEquiv.contDiff).contDiffAt)).add
    contDiffAt_const).contDiffWithinAt

theorem sectorAngle_polar {α r θ : ℝ} (hr : 0 < r) (hθ1 : -π < θ - α / 2)
    (hθ2 : θ - α / 2 < π) :
    let x := mkR2 (r * Real.cos θ) (r * Real.sin θ)
    x ∈ sectorSlit α ∧ ‖x‖ = r ∧ sectorAngle α x = θ := by
  intro x
  have hrot : r2ToComplex (rotR2 (-α / 2) x) =
      (r : ℂ) * Complex.exp ((θ - α / 2 : ℝ) * Complex.I) := by
    rw [r2ToComplex_rotR2]
    have hxC : r2ToComplex x = (r : ℂ) * Complex.exp ((θ : ℝ) * Complex.I) := by
      apply Complex.ext <;>
        simp [r2ToComplex_re, r2ToComplex_im, x, Complex.exp_mul_I, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [hxC, show (r : ℂ) * Complex.exp ((θ - α / 2 : ℝ) * Complex.I) =
      (r : ℂ) * (Complex.exp (((-α / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) by
      rw [← Complex.exp_add]; congr 2; push_cast; ring]
    ring
  have hexp_slit : Complex.exp ((θ - α / 2 : ℝ) * Complex.I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h0 : θ - α / 2 = 0
    · left; simp [h0]
    · right
      simp only [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re,
        mul_zero, add_zero, zero_add]
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ1).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt hθ2).ne'
  have hslit : x ∈ sectorSlit α := by
    change r2ToComplex (rotR2 (-α / 2) x) ∈ Complex.slitPlane
    rw [hrot, Complex.mem_slitPlane_iff]
    rw [Complex.mem_slitPlane_iff] at hexp_slit
    rcases hexp_slit with hre | him
    · left; simpa [Complex.mul_re] using mul_pos hr hre
    · right; simpa [Complex.mul_im] using mul_ne_zero hr.ne' him
  have hnorm : ‖x‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x, mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hang : sectorAngle α x = θ := by
    dsimp only [sectorAngle]
    rw [hrot, Complex.arg_real_mul _ hr, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
    · ring
    · exact ⟨hθ1, hθ2.le⟩
  exact ⟨hslit, hnorm, hang⟩

theorem eq_polar_of_sectorAngle {α : ℝ} {x : R2} (hx : x ≠ 0) :
    x = mkR2 (‖x‖ * Real.cos (sectorAngle α x)) (‖x‖ * Real.sin (sectorAngle α x)) := by
  have hrot_ne : r2ToComplex (rotR2 (-α / 2) x) ≠ 0 := by
    intro h0
    have : ‖x‖ = 0 := by
      have := congrArg norm h0
      rw [r2ToComplex_norm, (rotR2 (-α / 2)).norm_map, norm_zero] at this
      exact this
    exact hx (norm_eq_zero.mp this)
  have hpolar := Complex.norm_mul_exp_arg_mul_I (r2ToComplex (rotR2 (-α / 2) x))
  have hback : r2ToComplex x =
      (‖x‖ : ℂ) * Complex.exp ((sectorAngle α x : ℝ) * Complex.I) := by
    have hmul : Complex.exp ((α / 2 : ℝ) * Complex.I) * r2ToComplex (rotR2 (-α / 2) x) =
        r2ToComplex x := by
      rw [r2ToComplex_rotR2, ← mul_assoc, ← Complex.exp_add]
      have h0 : ((α / 2 : ℝ) : ℂ) * Complex.I + ((-α / 2 : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [← hmul, ← hpolar, r2ToComplex_norm, (rotR2 (-α / 2)).norm_map]
    dsimp only [sectorAngle]
    rw [show ((Complex.arg (r2ToComplex (rotR2 (-α / 2) x)) + α / 2 : ℝ) : ℂ) * Complex.I =
        ((α / 2 : ℝ) : ℂ) * Complex.I +
          (Complex.arg (r2ToComplex (rotR2 (-α / 2) x)) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  ext i; fin_cases i
  · have := congrArg Complex.re hback
    simpa [r2ToComplex_re, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im] using this
  · have := congrArg Complex.im hback
    simpa [r2ToComplex_im, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im] using this

/-- The open annular sector `{r (cos θ, sin θ) : ρ < r < R, 0 < θ < α}` in `ℝ²`. -/
def annularSector (ρ R α : ℝ) : Opens R2 :=
  ⟨{x : R2 | x ∈ sectorSlit α ∧ ρ < ‖x‖ ∧ ‖x‖ < R ∧
      0 < sectorAngle α x ∧ sectorAngle α x < α}, by
    have hslit := isOpen_sectorSlit α
    have hcont_ang := (contDiffOn_sectorAngle α).continuousOn
    exact isOpen_iff_mem_nhds.mpr fun x ⟨hxS, hρx, hxR, h0x, hxα⟩ ↦ by
      have hnhdS : sectorSlit α ∈ 𝓝 x := hslit.mem_nhds hxS
      have hnhdN : {y : R2 | ρ < ‖y‖ ∧ ‖y‖ < R} ∈ 𝓝 x :=
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hρx, hxR⟩
      have hca : ContinuousAt (sectorAngle α) x := hcont_ang.continuousAt hnhdS
      have hnhdA : {y : R2 | 0 < sectorAngle α y ∧ sectorAngle α y < α} ∈ 𝓝 x :=
        hca.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h0x, hxα⟩)
      filter_upwards [hnhdS, hnhdN, hnhdA] with y hyS hyN hyA
      exact ⟨hyS, hyN.1, hyN.2, hyA.1, hyA.2⟩⟩

theorem mem_annularSector_iff {ρ R α : ℝ} {x : R2} :
    x ∈ (annularSector ρ R α : Set R2) ↔
      x ∈ sectorSlit α ∧ ρ < ‖x‖ ∧ ‖x‖ < R ∧
      0 < sectorAngle α x ∧ sectorAngle α x < α := Iff.rfl

theorem closure_annularSector_subset {ρ R α : ℝ} (hρ : 0 < ρ) (hα2 : α < 2 * π) :
    closure (annularSector ρ R α : Set R2) ⊆
      {x : R2 | x ∈ sectorSlit α ∧ ρ ≤ ‖x‖ ∧ ‖x‖ ≤ R ∧
        0 ≤ sectorAngle α x ∧ sectorAngle α x ≤ α} := by
  let K : Set R2 := (fun p : ℝ × ℝ ↦ mkR2 (p.1 * Real.cos p.2) (p.1 * Real.sin p.2)) ''
    (Icc ρ R ×ˢ Icc 0 α)
  have hK_cpt : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by
      have hc : Continuous (fun p : ℝ × ℝ ↦
          (p.1 * Real.cos p.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (p.1 * Real.sin p.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
        ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul continuous_const).add
          ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
      refine hc.congr fun p ↦ ?_
      ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one])
  have hsubK : (annularSector ρ R α : Set R2) ⊆ K := fun x hx ↦ by
    obtain ⟨hxS, hρx, hxR, h0x, hxα⟩ := hx
    exact ⟨(‖x‖, sectorAngle α x), ⟨⟨hρx.le, hxR.le⟩, ⟨h0x.le, hxα.le⟩⟩,
      (eq_polar_of_sectorAngle (ne_zero_of_mem_sectorSlit hxS)).symm⟩
  refine (closure_minimal hsubK hK_cpt.isClosed).trans ?_
  rintro x ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
  have hpol := sectorAngle_polar (α := α) (r := r) (θ := θ) (lt_of_lt_of_le hρ hr1)
    (by linarith) (by linarith)
  exact ⟨hpol.1, by rw [hpol.2.1]; exact hr1, by rw [hpol.2.1]; exact hr2,
    by rw [hpol.2.2]; exact hθ1, by rw [hpol.2.2]; exact hθ2⟩

theorem isBounded_annularSector (ρ R α : ℝ) :
    Bornology.IsBounded (annularSector ρ R α : Set R2) := by
  rw [Metric.isBounded_iff_subset_ball (0 : R2)]
  exact ⟨max R 1, fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hx.2.2.1 (le_max_left _ _)⟩

/-- The annular sector is homeomorphic to `(ρ, R) × (0, α)`, hence nonempty, connected, and
simply connected. -/
theorem topological_annularSector {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hα : 0 < α) (hα2 : α < 2 * π) :
    (annularSector ρ R α : Set R2).Nonempty ∧
    IsConnected (annularSector ρ R α : Set R2) ∧
    SimplyConnectedSpace (annularSector ρ R α : Set R2) := by
  let P : Set (ℝ × ℝ) := Ioo ρ R ×ˢ Ioo 0 α
  have hP_ne : P.Nonempty := ⟨((ρ + R) / 2, α / 2), ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩
  have hP_conv : Convex ℝ P := (convex_Ioo ρ R).prod (convex_Ioo 0 α)
  let fwd : P → annularSector ρ R α := fun p ↦
    ⟨mkR2 (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2), by
      have hp := sectorAngle_polar (α := α) (r := p.1.1) (θ := p.1.2)
        (lt_trans hρ p.2.1.1) (by linarith [p.2.2.1]) (by linarith [p.2.2.2])
      exact ⟨hp.1, by rw [hp.2.1]; exact p.2.1.1, by rw [hp.2.1]; exact p.2.1.2,
        by rw [hp.2.2]; exact p.2.2.1, by rw [hp.2.2]; exact p.2.2.2⟩⟩
  let bwd : annularSector ρ R α → P := fun x ↦
    ⟨(‖x.1‖, sectorAngle α x.1), ⟨⟨x.2.2.1, x.2.2.2.1⟩, ⟨x.2.2.2.2.1, x.2.2.2.2.2⟩⟩⟩
  have hhomeo : P ≃ₜ annularSector ρ R α :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p ↦ by
        have hp := sectorAngle_polar (α := α) (r := p.1.1) (θ := p.1.2)
          (lt_trans hρ p.2.1.1) (by linarith [p.2.2.1]) (by linarith [p.2.2.2])
        ext <;> simp [fwd, bwd, hp.2.1, hp.2.2]
      right_inv := fun x ↦ Subtype.ext
        (eq_polar_of_sectorAngle (ne_zero_of_mem_sectorSlit x.2.1)).symm
      continuous_toFun := Continuous.subtype_mk (by
        have hc : Continuous (fun p : ℝ × ℝ ↦
            (p.1 * Real.cos p.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (p.1 * Real.sin p.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
          ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul
            continuous_const).add
            ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
        exact (hc.comp continuous_subtype_val).congr fun p ↦ by
          ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_norm.comp continuous_subtype_val).prodMk
          (((contDiffOn_sectorAngle α).continuousOn.comp_continuous continuous_subtype_val
            fun x ↦ x.2.1))) _ }
  have hne : (annularSector ρ R α : Set R2).Nonempty := ⟨(fwd ⟨_, hP_ne.choose_spec⟩).1,
    (fwd ⟨_, hP_ne.choose_spec⟩).2⟩
  have hconn : IsConnected (annularSector ρ R α : Set R2) := by
    rw [isConnected_iff_connectedSpace]
    have : ConnectedSpace P := isConnected_iff_connectedSpace.mp (hP_conv.isConnected hP_ne)
    exact hhomeo.surjective.connectedSpace hhomeo.continuous
  have hsc : SimplyConnectedSpace (annularSector ρ R α : Set R2) := by
    have : ContractibleSpace P := hP_conv.contractibleSpace hP_ne
    exact hhomeo.symm.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨hne, hconn, hsc⟩

/-! ### 2. Lipschitz Boundary Charts for `annularSector ρ R α` -/

private lemma norm_mkProd_sq (z : WithLp 2 (ℝ × ℝ)) :
    ‖z‖ ^ 2 = z.fst ^ 2 + z.snd ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma prod_annularSector_iff {ρ R α : ℝ} {p : WithLp 2 (ℝ × ℝ)} :
    p ∈ euclid2ToProd '' (annularSector ρ R α : Set R2) ↔
      euclid2ToProd.symm p ∈ (annularSector ρ R α : Set R2) := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hp; exact ⟨euclid2ToProd.symm p, hp, by simp⟩

private lemma euclid2ToProd_symm_mem_iff_polar {ρ R α : ℝ} (hρ : 0 < ρ)
    (hα2 : α < 2 * π) {p : WithLp 2 (ℝ × ℝ)} :
    let x := euclid2ToProd.symm p
    x ∈ (annularSector ρ R α : Set R2) ↔
      ∃ r ∈ Ioo ρ R, ∃ θ ∈ Ioo 0 α, p.fst = r * Real.cos θ ∧ p.snd = r * Real.sin θ := by
  intro x
  constructor
  · intro hx
    have hpol := eq_polar_of_sectorAngle (α := α) (ne_zero_of_mem_sectorSlit hx.1)
    refine ⟨‖x‖, ⟨hx.2.1, hx.2.2.1⟩, sectorAngle α x, ⟨hx.2.2.2.1, hx.2.2.2.2⟩, ?_, ?_⟩
    · have h0 := congrArg (fun y : R2 ↦ y 0) hpol
      simpa [x, euclid2ToProd_symm_zero, mkR2_apply_zero] using h0
    · have h1 := congrArg (fun y : R2 ↦ y 1) hpol
      simpa [x, euclid2ToProd_symm_one, mkR2_apply_one] using h1
  · rintro ⟨r, hr, θ, hθ, hfst, hsnd⟩
    have hx_eq : x = mkR2 (r * Real.cos θ) (r * Real.sin θ) := by
      ext i; fin_cases i
      · simp [x, euclid2ToProd_symm_zero, hfst]
      · simp [x, euclid2ToProd_symm_one, hsnd]
    rw [hx_eq]
    have hpol := sectorAngle_polar (α := α) (r := r) (θ := θ)
      (lt_trans hρ hr.1) (by linarith [hθ.1]) (by linarith [hθ.2])
    exact ⟨hpol.1, by rw [hpol.2.1]; exact hr.1, by rw [hpol.2.1]; exact hr.2,
      by rw [hpol.2.2]; exact hθ.1, by rw [hpol.2.2]; exact hθ.2⟩

/-- Helper: a `C¹` function `ψ` on `ball 0 b` with `ψ 0 = 0` and `|ψ' v| ≤ 2` on `ball 0 b`
gives a `2`-Lipschitz extension agreeing with `ψ` on `ball 0 b`. -/
private lemma exists_lip2_ext_of_deriv {ψ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hψ0 : ψ 0 = 0) (hd : ∀ v ∈ ball (0 : ℝ) b, HasDerivAt ψ (deriv ψ v) v ∧ |deriv ψ v| ≤ 2) :
    ∃ φ : ℝ → ℝ, LipschitzWith 2 φ ∧ φ 0 = 0 ∧ EqOn ψ φ (ball 0 b) := by
  have hlipOn : LipschitzOnWith 2 ψ (ball (0 : ℝ) b) :=
    (convex_ball (0 : ℝ) b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun v hv ↦ (hd v hv).1.hasDerivWithinAt)
      (fun v hv ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hd v hv).2)
  obtain ⟨φ, hφ_lip, hφ_eq⟩ := hlipOn.extend_real
  exact ⟨φ, hφ_lip, by rw [← hφ_eq (mem_ball_self hb), hψ0], hφ_eq⟩

/-- **Outer open arc chart**: near `p = (R cos θ, R sin θ)` (`0 < θ < α`), the sector agrees with
`ball 0 R`. -/
private lemma chart_outer_arc {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {p : WithLp 2 (ℝ × ℝ)}
    (hpR : ‖p‖ = R) (hpθ : 0 < sectorAngle α (euclid2ToProd.symm p) ∧
      sectorAngle α (euclid2ToProd.symm p) < α)
    (hpS : euclid2ToProd.symm p ∈ sectorSlit α) :
    ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
      (euclid2ToProd '' (annularSector ρ R α : Set R2)).IsLipschitzChartWith 2 e φ a b ∧
      e p = 0 := by
  let S := euclid2ToProd '' (annularSector ρ R α : Set R2)
  have hRpos : 0 < R := lt_trans hρ hR
  -- Distance to the complement of the open cone `{ρ < ‖x‖ ∧ 0 < θ < α}`.
  let cone : Set (WithLp 2 (ℝ × ℝ)) :=
    euclid2ToProd '' {x : R2 | x ∈ sectorSlit α ∧ ρ < ‖x‖ ∧
      0 < sectorAngle α x ∧ sectorAngle α x < α}
  have hcone_open : IsOpen cone := by
    refine euclid2ToProd.toHomeomorph.isOpenMap _ ?_
    exact isOpen_iff_mem_nhds.mpr fun x ⟨hxS, hρx, h0x, hxα⟩ ↦ by
      have hnhdS : sectorSlit α ∈ 𝓝 x := (isOpen_sectorSlit α).mem_nhds hxS
      have hca : ContinuousAt (sectorAngle α) x :=
        (contDiffOn_sectorAngle α).continuousOn.continuousAt hnhdS
      filter_upwards [hnhdS, (isOpen_lt continuous_const continuous_norm).mem_nhds hρx,
        hca.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h0x, hxα⟩)] with y hyS hyN hyA
      exact ⟨hyS, hyN, hyA.1, hyA.2⟩
  have hp_cone : p ∈ cone := ⟨euclid2ToProd.symm p, ⟨hpS, by
    rw [euclid2ToProd.symm.norm_map, hpR]; exact hR, hpθ.1, hpθ.2⟩, by simp⟩
  obtain ⟨δ, hδ_pos, hball_cone⟩ := Metric.isOpen_iff.mp hcone_open p hp_cone
  let cα : ℝ := -p.fst / R
  let cβ : ℝ := -p.snd / R
  have hc : cα ^ 2 + cβ ^ 2 = 1 := by
    dsimp only [cα, cβ]
    have := norm_mkProd_sq p; rw [hpR] at this
    field_simp; linarith
  let e := TauCeti.prodRecentredRotation cα cβ hc p
  let a := min (δ / 2) (R / 2)
  let b := min (δ / 2) (R / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  let ψ : ℝ → ℝ := fun v ↦ R - √(R ^ 2 - v ^ 2)
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.sqrt_sq hRpos.le]
  have hψ_cd : ContDiffAt ℝ 1 ψ 0 :=
    contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (by simp [pow_pos hRpos 2 |>.ne']))
  have hψ_d0 : fderiv ℝ ψ 0 = 0 := by
    have hd : HasDerivAt ψ 0 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (R ^ 2)).sub (hasDerivAt_pow 2 (0 : ℝ))).sqrt
        (by simp [pow_pos hRpos 2 |>.ne'])
      have h2 := (hasDerivAt_const (0 : ℝ) R).sub h1
      convert h2 using 1
      simp
    rw [hd.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ S ↔ ψ z.snd < z.fst) := fun z hz ↦ by
    rw [mem_normalCylinder] at hz
    have hzn : ‖z‖ < δ := by
      have hsq := norm_mkProd_sq z
      have h1 : |z.fst| < δ / 2 :=
        lt_of_lt_of_le (abs_lt.mpr ⟨hz.1, hz.2.1⟩) (min_le_left _ _)
      have h2 : |z.snd| < δ / 2 :=
        lt_of_lt_of_le (Real.norm_eq_abs z.snd ▸ hz.2.2) (min_le_left _ _)
      nlinarith [norm_nonneg z, abs_lt.mp h1, abs_lt.mp h2]
    have hmem_cone : e.symm z ∈ cone := hball_cone (by
      rw [Metric.mem_ball, show dist (e.symm z) p = dist (e.symm z) (e.symm 0) from
        congrArg (dist (e.symm z))
          (e.symm_apply_eq.mpr (TauCeti.prodRecentredRotation_apply_self ..).symm).symm,
        e.symm.isometry.dist_eq, dist_zero_right]
      exact hzn)
    have hnorm_iff : e.symm z ∈ S ↔ ‖e.symm z‖ < R := by
      obtain ⟨x, hx_c, hx_eq⟩ := hmem_cone
      have hxS : x = euclid2ToProd.symm (e.symm z) := by rw [← hx_eq]; simp
      rw [prod_annularSector_iff, ← hxS, mem_annularSector_iff,
        show ‖e.symm z‖ = ‖x‖ by rw [← hx_eq, euclid2ToProd.norm_map]]
      exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨hx_c.1, hx_c.2.1, h, hx_c.2.2.1, hx_c.2.2.2⟩⟩
    rw [hnorm_iff, ← sq_lt_sq₀ (norm_nonneg _) hRpos.le, norm_mkProd_sq]
    have hfst_symm : (e.symm z).fst = p.fst + (cα * z.fst - cβ * z.snd) :=
      TauCeti.prodRecentredRotation_symm_apply_fst cα cβ hc p z
    have hsnd_symm : (e.symm z).snd = p.snd + (cβ * z.fst + cα * z.snd) :=
      TauCeti.prodRecentredRotation_symm_apply_snd cα cβ hc p z
    have hsq_eq : (e.symm z).fst ^ 2 + (e.symm z).snd ^ 2 =
        (R - z.fst) ^ 2 + z.snd ^ 2 := by
      rw [hfst_symm, hsnd_symm]
      have hp_sq := norm_mkProd_sq p; rw [hpR] at hp_sq
      dsimp only [cα, cβ]
      field_simp; nlinarith
    rw [hsq_eq]
    have hu_lt : z.fst < R := lt_of_lt_of_le hz.2.1 ((min_le_right _ _).trans (by linarith))
    have hv_sq : z.snd ^ 2 < R ^ 2 := by
      have hv : |z.snd| < R / 2 :=
        lt_of_lt_of_le (Real.norm_eq_abs z.snd ▸ hz.2.2) (min_le_right _ _)
      nlinarith [abs_lt.mp hv]
    have hs_pos : 0 < R ^ 2 - z.snd ^ 2 := sub_pos.mpr hv_sq
    constructor
    · intro hlt
      have h1 : (R - z.fst) ^ 2 < R ^ 2 - z.snd ^ 2 := by linarith
      have h2 : R - z.fst < √(R ^ 2 - z.snd ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ R - z.fst)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      dsimp only [ψ]; linarith
    · intro hgt
      have h2 : R - z.fst < √(R ^ 2 - z.snd ^ 2) := by dsimp only [ψ] at hgt; linarith
      have h1 : (R - z.fst) ^ 2 < R ^ 2 - z.snd ^ 2 := by
        have := (sq_lt_sq₀ (by linarith : 0 ≤ R - z.fst) (Real.sqrt_nonneg _)).mpr h2
        rwa [Real.sq_sqrt hs_pos.le] at this
      linarith
  obtain ⟨φ, b', hb', _, _, hchart⟩ := TauCeti.exists_isLipschitzChartWith_of_contDiffAt ha ha
    hψ0 hψ_cd (by rw [hψ_d0]; exact show ‖(0 : ℝ →L[ℝ] ℝ)‖₊ < (2 : ℝ≥0) by simp) hgraph
  exact ⟨e, φ, a, b', hchart, TauCeti.prodRecentredRotation_apply_self ..⟩

private lemma norm_mkProd_lt_of_fst_snd {z : WithLp 2 (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (h1 : |z.fst| < r / 2) (h2 : |z.snd| < r / 2) : ‖z‖ < r := by
  have hsq := norm_mkProd_sq z
  nlinarith [norm_nonneg z, abs_lt.mp h1, abs_lt.mp h2]

/-- **Inner open arc chart**: near `p = (ρ cos θ, ρ sin θ)` (`0 < θ < α`), the sector agrees with
`(closedBall 0 ρ)ᶜ`. -/
private lemma chart_inner_arc {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {p : WithLp 2 (ℝ × ℝ)}
    (hpρ : ‖p‖ = ρ) (hpθ : 0 < sectorAngle α (euclid2ToProd.symm p) ∧
      sectorAngle α (euclid2ToProd.symm p) < α)
    (hpS : euclid2ToProd.symm p ∈ sectorSlit α) :
    ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
      (euclid2ToProd '' (annularSector ρ R α : Set R2)).IsLipschitzChartWith 2 e φ a b ∧
      e p = 0 := by
  let S := euclid2ToProd '' (annularSector ρ R α : Set R2)
  let cone : Set (WithLp 2 (ℝ × ℝ)) :=
    euclid2ToProd '' {x : R2 | x ∈ sectorSlit α ∧ ‖x‖ < R ∧
      0 < sectorAngle α x ∧ sectorAngle α x < α}
  have hcone_open : IsOpen cone := by
    refine euclid2ToProd.toHomeomorph.isOpenMap _ ?_
    exact isOpen_iff_mem_nhds.mpr fun x ⟨hxS, hxR, h0x, hxα⟩ ↦ by
      have hnhdS : sectorSlit α ∈ 𝓝 x := (isOpen_sectorSlit α).mem_nhds hxS
      have hca : ContinuousAt (sectorAngle α) x :=
        (contDiffOn_sectorAngle α).continuousOn.continuousAt hnhdS
      filter_upwards [hnhdS, (isOpen_lt continuous_norm continuous_const).mem_nhds hxR,
        hca.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h0x, hxα⟩)] with y hyS hyN hyA
      exact ⟨hyS, hyN, hyA.1, hyA.2⟩
  have hp_cone : p ∈ cone := ⟨euclid2ToProd.symm p, ⟨hpS, by
    rw [euclid2ToProd.symm.norm_map, hpρ]; exact hR, hpθ.1, hpθ.2⟩, by simp⟩
  obtain ⟨δ, hδ_pos, hball_cone⟩ := Metric.isOpen_iff.mp hcone_open p hp_cone
  let cα : ℝ := p.fst / ρ
  let cβ : ℝ := p.snd / ρ
  have hc : cα ^ 2 + cβ ^ 2 = 1 := by
    dsimp only [cα, cβ]
    have := norm_mkProd_sq p; rw [hpρ] at this
    field_simp; linarith
  let e := TauCeti.prodRecentredRotation cα cβ hc p
  let a := min (δ / 2) (ρ / 2)
  let b := min (δ / 2) (ρ / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  let ψ : ℝ → ℝ := fun v ↦ √(ρ ^ 2 - v ^ 2) - ρ
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.sqrt_sq hρ.le]
  have hψ_cd : ContDiffAt ℝ 1 ψ 0 :=
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (by simp [pow_pos hρ 2 |>.ne'])).sub contDiffAt_const
  have hψ_d0 : fderiv ℝ ψ 0 = 0 := by
    have hd : HasDerivAt ψ 0 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (ρ ^ 2)).sub (hasDerivAt_pow 2 (0 : ℝ))).sqrt
        (by simp [pow_pos hρ 2 |>.ne'])
      have h2 := h1.sub (hasDerivAt_const (0 : ℝ) ρ)
      convert h2 using 1
      simp
    rw [hd.hasFDerivAt.fderiv]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ S ↔ ψ z.snd < z.fst) := fun z hz ↦ by
    rw [mem_normalCylinder] at hz
    have hzn : ‖z‖ < δ := by
      have hsq := norm_mkProd_sq z
      have h1 : |z.fst| < δ / 2 :=
        lt_of_lt_of_le (abs_lt.mpr ⟨hz.1, hz.2.1⟩) (min_le_left _ _)
      have h2 : |z.snd| < δ / 2 :=
        lt_of_lt_of_le (Real.norm_eq_abs z.snd ▸ hz.2.2) (min_le_left _ _)
      nlinarith [norm_nonneg z, abs_lt.mp h1, abs_lt.mp h2]
    have hmem_cone : e.symm z ∈ cone := hball_cone (by
      rw [Metric.mem_ball, show dist (e.symm z) p = dist (e.symm z) (e.symm 0) from
        congrArg (dist (e.symm z))
          (e.symm_apply_eq.mpr (TauCeti.prodRecentredRotation_apply_self ..).symm).symm,
        e.symm.isometry.dist_eq, dist_zero_right]
      exact hzn)
    have hnorm_iff : e.symm z ∈ S ↔ ρ < ‖e.symm z‖ := by
      obtain ⟨x, hx_c, hx_eq⟩ := hmem_cone
      have hxS : x = euclid2ToProd.symm (e.symm z) := by rw [← hx_eq]; simp
      rw [prod_annularSector_iff, ← hxS, mem_annularSector_iff,
        show ‖e.symm z‖ = ‖x‖ by rw [← hx_eq, euclid2ToProd.norm_map]]
      exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hx_c.1, h, hx_c.2.1, hx_c.2.2.1, hx_c.2.2.2⟩⟩
    rw [hnorm_iff, ← sq_lt_sq₀ hρ.le (norm_nonneg _), norm_mkProd_sq]
    have hfst_symm : (e.symm z).fst = p.fst + (cα * z.fst - cβ * z.snd) :=
      TauCeti.prodRecentredRotation_symm_apply_fst cα cβ hc p z
    have hsnd_symm : (e.symm z).snd = p.snd + (cβ * z.fst + cα * z.snd) :=
      TauCeti.prodRecentredRotation_symm_apply_snd cα cβ hc p z
    have hsq_eq : (e.symm z).fst ^ 2 + (e.symm z).snd ^ 2 =
        (ρ + z.fst) ^ 2 + z.snd ^ 2 := by
      rw [hfst_symm, hsnd_symm]
      have hp_sq := norm_mkProd_sq p; rw [hpρ] at hp_sq
      dsimp only [cα, cβ]
      field_simp; nlinarith
    rw [hsq_eq]
    have hu_pos : 0 < ρ + z.fst := by
      linarith [lt_of_lt_of_le (abs_lt.mp (lt_of_lt_of_le (abs_lt.mpr ⟨hz.1, hz.2.1⟩)
        (min_le_right _ _))).1 le_rfl]
    have hv_sq : z.snd ^ 2 < ρ ^ 2 := by
      have hv : |z.snd| < ρ / 2 :=
        lt_of_lt_of_le (Real.norm_eq_abs z.snd ▸ hz.2.2) (min_le_right _ _)
      nlinarith [abs_lt.mp hv]
    have hs_pos : 0 < ρ ^ 2 - z.snd ^ 2 := sub_pos.mpr hv_sq
    constructor
    · intro hlt
      have h1 : ρ ^ 2 - z.snd ^ 2 < (ρ + z.fst) ^ 2 := by linarith
      have h2 : √(ρ ^ 2 - z.snd ^ 2) < ρ + z.fst := by
        rw [← Real.sqrt_sq hu_pos.le]
        exact Real.sqrt_lt_sqrt hs_pos.le h1
      dsimp only [ψ]; linarith
    · intro hgt
      have h2 : √(ρ ^ 2 - z.snd ^ 2) < ρ + z.fst := by dsimp only [ψ] at hgt; linarith
      have h1 : ρ ^ 2 - z.snd ^ 2 < (ρ + z.fst) ^ 2 := by
        have := (sq_lt_sq₀ (Real.sqrt_nonneg _) hu_pos.le).mpr h2
        rwa [Real.sq_sqrt hs_pos.le] at this
      linarith
  obtain ⟨φ, b', hb', _, _, hchart⟩ := TauCeti.exists_isLipschitzChartWith_of_contDiffAt ha ha
    hψ0 hψ_cd (by rw [hψ_d0]; exact show ‖(0 : ℝ →L[ℝ] ℝ)‖₊ < (2 : ℝ≥0) by simp) hgraph
  exact ⟨e, φ, a, b', hchart, TauCeti.prodRecentredRotation_apply_self ..⟩

/-- Helper: near `(r, 0)` with `r > 0`, `annularSector ρ R α` matches `{ρ < ‖x‖ < R ∧ 0 < x₁}`
(since `0 < α < 2π` keeps a small ball around `(r, 0)` strictly inside the half-plane / cone
`θ < α`). -/
theorem near_lower_ray_iff {ρ R α r : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hα2 : α < 2 * π) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : WithLp 2 (ℝ × ℝ),
      dist p (WithLp.toLp 2 (r, 0)) < δ →
      (p ∈ euclid2ToProd '' (annularSector ρ R α : Set R2) ↔
        ρ < ‖p‖ ∧ ‖p‖ < R ∧ 0 < p.snd) := by
  let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (r, 0)
  let x₀ : R2 := euclid2ToProd.symm p₀
  have hx₀_pol : x₀ = mkR2 (r * Real.cos 0) (r * Real.sin 0) := by
    ext i; fin_cases i <;> simp [x₀, p₀, euclid2ToProd_symm_zero, euclid2ToProd_symm_one]
  have hp₀ := sectorAngle_polar (α := α) (r := r) (θ := 0) hr (by linarith) (by linarith)
  rw [← hx₀_pol] at hp₀
  have hopen : IsOpen {p : WithLp 2 (ℝ × ℝ) |
      euclid2ToProd.symm p ∈ sectorSlit α ∧ 0 < p.fst ∧
      sectorAngle α (euclid2ToProd.symm p) < α ∧
      |Complex.arg ⟨p.fst, p.snd⟩| < min (π / 2) (π - α / 2)} := by
    refine isOpen_iff_mem_nhds.mpr fun p ⟨hpS, hpf, hpα, hargp⟩ ↦ ?_
    have hc1 : Continuous (euclid2ToProd.symm : WithLp 2 (ℝ × ℝ) → R2) :=
      euclid2ToProd.symm.continuous
    have hnhdS : (euclid2ToProd.symm ⁻¹' sectorSlit α) ∈ 𝓝 p :=
      (isOpen_sectorSlit α |>.preimage hc1).mem_nhds hpS
    have hca : ContinuousAt (fun q : WithLp 2 (ℝ × ℝ) ↦ sectorAngle α (euclid2ToProd.symm q)) p :=
      ((contDiffOn_sectorAngle α).continuousOn.continuousAt
        ((isOpen_sectorSlit α).mem_nhds hpS)).comp hc1.continuousAt
    have hfst_c : Continuous (fun q : WithLp 2 (ℝ × ℝ) ↦ q.fst) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.fst
    have hmkC : Continuous (fun q : WithLp 2 (ℝ × ℝ) ↦ (⟨q.fst, q.snd⟩ : ℂ)) :=
      (contDiff_r2ToComplex.continuous.comp hc1).congr fun q ↦ by
        apply Complex.ext <;> simp [r2ToComplex_re, r2ToComplex_im,
          euclid2ToProd_symm_zero, euclid2ToProd_symm_one]
    have hslit_p : (⟨p.fst, p.snd⟩ : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hpf)
    have hcarg : ContinuousAt (fun q : WithLp 2 (ℝ × ℝ) ↦ |Complex.arg ⟨q.fst, q.snd⟩|) p :=
      continuous_abs.continuousAt.comp
        ((Complex.continuousAt_arg hslit_p).comp
          (f := fun q : WithLp 2 (ℝ × ℝ) ↦ (⟨q.fst, q.snd⟩ : ℂ)) (hmkC.continuousAt (x := p)))
    filter_upwards [hnhdS, (isOpen_lt continuous_const hfst_c).mem_nhds hpf,
      hca.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hpα),
      hcarg.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hargp)]
      with q hqS hqf hqα hqarg
    exact ⟨hqS, hqf, hqα, hqarg⟩
  have hp₀_mem : p₀ ∈ {p : WithLp 2 (ℝ × ℝ) |
      euclid2ToProd.symm p ∈ sectorSlit α ∧ 0 < p.fst ∧
      sectorAngle α (euclid2ToProd.symm p) < α ∧
      |Complex.arg ⟨p.fst, p.snd⟩| < min (π / 2) (π - α / 2)} :=
    ⟨hp₀.1, hr, by rw [hp₀.2.2]; exact hα, by
      have h0 : Complex.arg (⟨p₀.fst, p₀.snd⟩ : ℂ) = 0 := by
        change Complex.arg (r : ℂ) = 0; exact Complex.arg_ofReal_of_nonneg hr.le
      rw [h0, abs_zero]; exact lt_min (by positivity) (by linarith)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_mem
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  obtain ⟨hpS, hpf, hpα, harg_bd⟩ := hball hp
  have hang_eq : sectorAngle α (euclid2ToProd.symm p) = Complex.arg ⟨p.fst, p.snd⟩ := by
    have hz : r2ToComplex (euclid2ToProd.symm p) = ⟨p.fst, p.snd⟩ := by
      apply Complex.ext <;> simp [r2ToComplex, euclid2ToProd_symm_zero, euclid2ToProd_symm_one]
    have harg_abs : |Complex.arg ⟨p.fst, p.snd⟩| < π - α / 2 :=
      lt_of_lt_of_le harg_bd (min_le_right _ _)
    have hpol := sectorAngle_polar (α := α) (r := ‖p‖) (θ := Complex.arg ⟨p.fst, p.snd⟩)
      (by
        have hsq := norm_mkProd_sq p
        by_contra hle; push Not at hle
        have h0 : ‖p‖ = 0 := le_antisymm hle (norm_nonneg p)
        rw [h0, zero_pow two_ne_zero] at hsq
        nlinarith [sq_pos_of_pos hpf, sq_nonneg p.snd])
      (by linarith [(abs_lt.mp harg_abs).1]) (by linarith [(abs_lt.mp harg_abs).2])
    have heq_x : euclid2ToProd.symm p =
        mkR2 (‖p‖ * Real.cos (Complex.arg ⟨p.fst, p.snd⟩))
             (‖p‖ * Real.sin (Complex.arg ⟨p.fst, p.snd⟩)) := by
      have hcp := Complex.norm_mul_exp_arg_mul_I ⟨p.fst, p.snd⟩
      have hcn : ‖(⟨p.fst, p.snd⟩ : ℂ)‖ = ‖p‖ := by
        rw [← hz, r2ToComplex_norm, euclid2ToProd.symm.norm_map]
      rw [hcn] at hcp
      ext i; fin_cases i
      · have := congrArg Complex.re hcp
        simpa [euclid2ToProd_symm_zero, Complex.exp_mul_I, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] using this.symm
      · have := congrArg Complex.im hcp
        simpa [euclid2ToProd_symm_one, Complex.exp_mul_I, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] using this.symm
    rw [heq_x]; exact hpol.2.2
  have hpos_iff : 0 < sectorAngle α (euclid2ToProd.symm p) ↔ 0 < p.snd := by
    rw [hang_eq]
    have harg_abs : |Complex.arg ⟨p.fst, p.snd⟩| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpf)
    have hsin_eq : Real.sin (Complex.arg ⟨p.fst, p.snd⟩) = p.snd / ‖(⟨p.fst, p.snd⟩ : ℂ)‖ :=
      Complex.sin_arg ⟨p.fst, p.snd⟩
    have hn_pos : 0 < ‖(⟨p.fst, p.snd⟩ : ℂ)‖ :=
      norm_pos_iff.mpr fun h0 ↦ hpf.ne' (congrArg Complex.re h0)
    constructor
    · intro hpos
      have hs : 0 < Real.sin (Complex.arg ⟨p.fst, p.snd⟩) :=
        Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [(abs_lt.mp harg_abs).2])
      rw [hsin_eq, div_pos_iff_of_pos_right hn_pos] at hs; exact hs
    · intro hpy
      have hs : 0 < Real.sin (Complex.arg ⟨p.fst, p.snd⟩) := by
        rw [hsin_eq]; exact div_pos hpy hn_pos
      by_contra hle; push Not at hle
      have hnp : Real.sin (Complex.arg ⟨p.fst, p.snd⟩) ≤ 0 := by
        rw [show Real.sin (Complex.arg ⟨p.fst, p.snd⟩) = -Real.sin (-Complex.arg ⟨p.fst, p.snd⟩)
          by rw [Real.sin_neg, neg_neg]]
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -Complex.arg ⟨p.fst, p.snd⟩)
          (by linarith [(abs_lt.mp harg_abs).1])]
      linarith
  rw [prod_annularSector_iff, mem_annularSector_iff, euclid2ToProd.symm.norm_map, hpos_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h ↦ ⟨hpS, h.1, h.2.1, h.2.2, hpα⟩⟩

/-- **Lower open radial edge chart** (`θ = 0`, `ρ < r < R`). -/
private lemma chart_lower_edge {ρ R α r : ℝ} (hρ : 0 < ρ) (hr1 : ρ < r) (hr2 : r < R)
    (hα : 0 < α) (hα2 : α < 2 * π) :
    ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
      (euclid2ToProd '' (annularSector ρ R α : Set R2)).IsLipschitzChartWith 2 e φ a b ∧
      e (WithLp.toLp 2 (r, 0)) = 0 := by
  let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (r, 0)
  obtain ⟨δ, hδ, hiff⟩ := near_lower_ray_iff (ρ := ρ) (R := R) (α := α) (r := r)
    (lt_trans hρ hr1) hα hα2
  have hc : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  let e := TauCeti.prodRecentredRotation 0 1 hc p₀
  let a := min (δ / 2) (min (r - ρ) (R - r) / 2)
  have ha : 0 < a := lt_min (by linarith) (by positivity [sub_pos.mpr hr1, sub_pos.mpr hr2])
  refine ⟨e, fun _ ↦ 0, a, a, (isLipschitzChartWith_iff ..).mpr
    ⟨ha, ha, rfl, (LipschitzWith.const 0).weaken (by norm_num : (0 : ℝ≥0) ≤ 2), fun z hz ↦ ?_⟩,
    by simp [e, p₀]⟩
  rw [mem_normalCylinder] at hz
  have hzn : dist (e.symm z) p₀ < δ := by
    have h1 : |z.fst| < δ / 2 := lt_of_lt_of_le (abs_lt.mpr ⟨hz.1, hz.2.1⟩) (min_le_left _ _)
    have h2 : |z.snd| < δ / 2 := lt_of_lt_of_le (Real.norm_eq_abs z.snd ▸ hz.2.2) (min_le_left _ _)
    rw [show p₀ = e.symm 0 from (e.symm_apply_eq.mpr (by simp [e])).symm,
      e.symm.isometry.dist_eq, dist_zero_right]
    exact norm_mkProd_lt_of_fst_snd hδ h1 h2
  rw [hiff (e.symm z) hzn]
  have hrad : dist (e.symm z) p₀ < min (r - ρ) (R - r) := by
    have h1 : |z.fst| < min (r - ρ) (R - r) / 2 :=
      lt_of_lt_of_le (abs_lt.mpr ⟨hz.1, hz.2.1⟩) (min_le_right _ _)
    have h2 : |z.snd| < min (r - ρ) (R - r) / 2 :=
      lt_of_lt_of_le (Real.norm_eq_abs z.snd ▸ hz.2.2) (min_le_right _ _)
    rw [show p₀ = e.symm 0 from (e.symm_apply_eq.mpr (by simp [e])).symm,
      e.symm.isometry.dist_eq, dist_zero_right]
    exact norm_mkProd_lt_of_fst_snd (lt_min (sub_pos.mpr hr1) (sub_pos.mpr hr2)) h1 h2
  have hp₀_n : ‖p₀‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (lt_trans hρ hr1).le, norm_mkProd_sq]; simp [p₀]
  have hρ_lt : ρ < ‖e.symm z‖ := by
    have := norm_sub_norm_le p₀ (e.symm z)
    rw [hp₀_n, norm_sub_rev, ← dist_eq_norm] at this
    linarith [min_le_left (r - ρ) (R - r)]
  have hlt_R : ‖e.symm z‖ < R := by
    have := norm_sub_norm_le (e.symm z) p₀
    rw [hp₀_n, ← dist_eq_norm] at this
    linarith [min_le_right (r - ρ) (R - r)]
  have hsnd : (e.symm z).snd = z.fst := by
    simp [e, p₀, TauCeti.prodRecentredRotation_symm_apply_snd]
  simp [hρ_lt, hlt_R, hsnd]

private lemma inv_sqrt_two_bounds : 1 / 2 < (√2)⁻¹ ∧ (√2)⁻¹ < 3 / 4 := by
  have hs_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lt : √2 < 2 := by nlinarith [hs_pos]
  have hs_gt : (4 : ℝ) / 3 < √2 := by nlinarith [hs_pos]
  exact ⟨(lt_inv_comm₀ (by norm_num) hs_pos).mpr (by linarith),
    (inv_lt_comm₀ hs_pos (by norm_num)).mpr (by linarith)⟩

private lemma sq_sub_inv_sqrt_two_lt {s v : ℝ} (hs : 0 < s) (hv : |v| < s / 8) :
    s ^ 2 / 4 < s ^ 2 - (v - (√2)⁻¹ * s) ^ 2 := by
  have hs_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk_pos : 0 < (√2)⁻¹ := inv_pos.mpr hs_pos
  have hk_lt : (√2)⁻¹ < 71 / 100 := by
    have : (100 : ℝ) / 71 < √2 := by nlinarith
    exact (inv_lt_comm₀ hs_pos (by norm_num)).mpr (by norm_num; linarith)
  have hva := abs_lt.mp hv
  have hlo : -((85 : ℝ) / 100) * s < v - (√2)⁻¹ * s := by nlinarith
  have hhi : v - (√2)⁻¹ * s < (85 : ℝ) / 100 * s := by nlinarith
  nlinarith

/-- **Lower outer corner chart** at `(R, 0)`: right angle `π/2` between `‖p‖ < R` and
`p.snd > 0`. -/
private lemma chart_lower_outer_corner {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hα : 0 < α) (hα2 : α < 2 * π) :
    ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
      (euclid2ToProd '' (annularSector ρ R α : Set R2)).IsLipschitzChartWith 2 e φ a b ∧
      e (WithLp.toLp 2 (R, 0)) = 0 := by
  have hRpos : 0 < R := lt_trans hρ hR
  let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (R, 0)
  obtain ⟨δ, hδ, hiff⟩ := near_lower_ray_iff (ρ := ρ) (R := R) (α := α) (r := R)
    hRpos hα hα2
  let k : ℝ := (√2)⁻¹
  have hk_sq : k ^ 2 = 1 / 2 := by
    dsimp only [k]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hk_pos : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc : (-k) ^ 2 + k ^ 2 = 1 := by nlinarith
  let e := TauCeti.prodRecentredRotation (-k) k hc p₀
  let r₀ := min (δ / 2) (min ((R - ρ) / 2) (R / 8))
  have hr₀ : 0 < r₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr₀_δ : r₀ ≤ δ / 2 := min_le_left _ _
  have hr₀_ρ : r₀ ≤ (R - ρ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_R : r₀ ≤ R / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let ψ : ℝ → ℝ := fun v ↦ k * R - √(R ^ 2 - (v - k * R) ^ 2)
  have hv_rad_ok : ∀ v ∈ ball (0 : ℝ) r₀, R ^ 2 / 4 < R ^ 2 - (v - k * R) ^ 2 := fun v hv ↦ by
    have hv' : |v| < r₀ := by simpa [Real.dist_eq] using hv
    exact sq_sub_inv_sqrt_two_lt hRpos (lt_of_lt_of_le hv' hr₀_R)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [zero_sub, neg_sq, mul_pow, hk_sq, show R ^ 2 - 1 / 2 * R ^ 2 = (k * R) ^ 2 by
      rw [mul_pow, hk_sq]; ring, Real.sqrt_sq (by positivity)]
    ring
  have hψ_d : ∀ v ∈ ball (0 : ℝ) r₀, HasDerivAt ψ (deriv ψ v) v ∧ |deriv ψ v| ≤ 2 := fun v hv ↦ by
    have hpos : 0 < R ^ 2 - (v - k * R) ^ 2 := lt_trans (by positivity) (hv_rad_ok v hv)
    have hd : HasDerivAt ψ ((v - k * R) / √(R ^ 2 - (v - k * R) ^ 2)) v := by
      have hsub := ((hasDerivAt_const v (R ^ 2)).sub (((hasDerivAt_id v).sub_const (k * R)).pow 2))
      have hsq := hsub.sqrt hpos.ne'
      have htot := (hasDerivAt_const v (k * R)).sub hsq
      refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [id_eq, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one, mul_one, zero_sub]
      field_simp
    refine ⟨hd.deriv.symm ▸ hd, ?_⟩
    rw [hd.deriv, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos),
      div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    have hvr : |v| < R / 8 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hv) hr₀_R
    have hk_lt : k < 3 / 4 := inv_sqrt_two_bounds.2
    have hnum : |v - k * R| ≤ R :=
      abs_le.mpr ⟨by nlinarith [(abs_lt.mp hvr).1, hk_lt], by nlinarith [(abs_lt.mp hvr).2, hk_pos]⟩
    have hden : R / 2 < √(R ^ 2 - (v - k * R) ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ R / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [hv_rad_ok v hv])
    linarith
  obtain ⟨ψext, hψ_lip, hψext0, hψ_eq⟩ := exists_lip2_ext_of_deriv hr₀ hψ0 hψ_d
  let φ : ℝ → ℝ := fun v ↦ max v (ψext v)
  have hφ_lip : LipschitzWith 2 φ := by
    have h := (LipschitzWith.id.weaken (by norm_num : (1 : ℝ≥0) ≤ 2)).max hψ_lip
    rwa [max_self] at h
  have hφ0 : φ 0 = 0 := by simp [φ, hψext0]
  refine ⟨e, φ, r₀, r₀, (isLipschitzChartWith_iff ..).mpr
    ⟨hr₀, hr₀, hφ0, hφ_lip, fun z hz ↦ ?_⟩, by simp [e, p₀]⟩
  rw [mem_normalCylinder] at hz
  have hz1_abs : |z.fst| < r₀ := abs_lt.mpr ⟨hz.1, hz.2.1⟩
  have hz2_abs : |z.snd| < r₀ := Real.norm_eq_abs z.snd ▸ hz.2.2
  have hzn : dist (e.symm z) p₀ < δ := by
    rw [show p₀ = e.symm 0 from (e.symm_apply_eq.mpr (by simp [e])).symm,
      e.symm.isometry.dist_eq, dist_zero_right]
    exact norm_mkProd_lt_of_fst_snd hδ (lt_of_lt_of_le hz1_abs hr₀_δ)
      (lt_of_lt_of_le hz2_abs hr₀_δ)
  rw [hiff (e.symm z) hzn]
  have hrad_ρ : ρ < ‖e.symm z‖ := by
    have hnz : ‖z‖ < R - ρ := norm_mkProd_lt_of_fst_snd (sub_pos.mpr hR)
      (lt_of_lt_of_le hz1_abs hr₀_ρ) (lt_of_lt_of_le hz2_abs hr₀_ρ)
    have hp₀_n : ‖p₀‖ = R := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hRpos.le, norm_mkProd_sq]; simp [p₀]
    have := norm_sub_norm_le p₀ (e.symm z)
    rw [hp₀_n, norm_sub_rev, ← dist_eq_norm,
      show p₀ = e.symm 0 from (e.symm_apply_eq.mpr (by simp [e])).symm,
      e.symm.isometry.dist_eq, dist_zero_right] at this
    linarith
  have hfst_eq : (e.symm z).fst = R + (-k * z.fst - k * z.snd) := by
    rw [TauCeti.prodRecentredRotation_symm_apply_fst]
    change R + (-k * z.fst - k * z.snd) = _; rfl
  have hsnd_eq : (e.symm z).snd = k * (z.fst - z.snd) := by
    have := TauCeti.prodRecentredRotation_symm_apply_snd (-k) k hc p₀ z
    rw [this]; change 0 + (k * z.fst + (-k) * z.snd) = _; ring
  have hsq_eq : ‖e.symm z‖ ^ 2 = (z.fst - k * R) ^ 2 + (z.snd - k * R) ^ 2 := by
    rw [norm_mkProd_sq, hfst_eq, hsnd_eq]
    have h : (R + (-k * z.fst - k * z.snd)) ^ 2 + (k * (z.fst - z.snd)) ^ 2 =
        R ^ 2 - 2 * k * R * (z.fst + z.snd) + 2 * k ^ 2 * (z.fst ^ 2 + z.snd ^ 2) := by ring
    rw [h, hk_sq]
    have h2 : (z.fst - k * R) ^ 2 + (z.snd - k * R) ^ 2 =
        z.fst ^ 2 + z.snd ^ 2 - 2 * k * R * (z.fst + z.snd) + 2 * k ^ 2 * R ^ 2 := by ring
    rw [h2, hk_sq]; ring
  have hu_neg : z.fst - k * R < 0 := by
    have hu := (abs_lt.mp (lt_of_lt_of_le hz1_abs hr₀_R)).2
    have hk_gt : 1 / 2 < k := inv_sqrt_two_bounds.1
    nlinarith
  have hv_pos : 0 < R ^ 2 - (z.snd - k * R) ^ 2 :=
    lt_trans (by positivity) (hv_rad_ok z.snd (by simpa [Real.dist_eq] using hz2_abs))
  have hlt_R_iff : ‖e.symm z‖ < R ↔ ψ z.snd < z.fst := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hRpos.le, hsq_eq]
    constructor
    · intro h
      have h1 : (k * R - z.fst) ^ 2 < R ^ 2 - (z.snd - k * R) ^ 2 := by linarith
      have h2 : k * R - z.fst < √(R ^ 2 - (z.snd - k * R) ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ k * R - z.fst)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      dsimp only [ψ]; linarith
    · intro h
      have h2 : k * R - z.fst < √(R ^ 2 - (z.snd - k * R) ^ 2) := by dsimp only [ψ] at h; linarith
      have h1 : (k * R - z.fst) ^ 2 < R ^ 2 - (z.snd - k * R) ^ 2 := by
        have := (sq_lt_sq₀ (by linarith : 0 ≤ k * R - z.fst) (Real.sqrt_nonneg _)).mpr h2
        rwa [Real.sq_sqrt hv_pos.le] at this
      linarith
  have hψ_e : ψ z.snd = ψext z.snd := hψ_eq (by simpa [Real.dist_eq] using hz2_abs)
  rw [hlt_R_iff, hψ_e, hsnd_eq]
  simp only [hrad_ρ, true_and, φ, max_lt_iff, mul_pos_iff_of_pos_left hk_pos, sub_pos, and_comm]

/-- **Lower inner corner chart** at `(ρ, 0)`: right angle `π/2` between `‖p‖ > ρ` and
`p.snd > 0`. -/
private lemma chart_lower_inner_corner {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hα : 0 < α) (hα2 : α < 2 * π) :
    ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
      (euclid2ToProd '' (annularSector ρ R α : Set R2)).IsLipschitzChartWith 2 e φ a b ∧
      e (WithLp.toLp 2 (ρ, 0)) = 0 := by
  let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (ρ, 0)
  obtain ⟨δ, hδ, hiff⟩ := near_lower_ray_iff (ρ := ρ) (R := R) (α := α) (r := ρ)
    hρ hα hα2
  let k : ℝ := (√2)⁻¹
  have hk_sq : k ^ 2 = 1 / 2 := by
    dsimp only [k]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hk_pos : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc : k ^ 2 + k ^ 2 = 1 := by nlinarith
  let e := TauCeti.prodRecentredRotation k k hc p₀
  let r₀ := min (δ / 2) (min ((R - ρ) / 2) (ρ / 8))
  have hr₀ : 0 < r₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr₀_δ : r₀ ≤ δ / 2 := min_le_left _ _
  have hr₀_R : r₀ ≤ (R - ρ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_ρ : r₀ ≤ ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let ψ : ℝ → ℝ := fun v ↦ √(ρ ^ 2 - (v - k * ρ) ^ 2) - k * ρ
  have hv_rad_ok : ∀ v ∈ ball (0 : ℝ) r₀, ρ ^ 2 / 4 < ρ ^ 2 - (v - k * ρ) ^ 2 := fun v hv ↦ by
    have hv' : |v| < r₀ := by simpa [Real.dist_eq] using hv
    exact sq_sub_inv_sqrt_two_lt hρ (lt_of_lt_of_le hv' hr₀_ρ)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [zero_sub, neg_sq, mul_pow, hk_sq, show ρ ^ 2 - 1 / 2 * ρ ^ 2 = (k * ρ) ^ 2 by
      rw [mul_pow, hk_sq]; ring, Real.sqrt_sq (by positivity)]
    ring
  have hψ_d : ∀ v ∈ ball (0 : ℝ) r₀, HasDerivAt ψ (deriv ψ v) v ∧ |deriv ψ v| ≤ 2 := fun v hv ↦ by
    have hpos : 0 < ρ ^ 2 - (v - k * ρ) ^ 2 := lt_trans (by positivity) (hv_rad_ok v hv)
    have hd : HasDerivAt ψ (-(v - k * ρ) / √(ρ ^ 2 - (v - k * ρ) ^ 2)) v := by
      have hsub := ((hasDerivAt_const v (ρ ^ 2)).sub (((hasDerivAt_id v).sub_const (k * ρ)).pow 2))
      have hsq := hsub.sqrt hpos.ne'
      have htot := hsq.sub (hasDerivAt_const v (k * ρ))
      refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [id_eq, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one, mul_one, zero_sub]
      field_simp
      ring
    refine ⟨hd.deriv.symm ▸ hd, ?_⟩
    rw [hd.deriv, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr hpos),
      div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    have hvr : |v| < ρ / 8 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hv) hr₀_ρ
    have hk_lt : k < 3 / 4 := inv_sqrt_two_bounds.2
    have hnum : |v - k * ρ| ≤ ρ :=
      abs_le.mpr ⟨by nlinarith [(abs_lt.mp hvr).1, hk_lt], by nlinarith [(abs_lt.mp hvr).2, hk_pos]⟩
    have hden : ρ / 2 < √(ρ ^ 2 - (v - k * ρ) ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ ρ / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [hv_rad_ok v hv])
    linarith
  obtain ⟨ψext, hψ_lip, hψext0, hψ_eq⟩ := exists_lip2_ext_of_deriv hr₀ hψ0 hψ_d
  let φ : ℝ → ℝ := fun v ↦ max (-v) (ψext v)
  have hφ_lip : LipschitzWith 2 φ := by
    have h := ((LipschitzWith.id.neg).weaken (by norm_num : (1 : ℝ≥0) ≤ 2)).max hψ_lip
    rwa [max_self] at h
  have hφ0 : φ 0 = 0 := by simp [φ, hψext0]
  refine ⟨e, φ, r₀, r₀, (isLipschitzChartWith_iff ..).mpr
    ⟨hr₀, hr₀, hφ0, hφ_lip, fun z hz ↦ ?_⟩, by simp [e, p₀]⟩
  rw [mem_normalCylinder] at hz
  have hz1_abs : |z.fst| < r₀ := abs_lt.mpr ⟨hz.1, hz.2.1⟩
  have hz2_abs : |z.snd| < r₀ := Real.norm_eq_abs z.snd ▸ hz.2.2
  have hzn : dist (e.symm z) p₀ < δ := by
    rw [show p₀ = e.symm 0 from (e.symm_apply_eq.mpr (by simp [e])).symm,
      e.symm.isometry.dist_eq, dist_zero_right]
    exact norm_mkProd_lt_of_fst_snd hδ (lt_of_lt_of_le hz1_abs hr₀_δ)
      (lt_of_lt_of_le hz2_abs hr₀_δ)
  rw [hiff (e.symm z) hzn]
  have hrad_R : ‖e.symm z‖ < R := by
    have hnz : ‖z‖ < R - ρ := norm_mkProd_lt_of_fst_snd (sub_pos.mpr hR)
      (lt_of_lt_of_le hz1_abs hr₀_R) (lt_of_lt_of_le hz2_abs hr₀_R)
    have hp₀_n : ‖p₀‖ = ρ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, norm_mkProd_sq]; simp [p₀]
    have := norm_sub_norm_le (e.symm z) p₀
    rw [hp₀_n, ← dist_eq_norm,
      show p₀ = e.symm 0 from (e.symm_apply_eq.mpr (by simp [e])).symm,
      e.symm.isometry.dist_eq, dist_zero_right] at this
    linarith
  have hfst_eq : (e.symm z).fst = ρ + (k * z.fst - k * z.snd) := by
    rw [TauCeti.prodRecentredRotation_symm_apply_fst]
    change ρ + (k * z.fst - k * z.snd) = _; rfl
  have hsnd_eq : (e.symm z).snd = k * (z.fst + z.snd) := by
    have := TauCeti.prodRecentredRotation_symm_apply_snd k k hc p₀ z
    rw [this]; change 0 + (k * z.fst + k * z.snd) = _; ring
  have hsq_eq : ‖e.symm z‖ ^ 2 = (z.fst + k * ρ) ^ 2 + (z.snd - k * ρ) ^ 2 := by
    rw [norm_mkProd_sq, hfst_eq, hsnd_eq]
    have h : (ρ + (k * z.fst - k * z.snd)) ^ 2 + (k * (z.fst + z.snd)) ^ 2 =
        ρ ^ 2 + 2 * k * ρ * (z.fst - z.snd) + 2 * k ^ 2 * (z.fst ^ 2 + z.snd ^ 2) := by ring
    rw [h, hk_sq]
    have h2 : (z.fst + k * ρ) ^ 2 + (z.snd - k * ρ) ^ 2 =
        z.fst ^ 2 + z.snd ^ 2 + 2 * k * ρ * (z.fst - z.snd) + 2 * k ^ 2 * ρ ^ 2 := by ring
    rw [h2, hk_sq]; ring
  have hu_pos : 0 < z.fst + k * ρ := by
    have hu := (abs_lt.mp (lt_of_lt_of_le hz1_abs hr₀_ρ)).1
    have hk_gt : 1 / 2 < k := inv_sqrt_two_bounds.1
    nlinarith
  have hv_pos : 0 < ρ ^ 2 - (z.snd - k * ρ) ^ 2 :=
    lt_trans (by positivity) (hv_rad_ok z.snd (by simpa [Real.dist_eq] using hz2_abs))
  have hρ_lt_iff : ρ < ‖e.symm z‖ ↔ ψ z.snd < z.fst := by
    rw [← sq_lt_sq₀ hρ.le (norm_nonneg _), hsq_eq]
    constructor
    · intro h
      have h1 : ρ ^ 2 - (z.snd - k * ρ) ^ 2 < (z.fst + k * ρ) ^ 2 := by linarith
      have h2 : √(ρ ^ 2 - (z.snd - k * ρ) ^ 2) < z.fst + k * ρ := by
        rw [← Real.sqrt_sq hu_pos.le]
        exact Real.sqrt_lt_sqrt hv_pos.le h1
      dsimp only [ψ]; linarith
    · intro h
      have h2 : √(ρ ^ 2 - (z.snd - k * ρ) ^ 2) < z.fst + k * ρ := by dsimp only [ψ] at h; linarith
      have h1 : ρ ^ 2 - (z.snd - k * ρ) ^ 2 < (z.fst + k * ρ) ^ 2 := by
        have := (sq_lt_sq₀ (Real.sqrt_nonneg _) hu_pos.le).mpr h2
        rwa [Real.sq_sqrt hv_pos.le] at this
      linarith
  have hψ_e : ψ z.snd = ψext z.snd := hψ_eq (by simpa [Real.dist_eq] using hz2_abs)
  rw [hρ_lt_iff, hψ_e, hsnd_eq]
  simp only [hrad_R, true_and, φ, max_lt_iff, mul_pos_iff_of_pos_left hk_pos,
    neg_lt, show ∀ x y : ℝ, 0 < x + y ↔ -y < x by intros; constructor <;> intro h <;> linarith,
    and_comm]

/-- Reflection across the bisector ray `θ = α / 2` in `ℝ²`; preserves `annularSector ρ R α`
and swaps the lower boundary `θ = 0` with the upper boundary `θ = α`. -/
def bisectorRefl (α : ℝ) : R2 ≃ₗᵢ[ℝ] R2 where
  toFun x := (rotR2 (α / 2)) (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1))
  invFun x := (rotR2 (α / 2)) (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1))
  left_inv x := by
    have h1 : rotR2 (-α / 2) (rotR2 (α / 2)
        (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1))) =
        mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1) := by
      rw [show -α / 2 = -(α / 2) by ring, ← rotR2_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
    have h2 : mkR2 ((mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)) 0)
        (-(mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)) 1) = rotR2 (-α / 2) x := by
      ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]
    change (rotR2 (α / 2)) (mkR2 ((rotR2 (-α / 2)
      ((rotR2 (α / 2)) (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)))) 0)
      (-(rotR2 (-α / 2) ((rotR2 (α / 2))
        (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)))) 1)) = x
    rw [h1, h2, show -α / 2 = -(α / 2) by ring, ← rotR2_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  right_inv x := by
    have h1 : rotR2 (-α / 2) (rotR2 (α / 2)
        (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1))) =
        mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1) := by
      rw [show -α / 2 = -(α / 2) by ring, ← rotR2_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
    have h2 : mkR2 ((mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)) 0)
        (-(mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)) 1) = rotR2 (-α / 2) x := by
      ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]
    change (rotR2 (α / 2)) (mkR2 ((rotR2 (-α / 2)
      ((rotR2 (α / 2)) (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)))) 0)
      (-(rotR2 (-α / 2) ((rotR2 (α / 2))
        (mkR2 ((rotR2 (-α / 2) x) 0) (-(rotR2 (-α / 2) x) 1)))) 1)) = x
    rw [h1, h2, show -α / 2 = -(α / 2) by ring, ← rotR2_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := by ext i; fin_cases i <;> simp [rotR2_apply_zero, rotR2_apply_one] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [rotR2_apply_zero, rotR2_apply_one] <;> ring
  norm_map' x := by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [(rotR2 (α / 2)).norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hrot := (rotR2 (-α / 2)).norm_map x
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hrot
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      at hsq
    simp only [mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs, neg_sq] at hsq ⊢
    exact hsq

theorem bisectorRefl_apply_zero (α : ℝ) (z : R2) :
    bisectorRefl α z 0 = Real.cos α * z 0 + Real.sin α * z 1 := by
  simp only [bisectorRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, rotR2_apply_zero, rotR2_apply_one,
    mkR2_apply_zero, mkR2_apply_one]
  rw [show -α / 2 = -(α / 2) by ring, Real.cos_neg, Real.sin_neg]
  conv_rhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
  ring

theorem bisectorRefl_apply_one (α : ℝ) (z : R2) :
    bisectorRefl α z 1 = Real.sin α * z 0 - Real.cos α * z 1 := by
  simp only [bisectorRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, rotR2_apply_zero, rotR2_apply_one,
    mkR2_apply_zero, mkR2_apply_one]
  rw [show -α / 2 = -(α / 2) by ring, Real.cos_neg, Real.sin_neg]
  conv_rhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
  ring

theorem bisectorRefl_apply_mkR2_polar (α r : ℝ) :
    bisectorRefl α (mkR2 (r * Real.cos α) (r * Real.sin α)) = mkR2 r 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, bisectorRefl_apply_zero, mkR2_apply_zero, mkR2_apply_one]
    linear_combination r * Real.sin_sq_add_cos_sq α
  · simp only [Fin.mk_one, Fin.isValue, bisectorRefl_apply_one, mkR2_apply_zero, mkR2_apply_one]
    ring

theorem bisectorRefl_mem_annularSector_iff {ρ R α : ℝ} {x : R2} :
    bisectorRefl α x ∈ (annularSector ρ R α : Set R2) ↔ x ∈ (annularSector ρ R α : Set R2) := by
  have hslit_eq : ∀ y : R2, bisectorRefl α y ∈ sectorSlit α ↔ y ∈ sectorSlit α := fun y ↦ by
    have hz : r2ToComplex (rotR2 (-α / 2) (bisectorRefl α y)) =
        starRingEnd ℂ (r2ToComplex (rotR2 (-α / 2) y)) := by
      have hcomp : rotR2 (-α / 2) (bisectorRefl α y) =
          mkR2 ((rotR2 (-α / 2) y) 0) (-(rotR2 (-α / 2) y) 1) := by
        dsimp only [bisectorRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [show -α / 2 = -(α / 2) by ring, ← rotR2_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
      rw [hcomp]; apply Complex.ext <;> simp [r2ToComplex]
    simp only [sectorSlit, Set.mem_ofPred_eq, hz, Complex.mem_slitPlane_iff, Complex.conj_re,
      Complex.conj_im, neg_ne_zero]
  have hang_eq : ∀ y : R2, y ∈ sectorSlit α →
      sectorAngle α (bisectorRefl α y) = α - sectorAngle α y := fun y hy ↦ by
    have hcomp : rotR2 (-α / 2) (bisectorRefl α y) =
        mkR2 ((rotR2 (-α / 2) y) 0) (-(rotR2 (-α / 2) y) 1) := by
      dsimp only [bisectorRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [show -α / 2 = -(α / 2) by ring, ← rotR2_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
    have hz : r2ToComplex (rotR2 (-α / 2) (bisectorRefl α y)) =
        starRingEnd ℂ (r2ToComplex (rotR2 (-α / 2) y)) := by
      rw [hcomp]; apply Complex.ext <;> simp [r2ToComplex]
    dsimp only [sectorAngle]
    rw [hz, Complex.arg_conj]
    have hne : Complex.arg (r2ToComplex (rotR2 (-α / 2) y)) ≠ π := fun h ↦ by
      change r2ToComplex (rotR2 (-α / 2) y) ∈ Complex.slitPlane at hy
      rw [Complex.mem_slitPlane_iff] at hy
      have harg := (Complex.arg_eq_pi_iff.mp h)
      rcases hy with hre | him
      · linarith [harg.1]
      · exact him harg.2
    rw [ite_eq_right hne]; ring
  simp only [mem_annularSector_iff, hslit_eq, (bisectorRefl α).norm_map]
  constructor
  · rintro ⟨hS, h1, h2, h3, h4⟩
    rw [hang_eq x hS] at h3 h4
    exact ⟨hS, h1, h2, by linarith, by linarith⟩
  · rintro ⟨hS, h1, h2, h3, h4⟩
    rw [hang_eq x hS]
    exact ⟨hS, h1, h2, by linarith, by linarith⟩

/-- **Standing Assumption 2 (`AdmissibleDomain`) for every annular sector
`annularSector ρ R α` (`0 < ρ < R`, `0 < α < 2π`)**, including non-convex sectors `α ≥ π`. -/
theorem admissibleDomain_annularSector {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hα : 0 < α) (hα2 : α < 2 * π) : AdmissibleDomain (annularSector ρ R α) := by
  obtain ⟨hne, hconn, hsc⟩ := topological_annularSector hρ hR hα hα2
  have hbd := isBounded_annularSector ρ R α
  let S : Set (WithLp 2 (ℝ × ℝ)) := euclid2ToProd '' (annularSector ρ R α : Set R2)
  have hS_open : IsOpen S :=
    euclid2ToProd.toHomeomorph.isOpenMap _ (annularSector ρ R α).isOpen
  let reflP : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
    ((euclid2ToProd.symm.trans (bisectorRefl α)).trans euclid2ToProd).toAffineIsometryEquiv
  have hrefl_pres : reflP ⁻¹' S = S := by
    ext p
    change (euclid2ToProd (bisectorRefl α (euclid2ToProd.symm p))) ∈ S ↔ p ∈ S
    rw [prod_annularSector_iff, prod_annularSector_iff, euclid2ToProd.symm_apply_apply]
    exact bisectorRefl_mem_annularSector_iff
  have pull_chart : ∀ {q : WithLp 2 (ℝ × ℝ)}
      (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
      S.IsLipschitzChartWith 2 e φ a b → e q = 0 →
      S.IsLipschitzChartWith 2 (reflP.trans e) φ a b ∧ (reflP.trans e) (reflP.symm q) = 0 :=
    fun e φ a b hc hq ↦
      let hci := (isLipschitzChartWith_iff ..).mp hc
      ⟨(isLipschitzChartWith_iff ..).mpr ⟨hci.1, hci.2.1, hci.2.2.1, hci.2.2.2.1, fun z hz ↦ by
        have h1 : (reflP.trans e).symm z = reflP.symm (e.symm z) := rfl
        have hpre_eq : reflP.symm ⁻¹' S = S := by
          ext w
          rw [Set.mem_preimage]
          conv_rhs => rw [← hrefl_pres]
          rw [Set.mem_preimage]
          have : reflP (reflP.symm w) = w := reflP.apply_symm_apply w
          constructor
          · intro h; rwa [show reflP w = reflP.symm w from rfl]
          · intro h; rwa [show reflP.symm w = reflP w from rfl]
        rw [h1, show reflP.symm (e.symm z) ∈ S ↔ e.symm z ∈ S by
          rw [← Set.mem_preimage, hpre_eq]]
        exact hci.2.2.2.2 z hz⟩, by simp [hq]⟩
  have hS_lip : S.IsLipschitzDomainWith 2 :=
    (isLipschitzDomainWith_iff ..).mpr ⟨hS_open, fun p hp ↦ by
    have hcl_x : euclid2ToProd.symm p ∈ closure (annularSector ρ R α : Set R2) := by
      have h1 : p ∈ closure S := hp.1
      rw [show S = euclid2ToProd.toHomeomorph '' (annularSector ρ R α : Set R2) from rfl,
        ← euclid2ToProd.toHomeomorph.image_closure] at h1
      obtain ⟨x, hx, rfl⟩ := h1; simpa using hx
    obtain ⟨hpS, hpρ, hpR, hp0, hpα⟩ := closure_annularSector_subset hρ hα2 hcl_x
    have hnot_in : euclid2ToProd.symm p ∉ (annularSector ρ R α : Set R2) := fun hm ↦
      hp.2 (by rw [hS_open.interior_eq]; exact ⟨euclid2ToProd.symm p, hm, by simp⟩)
    have hp_n : ‖p‖ = ‖euclid2ToProd.symm p‖ := euclid2ToProd.symm.norm_map p |>.symm
    have hcase : ‖p‖ = R ∨ ‖p‖ = ρ ∨ sectorAngle α (euclid2ToProd.symm p) = 0 ∨
        sectorAngle α (euclid2ToProd.symm p) = α := by
      by_contra hnot; push Not at hnot
      exact hnot_in ⟨hpS, lt_of_le_of_ne hpρ (by rw [← hp_n]; exact hnot.2.1.symm),
        lt_of_le_of_ne hpR (by rw [← hp_n]; exact hnot.1),
        lt_of_le_of_ne hp0 hnot.2.2.1.symm, lt_of_le_of_ne hpα hnot.2.2.2⟩
    have hrefl_pt : ∀ r : ℝ, reflP.symm (WithLp.toLp 2 (r, 0)) =
        WithLp.toLp 2 (r * Real.cos α, r * Real.sin α) := fun r ↦ by
      have h1 : bisectorRefl α (mkR2 r 0) = mkR2 (r * Real.cos α) (r * Real.sin α) := by
        ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · simp only [bisectorRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, rotR2_apply_zero, rotR2_apply_one,
            mkR2_apply_zero, mkR2_apply_one, show -α / 2 = -(α / 2) by ring,
            Real.cos_neg, Real.sin_neg]
          conv_rhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
          linear_combination -r * Real.sin_sq_add_cos_sq (α / 2)
        · simp only [bisectorRefl, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, rotR2_apply_zero, rotR2_apply_one,
            mkR2_apply_zero, mkR2_apply_one, show -α / 2 = -(α / 2) by ring,
            Real.cos_neg, Real.sin_neg]
          conv_rhs => rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]
          ring
      change euclid2ToProd ((bisectorRefl α).symm (euclid2ToProd.symm (WithLp.toLp 2 (r, 0)))) = _
      have hsym : (bisectorRefl α).symm = bisectorRefl α := rfl
      rw [hsym]
      have he : euclid2ToProd.symm (WithLp.toLp 2 (r, 0)) = mkR2 r 0 := by
        ext i; fin_cases i <;> simp [euclid2ToProd_symm_zero, euclid2ToProd_symm_one]
      rw [he, h1]
      apply WithLp.ofLp_injective 2; ext1 <;> simp [euclid2ToProd]
    by_cases hθ0 : sectorAngle α (euclid2ToProd.symm p) = 0
    · have hp_eq : p = WithLp.toLp 2 (‖p‖, 0) := by
        have hx := eq_polar_of_sectorAngle (α := α) (ne_zero_of_mem_sectorSlit hpS)
        rw [hθ0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, ← hp_n] at hx
        exact (euclid2ToProd.symm.injective (by
          ext i; fin_cases i <;> simp [hx, euclid2ToProd_symm_zero, euclid2ToProd_symm_one]))
      rw [hp_eq]
      by_cases hR_eq : ‖p‖ = R
      · rw [hR_eq]
        obtain ⟨e, φ, a, b, hc, he⟩ := chart_lower_outer_corner hρ hR hα hα2
        exact (isLipschitzDomainAtWith_iff ..).mpr ⟨e, φ, a, b, he, hc⟩
      · by_cases hρ_eq : ‖p‖ = ρ
        · rw [hρ_eq]
          obtain ⟨e, φ, a, b, hc, he⟩ := chart_lower_inner_corner hρ hR hα hα2
          exact (isLipschitzDomainAtWith_iff ..).mpr ⟨e, φ, a, b, he, hc⟩
        · obtain ⟨e, φ, a, b, hc, he⟩ := chart_lower_edge hρ
            (lt_of_le_of_ne (hp_n ▸ hpρ) (Ne.symm hρ_eq))
            (lt_of_le_of_ne (hp_n ▸ hpR) hR_eq) hα hα2
          exact (isLipschitzDomainAtWith_iff ..).mpr ⟨e, φ, a, b, he, hc⟩
    · by_cases hθα : sectorAngle α (euclid2ToProd.symm p) = α
      · have hp_eq : p = WithLp.toLp 2 (‖p‖ * Real.cos α, ‖p‖ * Real.sin α) := by
          have hx := eq_polar_of_sectorAngle (α := α) (ne_zero_of_mem_sectorSlit hpS)
          rw [hθα, ← hp_n] at hx
          exact (euclid2ToProd.symm.injective (by
            ext i; fin_cases i <;> simp [hx, euclid2ToProd_symm_zero, euclid2ToProd_symm_one]))
        rw [hp_eq, ← hrefl_pt ‖p‖]
        by_cases hR_eq : ‖p‖ = R
        · rw [hR_eq]
          obtain ⟨e, φ, a, b, hc, he⟩ := chart_lower_outer_corner hρ hR hα hα2
          obtain ⟨hc', he'⟩ := pull_chart e φ a b hc he
          exact (isLipschitzDomainAtWith_iff ..).mpr ⟨reflP.trans e, φ, a, b, he', hc'⟩
        · by_cases hρ_eq : ‖p‖ = ρ
          · rw [hρ_eq]
            obtain ⟨e, φ, a, b, hc, he⟩ := chart_lower_inner_corner hρ hR hα hα2
            obtain ⟨hc', he'⟩ := pull_chart e φ a b hc he
            exact (isLipschitzDomainAtWith_iff ..).mpr ⟨reflP.trans e, φ, a, b, he', hc'⟩
          · obtain ⟨e, φ, a, b, hc, he⟩ := chart_lower_edge hρ
              (lt_of_le_of_ne (hp_n ▸ hpρ) (Ne.symm hρ_eq))
              (lt_of_le_of_ne (hp_n ▸ hpR) hR_eq) hα hα2
            obtain ⟨hc', he'⟩ := pull_chart e φ a b hc he
            exact (isLipschitzDomainAtWith_iff ..).mpr ⟨reflP.trans e, φ, a, b, he', hc'⟩
      · have hθ_ioo : 0 < sectorAngle α (euclid2ToProd.symm p) ∧
            sectorAngle α (euclid2ToProd.symm p) < α :=
          ⟨lt_of_le_of_ne hp0 (Ne.symm hθ0), lt_of_le_of_ne hpα hθα⟩
        rcases hcase with hR_eq | hρ_eq | h0 | hα_eq
        · obtain ⟨e, φ, a, b, hc, he⟩ := chart_outer_arc hρ hR hR_eq hθ_ioo hpS
          exact (isLipschitzDomainAtWith_iff ..).mpr ⟨e, φ, a, b, he, hc⟩
        · obtain ⟨e, φ, a, b, hc, he⟩ := chart_inner_arc hρ hR hρ_eq hθ_ioo hpS
          exact (isLipschitzDomainAtWith_iff ..).mpr ⟨e, φ, a, b, he, hc⟩
        · exact (hθ0 h0).elim
        · exact (hθα hα_eq).elim⟩
  have hLip : IsBoundedLipschitzDomain (annularSector ρ R α : Set R2) :=
    isBoundedLipschitzDomain_of_isLipschitzDomainWith hbd hS_lip
  exact ⟨hne, hLip, hconn, hsc⟩

end Papers.arxiv_2611_07837
