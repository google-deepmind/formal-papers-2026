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

public import Papers.arxiv_2611_07837.StrictRecoveryHelpers
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.SmoothGaussGreen

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.5 (Part 1): Smooth Stress-Tensor Gauss–Green & Oblique FTC Helpers

Algebraic and smooth-analysis building blocks for Proposition 5.8 (`prop:dense_smooth_optimality`):

1. **Stress tensor `S[Z]` and smooth Gauss–Green identity**: for `Z ∈ C²(U)` (`closure Ω ⊆ U`)
   and `u ∈ C²(ℝ²)`,
   `∫_Ω ⟪Z, TD² u⟫ = ∫_{∂*Ω} ⟪S[Z] ν, D^⊥ u⟫ dℋ¹ - ∫_Ω ⟪div S[Z], D^⊥ u⟫`.
2. **Interior PDE & natural boundary condition**:
   - Under `2 ∂_{xy} Z₀ + (∂_{xx} - ∂_{yy}) Z₁ = 0` in `Ω`, `∫_Ω ⟪div S[Z], D^⊥ h⟫ = 0` for all
     `h ∈ W^{1,1}_0(Ω)`.
   - Under `2 Z₀ ν₀ ν₁ + Z₁ (ν₀² - ν₁²) = 0` a.e. on `∂*Ω`,
     `⟪S[Z] ν, D^⊥ u⟫ = ⟪S[Z] ν, ν⟫ * ⟪D^⊥ u, ν⟫` a.e. on `∂*Ω`.
3. **Exact oblique 1D derivative identity**:
   `∂_V (⟪D^⊥ v, V⟫) = ⟪cVec V, TD² v⟫` where `cVec V = ((V₀² - V₁²) / 2, -V₀ V₁)`, plus the
   averaged FTC bound and the 2D oblique-basis norm estimate.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Basic `ℝ²` Regularity & Inner-Product Helpers -/

/-- The `i`-th standard basis vector of `R2`. -/
private abbrev eR2 (i : Fin 2) : R2 := EuclideanSpace.single i (1 : ℝ)

lemma inner_r2_eq (u v : R2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma contDiffOn_coord {U : Set R2} {n : WithTop ℕ∞} {Z : R2 → R2}
    (hZ : ContDiffOn ℝ n Z U) (i : Fin 2) :
    ContDiffOn ℝ n (fun p ↦ Z p i) U := by
  have hproj : ContDiff ℝ n (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff (n := n) _
  exact hproj.comp_contDiffOn hZ

lemma contDiffOn_partialDeriv_one {U : Set R2} (hU : IsOpen U) {Z : R2 → ℝ}
    (hZ : ContDiffOn ℝ 1 Z U) (i : Fin 2) :
    ContDiffOn ℝ 0 (partialDeriv i Z) U := by
  have h1 : ContDiffOn ℝ 0 (fderiv ℝ Z) U := hZ.fderiv_of_isOpen hU (m := 0) (by norm_num)
  have h2 : ContDiff ℝ 0 (ContinuousLinearMap.apply ℝ ℝ (eR2 i)) :=
    ContinuousLinearMap.contDiff (n := 0) _
  exact h2.comp_contDiffOn h1

lemma contDiffOn_partialDeriv {U : Set R2} (hU : IsOpen U) {Z : R2 → ℝ}
    (hZ : ContDiffOn ℝ 2 Z U) (i : Fin 2) :
    ContDiffOn ℝ 1 (partialDeriv i Z) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ Z) U := hZ.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have h2 : ContDiff ℝ 1 (ContinuousLinearMap.apply ℝ ℝ (eR2 i)) :=
    ContinuousLinearMap.contDiff (n := 1) _
  exact h2.comp_contDiffOn h1

lemma contDiff_partialDeriv_of_two {u : R2 → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 2) :
    ContDiff ℝ 1 (partialDeriv i u) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiff ℝ 1 (ContinuousLinearMap.apply ℝ ℝ (eR2 i)) :=
    ContinuousLinearMap.contDiff (n := 1) _
  exact h2.comp h1

lemma continuous_partialDeriv2_of_two {u : R2 → ℝ} (hu : ContDiff ℝ 2 u) (i j : Fin 2) :
    Continuous (partialDeriv2 i j u) := by
  have h1 : ContDiff ℝ 0 (fderiv ℝ (partialDeriv j u)) :=
    (contDiff_partialDeriv_of_two hu j).fderiv_right (m := 0) (by norm_num)
  have h2 : Continuous (ContinuousLinearMap.apply ℝ ℝ (eR2 i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eR2 i)).continuous
  exact h2.comp h1.continuous

lemma continuous_td2Classical_of_two {u : R2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (td2Classical u) := by
  have h00 := continuous_partialDeriv2_of_two hu 0 0
  have h01 := continuous_partialDeriv2_of_two hu 0 1
  have h11 := continuous_partialDeriv2_of_two hu 1 1
  have heq : td2Classical u = fun x ↦
      (2 * partialDeriv2 0 1 u x) • eR2 0 +
      (partialDeriv2 0 0 u x - partialDeriv2 1 1 u x) • eR2 1 := by
    funext x; ext i; fin_cases i <;> simp [td2Classical, eR2]
  rw [heq]
  exact ((h01.const_mul 2).smul continuous_const).add ((h00.sub h11).smul continuous_const)

lemma continuous_perpGradFn_of_two {u : R2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (perpGradFn u) := by
  have h0 := (contDiff_partialDeriv_of_two hu 0).continuous
  have h1 := (contDiff_partialDeriv_of_two hu 1).continuous
  have heq : perpGradFn u = fun x ↦ partialDeriv 1 u x • eR2 0 + (-partialDeriv 0 u x) • eR2 1 := by
    funext x; ext i; fin_cases i <;> simp [perpGradFn_def, eR2]
  rw [heq]
  exact (h1.smul continuous_const).add (h0.neg.smul continuous_const)

private lemma partialDeriv_mul_at {f g : R2 → ℝ} {x : R2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialDeriv i (fun p ↦ f p * g p) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_single_symm_at {f : R2 → ℝ} {x : R2} (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv2 0 1 f x = partialDeriv2 1 0 f x := by
  have hs := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : ∀ i j : Fin 2, partialDeriv2 i j f x =
      fderiv ℝ (fderiv ℝ f) x (eR2 i) (eR2 j) := by
    intro i j
    have hclm := ((ContinuousLinearMap.apply ℝ ℝ (eR2 j)).hasFDerivAt).comp x hfd.hasFDerivAt
    have hf_eq : partialDeriv j f =
        (ContinuousLinearMap.apply ℝ ℝ (eR2 j)) ∘ fderiv ℝ f := rfl
    change fderiv ℝ (partialDeriv j f) x (eR2 i) = _
    rw [hf_eq, hclm.fderiv]; rfl
  rw [hcomp 0 1, hcomp 1 0]
  exact hs.eq _ _

/-! ### 2. Stress Tensor `S[Z]`, Interior PDE, and Natural Boundary Condition -/

/-- Normal traction `S[Z](x) ν` for the symmetric traceless matrix
`S[Z] = [[Z₀, -Z₁], [-Z₁, -Z₀]]`. -/
@[expose]
def stressNormal (Z : R2 → R2) (x ν : R2) : R2 :=
  mkR2 (Z x 0 * ν 0 - Z x 1 * ν 1) (-(Z x 1 * ν 0) - Z x 0 * ν 1)

/-- Divergence `div S[Z](x)` of the symmetric traceless matrix `S[Z] = [[Z₀, -Z₁], [-Z₁, -Z₀]]`. -/
@[expose]
def divS (Z : R2 → R2) (x : R2) : R2 :=
  mkR2 (partialDeriv 0 (fun p ↦ Z p 0) x - partialDeriv 1 (fun p ↦ Z p 1) x)
    (-(partialDeriv 0 (fun p ↦ Z p 1) x) - partialDeriv 1 (fun p ↦ Z p 0) x)

/-- The interior Euler–Lagrange differential operator
`2 ∂_{xy} Z₀ + (∂_{xx} - ∂_{yy}) Z₁` (`\eqref{eq:classical_EL_boundary}`). -/
@[expose]
def smoothELOp (Z : R2 → R2) (x : R2) : ℝ :=
  2 * partialDeriv2 0 1 (fun p ↦ Z p 0) x +
    (partialDeriv2 0 0 (fun p ↦ Z p 1) x - partialDeriv2 1 1 (fun p ↦ Z p 1) x)

/-- The natural boundary operator `2 Z₀ ν₀ ν₁ + Z₁ (ν₀² - ν₁²)`
(`\eqref{eq:classical_EL_boundary}`). -/
@[expose]
def smoothBC (Z : R2 → R2) (x ν : R2) : ℝ :=
  2 * Z x 0 * ν 0 * ν 1 + Z x 1 * (ν 0 ^ 2 - ν 1 ^ 2)

lemma inner_stressNormal_perpVec (Z : R2 → R2) (x ν : R2) :
    ⟪stressNormal Z x ν, perpVec ν⟫_ℝ = smoothBC Z x ν := by
  rw [inner_r2_eq]
  simp only [stressNormal, perpVec_apply_zero, perpVec_apply_one,
    mkR2_apply_zero, mkR2_apply_one, smoothBC]
  ring

lemma inner_decomp_orthonormal (a b ν : R2) (hν : ‖ν‖ = 1) :
    ⟪a, b⟫_ℝ = ⟪a, ν⟫_ℝ * ⟪b, ν⟫_ℝ + ⟪a, perpVec ν⟫_ℝ * ⟪b, perpVec ν⟫_ℝ := by
  have h1 : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq ν
    rw [hν, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  simp only [inner_r2_eq, perpVec_apply_zero, perpVec_apply_one]
  linear_combination (-(a 0 * b 0 + a 1 * b 1)) * h1

lemma inner_stressNormal_eq_normal_of_bc {Z : R2 → R2} {x ν : R2}
    (hν : ‖ν‖ = 1) (hbc : smoothBC Z x ν = 0) (b : R2) :
    ⟪stressNormal Z x ν, b⟫_ℝ = ⟪stressNormal Z x ν, ν⟫_ℝ * ⟪b, ν⟫_ℝ := by
  rw [inner_decomp_orthonormal _ _ ν hν, inner_stressNormal_perpVec, hbc, zero_mul, add_zero]

lemma contDiffOn_divS {U : Set R2} (hU : IsOpen U) {Z : R2 → R2}
    (hZ : ContDiffOn ℝ 2 Z U) : ContDiffOn ℝ 1 (divS Z) U := by
  have h00 := contDiffOn_partialDeriv hU (contDiffOn_coord hZ 0) 0
  have h01 := contDiffOn_partialDeriv hU (contDiffOn_coord hZ 0) 1
  have h10 := contDiffOn_partialDeriv hU (contDiffOn_coord hZ 1) 0
  have h11 := contDiffOn_partialDeriv hU (contDiffOn_coord hZ 1) 1
  have heq : divS Z = fun x ↦
      (partialDeriv 0 (fun p ↦ Z p 0) x - partialDeriv 1 (fun p ↦ Z p 1) x) • eR2 0 +
      (-(partialDeriv 0 (fun p ↦ Z p 1) x) - partialDeriv 1 (fun p ↦ Z p 0) x) • eR2 1 := by
    funext x; ext i; fin_cases i <;> simp [divS, eR2]
  rw [heq]
  exact ((h00.sub h11).smul contDiffOn_const).add ((h10.neg.sub h01).smul contDiffOn_const)

private lemma integrable_surface_mul_outerNormal {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hsub : closure (Ω : Set R2) ⊆ U)
    {f : R2 → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) :
    IntegrableOn (fun y ↦ f y * TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y i)
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)) (μHE[1] : Measure R2) := by
  have hbd_c : IsCompact (closure (Ω : Set R2)) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hfin_s : (μHE[1] : Measure R2)
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)) < ⊤ := by
    have h1 := hΩ.restrict_reducedBoundary_eq_euclideanSurfaceMeasure
    have h2 := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    have h2' : (μHE[1] : Measure R2)
        (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)) =
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set R2)) Set.univ := by
      have := congrArg (fun m ↦ m Set.univ) h1
      simpa only [Measure.restrict_apply_univ, show 2 - 1 = 1 from rfl] using this
    rw [h2', TauCeti.PDE.euclideanSurfaceMeasure_univ]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_apply isClosed_frontier.measurableSet, Set.inter_self] at h2
    simpa only [show 2 - 1 = 1 from rfl] using h2
  have hmeas_rb : MeasurableSet (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)) :=
    TauCeti.measurableSet_reducedBoundary
  obtain ⟨M, hM⟩ := hbd_c.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  have hsub_cl : TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2) ⊆
      closure (Ω : Set R2) := fun _ hy ↦
    frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy)
  have hmeas_f : AEStronglyMeasurable (fun y ↦
      f y * TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y i)
      ((μHE[1] : Measure R2).restrict
        (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2))) := by
    refine AEStronglyMeasurable.mul
      ((hf.continuousOn.mono (hsub_cl.trans hsub)).aestronglyMeasurable hmeas_rb) ?_
    have hm := (EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_lipschitzOutwardNormal (Ω : Set R2))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hmeas_rb] with y hy
    simp [lipschitzOutwardNormal_def, TauCeti.outerNormalBorel_of_mem hy]
  have : IsFiniteMeasure ((μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2))) := ⟨by simpa using hfin_s⟩
  refine (integrable_const (max M 0)).mono' hmeas_f ?_
  filter_upwards [ae_restrict_mem hmeas_rb] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  have hf_le : |f y| ≤ max M 0 := (hM y (hsub_cl hy)).trans (le_max_left _ _)
  have hν_le : |TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y i| ≤ 1 := by
    have hnorm : ‖TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y‖ ≤ 1 := by
      have := norm_lipschitzOutwardNormal_le_one (Ω : Set R2) y
      simpa [lipschitzOutwardNormal_def, TauCeti.outerNormalBorel_of_mem hy] using this
    exact (PiLp.norm_apply_le _ i).trans hnorm
  calc |f y| * |TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y i|
      ≤ max M 0 * 1 := mul_le_mul hf_le hν_le (abs_nonneg _) (le_max_right _ _)
    _ = max M 0 := mul_one _

/-- **Smooth stress-tensor Gauss–Green identity**: for `Z ∈ C²(U)` (`closure Ω ⊆ U`) and
`u ∈ C²(ℝ²)`,
`∫_Ω ⟪Z, TD² u⟫ = ∫_{∂*Ω} ⟪S[Z] ν, D^⊥ u⟫ dμHE[1] - ∫_Ω ⟪div S[Z], D^⊥ u⟫`. -/
theorem smooth_inner_td2_eq_surface_sub_divS {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U)
    {u : R2 → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ x in (Ω : Set R2), ⟪Z x, td2Classical u x⟫_ℝ =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
        ⟪stressNormal Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y),
          perpGradFn u y⟫_ℝ ∂(μHE[1] : Measure R2) -
      ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn u x⟫_ℝ := by
  let Z0 : R2 → ℝ := fun p ↦ Z p 0
  let Z1 : R2 → ℝ := fun p ↦ Z p 1
  have hZ0 : ContDiffOn ℝ 1 Z0 U := (contDiffOn_coord hZ 0).of_le (by norm_num)
  have hZ1 : ContDiffOn ℝ 1 Z1 U := (contDiffOn_coord hZ 1).of_le (by norm_num)
  have hu0 : ContDiff ℝ 1 (partialDeriv 0 u) := contDiff_partialDeriv_of_two hu 0
  have hu1 : ContDiff ℝ 1 (partialDeriv 1 u) := contDiff_partialDeriv_of_two hu 1
  have hF0 : ContDiffOn ℝ 1 (fun p ↦ Z0 p * partialDeriv 1 u p + Z1 p * partialDeriv 0 u p) U :=
    (hZ0.mul hu1.contDiffOn).add (hZ1.mul hu0.contDiffOn)
  have hF1 : ContDiffOn ℝ 1 (fun p ↦ -(Z1 p * partialDeriv 1 u p) + Z0 p * partialDeriv 0 u p) U :=
    ((hZ1.mul hu1.contDiffOn).neg).add (hZ0.mul hu0.contDiffOn)
  have hg0 := hΩ.integral_fderiv_single_eq_integral_outerNormal hU hsub hF0 0
  have hg1 := hΩ.integral_fderiv_single_eq_integral_outerNormal hU hsub hF1 1
  have hdiv_pt : ∀ x ∈ (Ω : Set R2),
      partialDeriv 0 (fun p ↦ Z0 p * partialDeriv 1 u p + Z1 p * partialDeriv 0 u p) x +
      partialDeriv 1 (fun p ↦ -(Z1 p * partialDeriv 1 u p) + Z0 p * partialDeriv 0 u p) x =
      ⟪Z x, td2Classical u x⟫_ℝ + ⟪divS Z x, perpGradFn u x⟫_ℝ := fun x hx ↦ by
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hZ0d : DifferentiableAt ℝ Z0 x :=
      (hZ0.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hZ1d : DifferentiableAt ℝ Z1 x :=
      (hZ1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hu0d : DifferentiableAt ℝ (partialDeriv 0 u) x := hu0.differentiable one_ne_zero x
    have hu1d : DifferentiableAt ℝ (partialDeriv 1 u) x := hu1.differentiable one_ne_zero x
    have hsym : partialDeriv2 1 0 u x = partialDeriv2 0 1 u x :=
      (fderiv_single_symm_at hu.contDiffAt).symm
    have h0a := partialDeriv_mul_at hZ0d hu1d 0
    have h0b := partialDeriv_mul_at hZ1d hu0d 0
    have h1a := partialDeriv_mul_at hZ1d hu1d 1
    have h1b := partialDeriv_mul_at hZ0d hu0d 1
    have hp0 : partialDeriv 0 (fun p ↦ Z0 p * partialDeriv 1 u p + Z1 p * partialDeriv 0 u p) x =
        partialDeriv 0 (fun p ↦ Z0 p * partialDeriv 1 u p) x +
        partialDeriv 0 (fun p ↦ Z1 p * partialDeriv 0 u p) x := by
      have hfd1 := (hZ0d.mul hu1d).hasFDerivAt
      have hfd2 := (hZ1d.mul hu0d).hasFDerivAt
      have ha : fderiv ℝ (fun p ↦ Z0 p * partialDeriv 1 u p + Z1 p * partialDeriv 0 u p) x =
          fderiv ℝ (fun p ↦ Z0 p * partialDeriv 1 u p) x +
          fderiv ℝ (fun p ↦ Z1 p * partialDeriv 0 u p) x := (hfd1.add hfd2).fderiv
      rw [partialDeriv, ha, add_apply]; rfl
    have hp1 : partialDeriv 1 (fun p ↦ -(Z1 p * partialDeriv 1 u p) + Z0 p * partialDeriv 0 u p) x =
        -partialDeriv 1 (fun p ↦ Z1 p * partialDeriv 1 u p) x +
        partialDeriv 1 (fun p ↦ Z0 p * partialDeriv 0 u p) x := by
      have hfd1 := (hZ1d.mul hu1d).hasFDerivAt.neg
      have hfd2 := (hZ0d.mul hu0d).hasFDerivAt
      have ha : fderiv ℝ (fun p ↦ -(Z1 p * partialDeriv 1 u p) + Z0 p * partialDeriv 0 u p) x =
          -(fderiv ℝ (fun p ↦ Z1 p * partialDeriv 1 u p) x) +
          fderiv ℝ (fun p ↦ Z0 p * partialDeriv 0 u p) x := (hfd1.add hfd2).fderiv
      rw [partialDeriv, ha, add_apply, neg_apply]; rfl
    rw [hp0, hp1, h0a, h0b, h1a, h1b, inner_r2_eq, inner_r2_eq]
    simp only [td2Classical, divS, perpGradFn_def, mkR2_apply_zero, mkR2_apply_one, Z0, Z1]
    change _ = _
    have hsym' : partialDeriv 1 (partialDeriv 0 u) x = partialDeriv 0 (partialDeriv 1 u) x := hsym
    simp only [partialDeriv2, partialDeriv] at hsym' ⊢
    rw [hsym']
    ring
  have hbd_c : IsCompact (closure (Ω : Set R2)) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hpd_int : ∀ (f : R2 → ℝ), ContDiffOn ℝ 1 f U → ∀ i : Fin 2,
      IntegrableOn (partialDeriv i f) (Ω : Set R2) volume := fun f hf i ↦
    (((contDiffOn_partialDeriv_one hU hf i).continuousOn.mono hsub).integrableOn_compact
      hbd_c).mono_set subset_closure
  have hint_Ztd2 : IntegrableOn (fun x ↦ ⟪Z x, td2Classical u x⟫_ℝ) (Ω : Set R2) volume :=
    (((hZ.continuousOn.mono hsub).inner (continuous_td2Classical_of_two hu).continuousOn)
      |>.integrableOn_compact hbd_c).mono_set subset_closure
  have hint_divS : IntegrableOn (fun x ↦ ⟪divS Z x, perpGradFn u x⟫_ℝ) (Ω : Set R2) volume :=
    ((((contDiffOn_divS hU hZ).continuousOn.mono hsub).inner
      (continuous_perpGradFn_of_two hu).continuousOn)
      |>.integrableOn_compact hbd_c).mono_set subset_closure
  have hvol_eq :
      (∫ x in (Ω : Set R2), ⟪Z x, td2Classical u x⟫_ℝ) +
        (∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn u x⟫_ℝ) =
      (∫ x in (Ω : Set R2), partialDeriv 0
          (fun p ↦ Z0 p * partialDeriv 1 u p + Z1 p * partialDeriv 0 u p) x) +
        (∫ x in (Ω : Set R2), partialDeriv 1
          (fun p ↦ -(Z1 p * partialDeriv 1 u p) + Z0 p * partialDeriv 0 u p) x) := by
    rw [← integral_add hint_Ztd2 hint_divS, ← integral_add (hpd_int _ hF0 0) (hpd_int _ hF1 1)]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ (hdiv_pt x hx).symm
  have hsurf_eq :
      (∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
          (Z0 y * partialDeriv 1 u y + Z1 y * partialDeriv 0 u y) *
            TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y 0 ∂(μHE[1] : Measure R2)) +
        (∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
          (-(Z1 y * partialDeriv 1 u y) + Z0 y * partialDeriv 0 u y) *
            TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y 1 ∂(μHE[1] : Measure R2)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
        ⟪stressNormal Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y),
          perpGradFn u y⟫_ℝ ∂(μHE[1] : Measure R2) := by
    rw [← integral_add (integrable_surface_mul_outerNormal hΩ hsub hF0 0)
      (integrable_surface_mul_outerNormal hΩ hsub hF1 1)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [inner_r2_eq]
    simp only [stressNormal, perpGradFn_def, mkR2_apply_zero, mkR2_apply_one, Z0, Z1]
    ring
  change (∫ x in (Ω : Set R2), partialDeriv 0
      (fun p ↦ Z0 p * partialDeriv 1 u p + Z1 p * partialDeriv 0 u p) x) = _ at hg0
  change (∫ x in (Ω : Set R2), partialDeriv 1
      (fun p ↦ -(Z1 p * partialDeriv 1 u p) + Z0 p * partialDeriv 0 u p) x) = _ at hg1
  linarith [hvol_eq, hg0, hg1, hsurf_eq]

private lemma perpGrad_ofTestFunction_ae' {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) :
    perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) =ᵐ[volume.restrict (Ω : Set R2)]
      perpGradFn (φ : R2 → ℝ) := by
  have hg := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 φ
  filter_upwards [hg] with x hx
  have hgx : W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 φ) x = gradient (φ : R2 → ℝ) x := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact hx
  rw [perpGrad_def, hgx, perpGradFn_def]
  ext i
  fin_cases i
  · change (perpVec (gradient (φ : R2 → ℝ) x)) 0 =
        (mkR2 (partialDeriv 1 (φ : R2 → ℝ) x) (-partialDeriv 0 (φ : R2 → ℝ) x)) 0
    rw [perpVec_apply_zero, mkR2_apply_zero, partialDeriv, gradient]
    have h1 := EuclideanSpace.inner_single_right (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ)
      ((InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ (φ : R2 → ℝ) x))
    simp only [starRingEnd_apply, star_trivial, one_mul] at h1
    rw [← h1, real_inner_comm]
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  · change (perpVec (gradient (φ : R2 → ℝ) x)) 1 =
        (mkR2 (partialDeriv 1 (φ : R2 → ℝ) x) (-partialDeriv 0 (φ : R2 → ℝ) x)) 1
    rw [perpVec_apply_one, mkR2_apply_one, partialDeriv, gradient]
    congr 1
    have h0 := EuclideanSpace.inner_single_right (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)
      ((InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ (φ : R2 → ℝ) x))
    simp only [starRingEnd_apply, star_trivial, one_mul] at h0
    rw [← h0, real_inner_comm]
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply

/-- Under the interior PDE `smoothELOp Z = 0` on `Ω`, `div S[Z]` is orthogonal to `D^⊥ h`
for every `h ∈ W^{1,1}_0(Ω)`. -/
theorem integral_inner_divS_perpGrad_eq_zero {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U)
    (hpde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0)
    {h : W1p volume Ω 1} (hh : h ∈ w1p0Submodule volume Ω 1) :
    ∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ = 0 := by
  have hbd_c : IsCompact (closure (Ω : Set R2)) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hdiv_c : ContinuousOn (divS Z) U := (contDiffOn_divS hU hZ).continuousOn
  obtain ⟨M, hM⟩ := hbd_c.exists_bound_of_continuousOn (hdiv_c.mono hsub)
  have hMnn : 0 ≤ max M 0 := le_max_right _ _
  have htest : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set R2),
        ⟪divS Z x, perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) x⟫_ℝ = 0 := fun φ ↦ by
    have hD0 : ContDiffOn ℝ 1 (fun p ↦ divS Z p 0) U :=
      contDiffOn_coord (contDiffOn_divS hU hZ) 0
    have hD1 : ContDiffOn ℝ 1 (fun p ↦ divS Z p 1) U :=
      contDiffOn_coord (contDiffOn_divS hU hZ) 1
    have hφ1 : ContDiff ℝ 1 (φ : R2 → ℝ) :=
      φ.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have hb0 := hΩ.integral_fderiv_mul_add_single_eq_integral_outerNormal hU hsub
      hD0 hφ1.contDiffOn 1
    have hb1 := hΩ.integral_fderiv_mul_add_single_eq_integral_outerNormal hU hsub
      hD1 hφ1.contDiffOn 0
    have hz_bd : ∀ (f : R2 → ℝ) (i : Fin 2),
        ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
          f y * (φ : R2 → ℝ) y *
            TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y i
          ∂(μHE[1] : Measure R2) = 0 := fun f i ↦
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        have hfr := TauCeti.reducedBoundary_subset_frontier hy
        have hnot : y ∉ (Ω : Set R2) := fun hm ↦ hfr.2 (by rwa [Ω.isOpen.interior_eq])
        have hφ0 : (φ : R2 → ℝ) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hnot (φ.tsupport_subset ht)
        simp [hφ0]
    rw [hz_bd _ 1] at hb0
    rw [hz_bd _ 0] at hb1
    have hint_term : ∀ (f : R2 → ℝ) (i : Fin 2), ContDiffOn ℝ 1 f U →
        IntegrableOn (fun x ↦ f x * partialDeriv i (φ : R2 → ℝ) x) (Ω : Set R2) volume ∧
        IntegrableOn (fun x ↦ partialDeriv i f x * (φ : R2 → ℝ) x) (Ω : Set R2) volume :=
      fun f i hf ↦ by
        have hc_pf : Continuous (partialDeriv i (φ : R2 → ℝ)) :=
          (contDiff_partialDeriv_of_two
            (φ.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) i).continuous
        have hc_df : ContinuousOn (partialDeriv i f) U :=
          (contDiffOn_partialDeriv_one hU hf i).continuousOn
        constructor
        · exact (((hf.continuousOn.mono hsub).mul hc_pf.continuousOn).integrableOn_compact
            hbd_c).mono_set subset_closure
        · exact (((hc_df.mono hsub).mul φ.continuous.continuousOn).integrableOn_compact
            hbd_c).mono_set subset_closure
    obtain ⟨h0a, h0b⟩ := hint_term (fun p ↦ divS Z p 0) 1 hD0
    obtain ⟨h1a, h1b⟩ := hint_term (fun p ↦ divS Z p 1) 0 hD1
    have h0eq : ∫ x in (Ω : Set R2), divS Z x 0 * partialDeriv 1 (φ : R2 → ℝ) x =
        -∫ x in (Ω : Set R2), partialDeriv 1 (fun p ↦ divS Z p 0) x * (φ : R2 → ℝ) x := by
      have hadd := integral_add h0b h0a
      have hb0' : ∫ x in (Ω : Set R2),
          (partialDeriv 1 (fun p ↦ divS Z p 0) x * (φ : R2 → ℝ) x +
            divS Z x 0 * partialDeriv 1 (φ : R2 → ℝ) x) = 0 := hb0
      linarith
    have h1eq : ∫ x in (Ω : Set R2), divS Z x 1 * partialDeriv 0 (φ : R2 → ℝ) x =
        -∫ x in (Ω : Set R2), partialDeriv 0 (fun p ↦ divS Z p 1) x * (φ : R2 → ℝ) x := by
      have hadd := integral_add h1b h1a
      have hb1' : ∫ x in (Ω : Set R2),
          (partialDeriv 0 (fun p ↦ divS Z p 1) x * (φ : R2 → ℝ) x +
            divS Z x 1 * partialDeriv 0 (φ : R2 → ℝ) x) = 0 := hb1
      linarith
    have hdiv_ibp : ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (φ : R2 → ℝ) x⟫_ℝ = 0 := by
      have hsum_eq :
          ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (φ : R2 → ℝ) x⟫_ℝ =
          (∫ x in (Ω : Set R2), divS Z x 0 * partialDeriv 1 (φ : R2 → ℝ) x) -
            (∫ x in (Ω : Set R2), divS Z x 1 * partialDeriv 0 (φ : R2 → ℝ) x) := by
        rw [← integral_sub h0a h1a]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [inner_r2_eq]; simp only [perpGradFn_def, mkR2_apply_zero, mkR2_apply_one]; ring
      rw [hsum_eq, h0eq, h1eq]
      have hcomb :
          -(∫ x in (Ω : Set R2), partialDeriv 1 (fun p ↦ divS Z p 0) x * (φ : R2 → ℝ) x) -
            -(∫ x in (Ω : Set R2), partialDeriv 0 (fun p ↦ divS Z p 1) x * (φ : R2 → ℝ) x) =
          ∫ x in (Ω : Set R2), (partialDeriv 0 (fun p ↦ divS Z p 1) x -
              partialDeriv 1 (fun p ↦ divS Z p 0) x) * (φ : R2 → ℝ) x := by
        rw [show (fun x ↦ (partialDeriv 0 (fun p ↦ divS Z p 1) x -
            partialDeriv 1 (fun p ↦ divS Z p 0) x) * (φ : R2 → ℝ) x) =
          fun x ↦ partialDeriv 0 (fun p ↦ divS Z p 1) x * (φ : R2 → ℝ) x -
            partialDeriv 1 (fun p ↦ divS Z p 0) x * (φ : R2 → ℝ) x by funext x; ring]
        rw [integral_sub h1b h0b]; ring
      rw [hcomb]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hxU : x ∈ U := hsub (subset_closure hx)
      have hZ0_at : ContDiffAt ℝ 2 (fun p ↦ Z p 0) x :=
        (contDiffOn_coord hZ 0).contDiffAt (hU.mem_nhds hxU)
      have hd00 := ((contDiffOn_partialDeriv hU (contDiffOn_coord hZ 0) 0).contDiffAt
        (hU.mem_nhds hxU)).differentiableAt one_ne_zero
      have hd01 := ((contDiffOn_partialDeriv hU (contDiffOn_coord hZ 0) 1).contDiffAt
        (hU.mem_nhds hxU)).differentiableAt one_ne_zero
      have hd10 := ((contDiffOn_partialDeriv hU (contDiffOn_coord hZ 1) 0).contDiffAt
        (hU.mem_nhds hxU)).differentiableAt one_ne_zero
      have hd11 := ((contDiffOn_partialDeriv hU (contDiffOn_coord hZ 1) 1).contDiffAt
        (hU.mem_nhds hxU)).differentiableAt one_ne_zero
      have hsym0 : partialDeriv2 1 0 (fun p ↦ Z p 0) x = partialDeriv2 0 1 (fun p ↦ Z p 0) x :=
        (fderiv_single_symm_at hZ0_at).symm
      have hp0 : partialDeriv 0 (fun p ↦ divS Z p 1) x =
          -partialDeriv2 0 0 (fun p ↦ Z p 1) x - partialDeriv2 0 1 (fun p ↦ Z p 0) x := by
        have hfun : (fun p ↦ divS Z p 1) =
            fun p ↦ -(partialDeriv 0 (fun q ↦ Z q 1) p) - partialDeriv 1 (fun q ↦ Z q 0) p := by
          funext p; simp [divS]
        have ha : fderiv ℝ (fun p ↦ -(partialDeriv 0 (fun q ↦ Z q 1) p) -
            partialDeriv 1 (fun q ↦ Z q 0) p) x =
            -(fderiv ℝ (partialDeriv 0 (fun q ↦ Z q 1)) x) -
            fderiv ℝ (partialDeriv 1 (fun q ↦ Z q 0)) x :=
          (hd10.hasFDerivAt.neg.sub hd01.hasFDerivAt).fderiv
        rw [hfun, partialDeriv, ha, sub_apply, neg_apply]; rfl
      have hp1 : partialDeriv 1 (fun p ↦ divS Z p 0) x =
          partialDeriv2 1 0 (fun p ↦ Z p 0) x - partialDeriv2 1 1 (fun p ↦ Z p 1) x := by
        have hfun : (fun p ↦ divS Z p 0) =
            fun p ↦ partialDeriv 0 (fun q ↦ Z q 0) p - partialDeriv 1 (fun q ↦ Z q 1) p := by
          funext p; simp [divS]
        have ha : fderiv ℝ (fun p ↦ partialDeriv 0 (fun q ↦ Z q 0) p -
            partialDeriv 1 (fun q ↦ Z q 1) p) x =
            fderiv ℝ (partialDeriv 0 (fun q ↦ Z q 0)) x -
            fderiv ℝ (partialDeriv 1 (fun q ↦ Z q 1)) x :=
          (hd00.hasFDerivAt.sub hd11.hasFDerivAt).fderiv
        rw [hfun, partialDeriv, ha, sub_apply]; rfl
      have hval : partialDeriv 0 (fun p ↦ divS Z p 1) x -
          partialDeriv 1 (fun p ↦ divS Z p 0) x = -smoothELOp Z x := by
        rw [hp0, hp1, hsym0, smoothELOp]; ring
      rw [hval, hpde x hx, neg_zero, zero_mul]
    refine (integral_congr_ae ?_).trans hdiv_ibp
    filter_upwards [perpGrad_ofTestFunction_ae' φ] with x hx
    rw [hx]
  have hpg_int : ∀ w : W1p volume Ω 1,
      Integrable (perpGrad Ω w) (volume.restrict (Ω : Set R2)) := fun w ↦
    integrableOn_perpGrad Ω w
  have hpg_norm : ∀ w : W1p volume Ω 1,
      ∫ x in (Ω : Set R2), ‖perpGrad Ω w x‖ ≤ ‖w‖ := fun w ↦ by
    have heq : ∫ x in (Ω : Set R2), ‖perpGrad Ω w x‖ =
        ∫ x in (Ω : Set R2), ‖W1p.gradient w x‖ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [perpGrad_def, norm_perpVec])
    rw [heq]
    have hn : ∫ x in (Ω : Set R2), ‖W1p.gradient w x‖ = ‖W1p.gradient w‖ :=
      (L1.norm_eq_integral_norm _).symm
    rw [hn]
    exact W1p.norm_gradient_le w
  have hi : ∀ w : W1p volume Ω 1,
      IntegrableOn (fun x ↦ ⟪divS Z x, perpGrad Ω w x⟫_ℝ) (Ω : Set R2) volume := fun w ↦ by
    refine ((hpg_int w).norm.const_mul (max M 0)).mono' ?_ ?_
    · exact (((hdiv_c.mono hsub).mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet).inner (hpg_int w).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x (subset_closure hx)).trans (le_max_left _ _))
          (norm_nonneg _))
  have hbound : ∀ w : W1p volume Ω 1,
      |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω w x⟫_ℝ| ≤ max M 0 * ‖w‖ := fun w ↦ by
    calc |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω w x⟫_ℝ|
        ≤ ∫ x in (Ω : Set R2), |⟪divS Z x, perpGrad Ω w x⟫_ℝ| := abs_integral_le_integral_abs
      _ ≤ ∫ x in (Ω : Set R2), max M 0 * ‖perpGrad Ω w x‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((hpg_int w).norm.const_mul (max M 0)) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hM x (subset_closure hx)).trans (le_max_left _ _))
              (norm_nonneg _))
      _ = max M 0 * ∫ x in (Ω : Set R2), ‖perpGrad Ω w x‖ := integral_const_mul _ _
      _ ≤ max M 0 * ‖w‖ := mul_le_mul_of_nonneg_left (hpg_norm w) hMnn
  have hcl : h ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 1)) := by
    have hset : IsClosed {w : W1p volume Ω 1 |
        w ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 1))} := isClosed_closure
    exact TauCeti.w1p0Submodule_subset_of_isClosed hset
      (fun φ ↦ subset_closure ⟨φ, rfl⟩) hh
  rw [Metric.mem_closure_iff] at hcl
  by_contra hne
  have hpos : 0 < |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ| := abs_pos.mpr hne
  set ε : ℝ := |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ| / (max M 0 + 1)
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := hcl ε (div_pos hpos (by linarith))
  have hsub_eq : ∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ =
      ∫ x in (Ω : Set R2),
        ⟪divS Z x, perpGrad Ω (h - W1p.ofTestFunctionₗ volume Ω 1 φ) x⟫_ℝ := by
    have hdiff : W1p.gradient (h - W1p.ofTestFunctionₗ volume Ω 1 φ) =
        W1p.gradient h - W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 φ) := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    have heq_ae : ∫ x in (Ω : Set R2),
          ⟪divS Z x, perpGrad Ω (h - W1p.ofTestFunctionₗ volume Ω 1 φ) x⟫_ℝ =
        (∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ) -
          (∫ x in (Ω : Set R2),
            ⟪divS Z x, perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) x⟫_ℝ) := by
      rw [← integral_sub (hi h) (hi _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient h)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 φ))] with x hx
      rw [perpGrad_def, hdiff, hx, Pi.sub_apply]
      have : perpVec (W1p.gradient h x - W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 φ) x) =
          perpGrad Ω h x - perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) x := by
        ext i
        fin_cases i
        · change (perpVec (W1p.gradient h x -
              W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 φ) x)) 0 =
            (perpGrad Ω h x) 0 - (perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) x) 0
          simp only [perpGrad_def, perpVec_apply_zero, PiLp.sub_apply]
        · change (perpVec (W1p.gradient h x -
              W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 φ) x)) 1 =
            (perpGrad Ω h x) 1 - (perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) x) 1
          simp only [perpGrad_def, perpVec_apply_one, PiLp.sub_apply]
          ring
      rw [this, inner_sub_right]
    rw [heq_ae, htest φ, sub_zero]
  have hlt : |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ| <
      |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ| := by
    calc |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ|
        = |∫ x in (Ω : Set R2),
            ⟪divS Z x, perpGrad Ω (h - W1p.ofTestFunctionₗ volume Ω 1 φ) x⟫_ℝ| := by
          rw [hsub_eq]
      _ ≤ max M 0 * ‖h - W1p.ofTestFunctionₗ volume Ω 1 φ‖ := hbound _
      _ ≤ (max M 0 + 1) * ‖h - W1p.ofTestFunctionₗ volume Ω 1 φ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (max M 0 + 1) * ε := by
          rw [← dist_eq_norm]
          exact mul_lt_mul_of_pos_left hdist (by linarith)
      _ = |∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω h x⟫_ℝ| := by
          dsimp only [ε]; field_simp [show (max M 0 + 1 : ℝ) ≠ 0 by linarith]
  exact lt_irrefl _ hlt

/-! ### 3. Exact Oblique 1D Derivative Identity & Basis Norm Estimate -/

/-- Dual coefficient vector `c(V) = ((V₀² - V₁²) / 2, -V₀ V₁)` satisfying
`∂_V (⟪D^⊥ v, V⟫) = ⟪c(V), TD² v⟫`. -/
@[expose]
def obliqueCoeff (V : R2) : R2 :=
  mkR2 ((V 0 ^ 2 - V 1 ^ 2) / 2) (-(V 0 * V 1))

lemma norm_obliqueCoeff (V : R2) : ‖obliqueCoeff V‖ = ‖V‖ ^ 2 / 2 := by
  have hsq : ‖obliqueCoeff V‖ ^ 2 = (‖V‖ ^ 2 / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [obliqueCoeff, mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (obliqueCoeff V), norm_nonneg V, sq_nonneg ‖V‖]

/-- **Exact oblique derivative identity**: for any `v ∈ C²(ℝ²)` and `V ∈ ℝ²`,
`d/dτ ⟪D^⊥ v(p + τ V), V⟫ = ⟪obliqueCoeff V, TD² v(p + τ V)⟫`. -/
lemma hasDerivAt_inner_perpGrad_oblique {v : R2 → ℝ} (hv : ContDiff ℝ 2 v) (p V : R2) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪perpGradFn v (p + s • V), V⟫_ℝ)
      ⟪obliqueCoeff V, td2Classical v (p + τ • V)⟫_ℝ τ := by
  have hv0 : ContDiff ℝ 1 (partialDeriv 0 v) := contDiff_partialDeriv_of_two hv 0
  have hv1 : ContDiff ℝ 1 (partialDeriv 1 v) := contDiff_partialDeriv_of_two hv 1
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • V) V τ := by
    simpa using (hasDerivAt_id τ).smul_const V |>.const_add p
  have hd0 : HasDerivAt (fun s : ℝ ↦ partialDeriv 0 v (p + s • V))
      (fderiv ℝ (partialDeriv 0 v) (p + τ • V) V) τ :=
    (hv0.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt τ hline
  have hd1 : HasDerivAt (fun s : ℝ ↦ partialDeriv 1 v (p + s • V))
      (fderiv ℝ (partialDeriv 1 v) (p + τ • V) V) τ :=
    (hv1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt τ hline
  have hcomb : HasDerivAt (fun s : ℝ ↦ ⟪perpGradFn v (p + s • V), V⟫_ℝ)
      (fderiv ℝ (partialDeriv 1 v) (p + τ • V) V * V 0 -
        fderiv ℝ (partialDeriv 0 v) (p + τ • V) V * V 1) τ := by
    have heq : (fun s : ℝ ↦ ⟪perpGradFn v (p + s • V), V⟫_ℝ) =
        fun s : ℝ ↦ partialDeriv 1 v (p + s • V) * V 0 -
          partialDeriv 0 v (p + s • V) * V 1 := by
      funext s; rw [inner_r2_eq]; simp only [perpGradFn_def, mkR2_apply_zero, mkR2_apply_one]; ring
    rw [heq]
    exact (hd1.mul_const (V 0)).sub (hd0.mul_const (V 1))
  convert hcomb using 1
  have hVexp : V = V 0 • eR2 0 + V 1 • eR2 1 := by
    ext i; fin_cases i <;> simp [eR2]
  have hsym : partialDeriv2 1 0 v (p + τ • V) = partialDeriv2 0 1 v (p + τ • V) :=
    (fderiv_single_symm_at hv.contDiffAt).symm
  have hrhs : fderiv ℝ (partialDeriv 1 v) (p + τ • V) V * V 0 -
      fderiv ℝ (partialDeriv 0 v) (p + τ • V) V * V 1 =
      (V 0 * partialDeriv2 0 1 v (p + τ • V) + V 1 * partialDeriv2 1 1 v (p + τ • V)) * V 0 -
      (V 0 * partialDeriv2 0 0 v (p + τ • V) + V 1 * partialDeriv2 1 0 v (p + τ • V)) * V 1 := by
    have h1 : fderiv ℝ (partialDeriv 1 v) (p + τ • V) V =
        V 0 * partialDeriv2 0 1 v (p + τ • V) + V 1 * partialDeriv2 1 1 v (p + τ • V) := by
      have := congrArg (fderiv ℝ (partialDeriv 1 v) (p + τ • V)) hVexp
      simpa only [map_add, map_smul, smul_eq_mul, partialDeriv2, eR2] using this
    have h0 : fderiv ℝ (partialDeriv 0 v) (p + τ • V) V =
        V 0 * partialDeriv2 0 0 v (p + τ • V) + V 1 * partialDeriv2 1 0 v (p + τ • V) := by
      have := congrArg (fderiv ℝ (partialDeriv 0 v) (p + τ • V)) hVexp
      simpa only [map_add, map_smul, smul_eq_mul, partialDeriv2, eR2] using this
    rw [h1, h0]
  rw [hrhs, hsym, inner_r2_eq]
  simp only [obliqueCoeff, td2Classical, mkR2_apply_zero, mkR2_apply_one]
  ring

/-- Averaged 1D FTC bound along an oblique ray `τ ↦ p + τ V` (`0 < ρ`). -/
lemma abs_inner_perpGrad_le_avg_strip {v : R2 → ℝ} (hv : ContDiff ℝ 2 v)
    (p V : R2) {ρ : ℝ} (hρ : 0 < ρ) :
    |⟪perpGradFn v p, V⟫_ℝ| ≤
      (1 / ρ) * (∫ r in (0 : ℝ)..ρ, |⟪perpGradFn v (p + r • V), V⟫_ℝ|) +
      (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖ := by
  have hline_c : Continuous (fun s : ℝ ↦ p + s • V) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_g : Continuous (fun s : ℝ ↦ ⟪perpGradFn v (p + s • V), V⟫_ℝ) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_inner_perpGrad_oblique hv p V s).continuousAt
  have hcont_d : Continuous (fun s : ℝ ↦ ⟪obliqueCoeff V, td2Classical v (p + s • V)⟫_ℝ) :=
    continuous_const.inner ((continuous_td2Classical_of_two hv).comp hline_c)
  have hcont_n : Continuous (fun s : ℝ ↦ ‖td2Classical v (p + s • V)‖) :=
    continuous_norm.comp ((continuous_td2Classical_of_two hv).comp hline_c)
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) ρ,
      |⟪perpGradFn v p, V⟫_ℝ| ≤
        |⟪perpGradFn v (p + r • V), V⟫_ℝ| +
        (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖ := fun r hr ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_inner_perpGrad_oblique hv p V τ)
      (hcont_d.intervalIntegrable 0 r)
    simp only [zero_smul, add_zero] at hftc
    have h1 : |⟪perpGradFn v p, V⟫_ℝ| ≤
        |⟪perpGradFn v (p + r • V), V⟫_ℝ| +
        |∫ τ in (0 : ℝ)..r, ⟪obliqueCoeff V, td2Classical v (p + τ • V)⟫_ℝ| := by
      rw [hftc]
      have htri := abs_sub ⟪perpGradFn v (p + r • V), V⟫_ℝ
        (⟪perpGradFn v (p + r • V), V⟫_ℝ - ⟪perpGradFn v p, V⟫_ℝ)
      have heq : ⟪perpGradFn v (p + r • V), V⟫_ℝ -
          (⟪perpGradFn v (p + r • V), V⟫_ℝ - ⟪perpGradFn v p, V⟫_ℝ) =
          ⟪perpGradFn v p, V⟫_ℝ := by ring
      rwa [heq] at htri
    have h2 : |∫ τ in (0 : ℝ)..r, ⟪obliqueCoeff V, td2Classical v (p + τ • V)⟫_ℝ| ≤
        (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..r, ‖td2Classical v (p + τ • V)‖ := by
      calc |∫ τ in (0 : ℝ)..r, ⟪obliqueCoeff V, td2Classical v (p + τ • V)⟫_ℝ|
          ≤ ∫ τ in (0 : ℝ)..r, |⟪obliqueCoeff V, td2Classical v (p + τ • V)⟫_ℝ| :=
            intervalIntegral.abs_integral_le_integral_abs hr.1
        _ ≤ ∫ τ in (0 : ℝ)..r, (‖V‖ ^ 2 / 2) * ‖td2Classical v (p + τ • V)‖ := by
            refine intervalIntegral.integral_mono_on hr.1
              (hcont_d.abs.intervalIntegrable 0 r)
              ((hcont_n.const_mul _).intervalIntegrable 0 r) fun τ _ ↦ ?_
            rw [← norm_obliqueCoeff V]
            exact abs_real_inner_le_norm _ _
        _ = (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..r, ‖td2Classical v (p + τ • V)‖ :=
            intervalIntegral.integral_const_mul _ _
    have h3 : ∫ τ in (0 : ℝ)..r, ‖td2Classical v (p + τ • V)‖ ≤
        ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_n.intervalIntegrable (μ := volume) 0 r)
        (hcont_n.intervalIntegrable (μ := volume) r ρ)
      have hnn : 0 ≤ ∫ τ in r..ρ, ‖td2Classical v (p + τ • V)‖ :=
        intervalIntegral.integral_nonneg hr.2 fun _ _ ↦ norm_nonneg _
      linarith
    nlinarith [sq_nonneg ‖V‖]
  have hint_const : ∫ _r in (0 : ℝ)..ρ, |⟪perpGradFn v p, V⟫_ℝ| =
      ρ * |⟪perpGradFn v p, V⟫_ℝ| := by
    simp [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hint_le : ρ * |⟪perpGradFn v p, V⟫_ℝ| ≤
      (∫ r in (0 : ℝ)..ρ, |⟪perpGradFn v (p + r • V), V⟫_ℝ|) +
      ρ * ((‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖) := by
    rw [← hint_const]
    calc ∫ _r in (0 : ℝ)..ρ, |⟪perpGradFn v p, V⟫_ℝ|
        ≤ ∫ r in (0 : ℝ)..ρ, (|⟪perpGradFn v (p + r • V), V⟫_ℝ| +
            (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖) :=
          intervalIntegral.integral_mono_on hρ.le intervalIntegrable_const
            ((hcont_g.abs.intervalIntegrable 0 ρ).add intervalIntegrable_const) hpt
      _ = (∫ r in (0 : ℝ)..ρ, |⟪perpGradFn v (p + r • V), V⟫_ℝ|) +
            ρ * ((‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖) := by
          rw [intervalIntegral.integral_add (hcont_g.abs.intervalIntegrable 0 ρ)
            intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hρne : ρ ≠ 0 := hρ.ne'
  have heq_ab :
      (1 / ρ) * (∫ r in (0 : ℝ)..ρ, |⟪perpGradFn v (p + r • V), V⟫_ℝ|) +
        (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖ =
      ((∫ r in (0 : ℝ)..ρ, |⟪perpGradFn v (p + r • V), V⟫_ℝ|) +
        ρ * ((‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (p + τ • V)‖)) / ρ := by
    field_simp [hρne]
  rw [heq_ab]
  exact (le_div_iff₀ hρ).mpr (by linarith)

/-- Basis recovery estimate for the oblique pair `(1, ±ε)` (`ε > 0`):
`‖w‖ ≤ (1 + 1/ε) * (|⟪w, (1, ε)⟫| + |⟪w, (1, -ε)⟫|)`. -/
lemma norm_le_oblique_pair (w : R2) {ε : ℝ} (hε : 0 < ε) :
    ‖w‖ ≤ (1 + 1 / ε) *
      (|⟪w, mkR2 1 ε⟫_ℝ| + |⟪w, mkR2 1 (-ε)⟫_ℝ|) := by
  have hp : ⟪w, mkR2 1 ε⟫_ℝ = w 0 + ε * w 1 := by rw [inner_r2_eq]; simp; ring
  have hm : ⟪w, mkR2 1 (-ε)⟫_ℝ = w 0 - ε * w 1 := by rw [inner_r2_eq]; simp; ring
  have h0 : |w 0| ≤ (1 / 2) * (|⟪w, mkR2 1 ε⟫_ℝ| + |⟪w, mkR2 1 (-ε)⟫_ℝ|) := by
    have : w 0 = (⟪w, mkR2 1 ε⟫_ℝ + ⟪w, mkR2 1 (-ε)⟫_ℝ) / 2 := by rw [hp, hm]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le ⟪w, mkR2 1 ε⟫_ℝ ⟪w, mkR2 1 (-ε)⟫_ℝ]
  have h1 : |w 1| ≤ (1 / (2 * ε)) * (|⟪w, mkR2 1 ε⟫_ℝ| + |⟪w, mkR2 1 (-ε)⟫_ℝ|) := by
    have : w 1 = (⟪w, mkR2 1 ε⟫_ℝ - ⟪w, mkR2 1 (-ε)⟫_ℝ) / (2 * ε) := by
      rw [hp, hm]; field_simp [hε.ne']; ring
    rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε)]
    have htri := abs_sub ⟪w, mkR2 1 ε⟫_ℝ ⟪w, mkR2 1 (-ε)⟫_ℝ
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm (2 * ε)⁻¹]
    exact mul_le_mul_of_nonneg_right htri (by positivity)
  have hnorm : ‖w‖ ≤ |w 0| + |w 1| := by
    have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
    nlinarith [norm_nonneg w, abs_nonneg (w 0), abs_nonneg (w 1)]
  have hpos_sum : 0 ≤ |⟪w, mkR2 1 ε⟫_ℝ| + |⟪w, mkR2 1 (-ε)⟫_ℝ| := by positivity
  calc ‖w‖ ≤ |w 0| + |w 1| := hnorm
    _ ≤ (1 / 2 + 1 / (2 * ε)) * (|⟪w, mkR2 1 ε⟫_ℝ| + |⟪w, mkR2 1 (-ε)⟫_ℝ|) := by linarith
    _ ≤ (1 + 1 / ε) * (|⟪w, mkR2 1 ε⟫_ℝ| + |⟪w, mkR2 1 (-ε)⟫_ℝ|) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos_sum
        have : 1 / (2 * ε) ≤ 1 / ε := by
          rw [div_le_div_iff₀ (by positivity) hε]; linarith
        linarith

end Papers.arxiv_2611_07837
