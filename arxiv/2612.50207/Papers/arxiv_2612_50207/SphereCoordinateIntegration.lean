/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UniformSphere
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Coordinate integration by parts on normalized surface measure -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Metric Set Filter NormedSpace InnerProductSpace
open scoped Topology RealInnerProductSpace

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "S" => sphere (0 : E) 1
local notation "σ" => uniformSphereMeasure d

omit [NeZero d] in
private theorem integral_orthogonal (O : E ≃ₗᵢ[ℝ] E) (g : E → ℝ) (hg : Continuous g) :
    (∫ u : S, g (O u.val) ∂σ) = ∫ u : S, g u.val ∂σ := by
  let μ := (σ).map Subtype.val
  calc
    _ = ∫ x, g (O x) ∂μ := (integral_map measurable_subtypeVal.aemeasurable
      (hg.comp O.continuous).aestronglyMeasurable).symm
    _ = ∫ x, g x ∂μ.map O := (integral_map O.continuous.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ x, g x ∂μ := by rw [show μ.map O = μ from sphereLaw_map_isometry O]
    _ = _ := integral_map measurable_subtypeVal.aemeasurable hg.aestronglyMeasurable

/-- An infinitesimal orthogonal change of variables integrates to zero. -/
private theorem integral_rotation_derivative (T : E →L[ℝ] E) (hT : star T = -T)
    (g : E → ℝ) (hg : ContDiff ℝ 1 g) :
    (∫ u : S, fderiv ℝ g u.val (T u.val) ∂σ) = 0 := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let R := fun t : ℝ ↦ NormedSpace.exp (t • T)
  have hdR (t : ℝ) := hasDerivAt_exp_smul_const' T t
  have hcR : Continuous R := continuous_iff_continuousAt.mpr fun t ↦ (hdR t).continuousAt
  let G := fun t (u : S) ↦ g (R t u.val)
  let H := fun t (u : S) ↦ fderiv ℝ g (R t u.val) (T (R t u.val))
  have hR (t : ℝ) : R t ∈ unitary (E →L[ℝ] E) := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, hT]
    simp
  have hconst (t : ℝ) : (∫ u, G t u ∂σ) = ∫ u : S, g u.val ∂σ :=
    integral_orthogonal (Unitary.linearIsometryEquiv (⟨R t,hR t⟩ : unitary (E →L[ℝ] E))) g hg.continuous
  have hc (t : ℝ) : Continuous (G t) := hg.continuous.comp ((R t).continuous.comp continuous_subtypeVal)
  have hfd := hg.continuous_fderiv (by norm_num)
  have hH : Continuous (Function.uncurry H) := by
    dsimp [H, Function.uncurry]
    fun_prop
  have hmeas (t : ℝ) : Continuous (H t) := hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := ((isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod
    (isCompact_univ (X := S))).bddAbove_image hH.norm.continuousOn
  have hd (t : ℝ) (u : S) : HasDerivAt (fun s ↦ G s u) (H t u) t := by
    have ha : HasDerivAt (fun s ↦ R s u.val) (T (R t u.val)) t := by
      simpa [R] using (hdR t).clm_apply (hasDerivAt_const t u.val)
    exact (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t ha
  have hdint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ)
    (s := Icc (-1 : ℝ) 1) (x₀ := 0) (F := G) (F' := H) (bound := fun _ ↦ B)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t ↦ (hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hmeas 0).aestronglyMeasurable
    (ae_of_all _ fun u t ht ↦ hB (mem_image_of_mem _ (show (t,u) ∈ _ ×ˢ (univ : Set S) from
      ⟨ht,mem_univ _⟩)))
    (integrable_const B) (ae_of_all _ fun u t _ ↦ hd t u)).2
  rw [show (fun t ↦ ∫ u, G t u ∂σ) = fun _ ↦ ∫ u : S, g u.val ∂σ from funext hconst] at hdint
  have hzero : R 0 = 1 := (congrArg NormedSpace.exp (zero_smul ℝ T)).trans NormedSpace.exp_zero
  simpa only [H, hzero, one_apply_eq_self] using hdint.unique (hasDerivAt_const 0 _)

private noncomputable abbrev e (i : Fin d) : E := EuclideanSpace.single i 1
private noncomputable def rotation (i j : Fin d) : E →L[ℝ] E :=
  rankOne ℝ (e i) (e j) - rankOne ℝ (e j) (e i)

omit [NeZero d] in
private theorem rotation_apply (i j : Fin d) (x : E) :
    rotation i j x = x j • e i - x i • e j := by
  simp [rotation, e, EuclideanSpace.inner_single_left]

omit [NeZero d] in
private theorem sum_coordinate_smul_rotation (i : Fin d) (u : S) :
    ∑ j, u.val j • rotation i j u.val = e i - u.val i • u.val := by
  have hnorm : ∑ j, u.val j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp u.property, one_pow]
  have hrepr : ∑ j, u.val j • e j = u.val := by
    ext k
    change (EuclideanSpace.proj k) (∑ j, u.val j • e j) = u.val k
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    change ∑ j, u.val j * ((e j) k) = u.val k
    simp [e, PiLp.single_apply, mul_ite]
  simp_rw [rotation_apply, smul_sub, smul_smul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
  simp only [← sq, hnorm, one_smul]
  congr 1
  calc
    _ = ∑ j, u.val i • (u.val j • e j) := Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    _ = _ := by rw [← Finset.smul_sum, hrepr]

/-- Coordinate integration by parts for an ambient C¹ test function restricted to the
unit sphere. The tangent projection at u sends eᵢ to eᵢ − uᵢu. -/
theorem uniformSphere_coordinate_ibp (i : Fin d) (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ u : S, fderiv ℝ f u.val (EuclideanSpace.single i 1 - u.val i • u.val) ∂σ) =
      ((d : ℝ) - 1) * ∫ u : S, u.val i * f u.val ∂σ := by
  let g := fun (j : Fin d) (x : E) ↦ x j * f x
  have hg (j : Fin d) : ContDiff ℝ 1 (g j) := (EuclideanSpace.proj j).contDiff.mul hf
  let term := fun j (u : S) ↦ fderiv ℝ (g j) u.val (rotation i j u.val)
  have hz (j : Fin d) : (∫ u, term j u ∂σ) = 0 := by
    apply integral_rotation_derivative _ _ _ (hg j)
    simp [rotation, ContinuousLinearMap.star_eq_adjoint]
  have hi (j : Fin d) : Integrable (term j) σ := by
    have hfd := (hg j).continuous_fderiv (by norm_num)
    have hc : Continuous (term j) := by dsimp [term]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ u, ∑ j, term j u ∂σ) = 0 := by rw [integral_finsetSum _ fun j _ ↦ hi j]; simp [hz]
  have point (u : S) : ∑ j, term j u =
      fderiv ℝ f u.val (e i - u.val i • u.val) - ((d : ℝ)-1) * (u.val i * f u.val) := by
    have hterm (j : Fin d) : term j u = (rotation i j u.val) j * f u.val +
        fderiv ℝ f u.val (u.val j • rotation i j u.val) := by
      have ha := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.mul
        (hf.differentiable (by norm_num) u.val).hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) * f) _ _ = _
      rw [ha.fderiv, map_smul]
      simp [mul_comm, add_comm]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← map_sum, sum_coordinate_smul_rotation, ← Finset.sum_mul]
    have htr : ∑ j, (rotation i j u.val) j = (1-(d:ℝ)) * u.val i := by
      simp_rw [rotation_apply, PiLp.sub_apply, PiLp.smul_apply, e, PiLp.single_apply]
      simp [Finset.sum_sub_distrib]
      ring
    rw [htr]
    ring
  simp_rw [point] at hsum
  have hfd := hf.continuous_fderiv (by norm_num)
  have A : Continuous (fun u : S ↦ fderiv ℝ f u.val (e i - u.val i • u.val)) := by fun_prop
  have B : Continuous (fun u : S ↦ ((d:ℝ)-1) * (u.val i * f u.val)) := by
    have := hf.continuous
    fun_prop
  rw [integral_sub (A.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (B.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), integral_const_mul] at hsum
  exact sub_eq_zero.mp hsum

end Papers.arxiv_2612_50207
