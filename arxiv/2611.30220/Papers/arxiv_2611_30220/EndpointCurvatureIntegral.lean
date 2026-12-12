/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EndpointCurvatureFactors
public import Papers.arxiv_2611_30220.UniformProductSpectrum

import Papers.arxiv_2611_30220.UniformErrorEndpoint

/-! Integrating the uniform determinant expansion along a zero-sum direction. -/
public section
noncomputable section
open Matrix Set MeasureTheory Filter Asymptotics
open scoped BigOperators Topology ComplexOrder
namespace Papers.arxiv_2611_30220.EndpointCurvature
open Representations
open Papers.arxiv_2611_30220.ClassicalCurve

variable {I : Type*} [Fintype I] [DecidableEq I]

private def kernel (w : I → ℝ) (t : ℝ) :=
  subentropyKernel (diagonal (fun i ↦ (w i : ℂ))) t

private theorem kernel_integrable {w : I → ℝ} (hw : w ∈ Set.range (simplexCoordinates I)) :
    IntegrableOn (kernel w) (Ioi 0) := by
  obtain ⟨hp,ht⟩ := diagonal_density hw
  exact integrable_subentropy_kernel hp ht

private theorem kernel_difference (v : I → ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (h : ℝ) :
    kernel (fun _ : I ↦ c) t - kernel (fun i ↦ c+h*v i) t =
      (ratio c t)^(Fintype.card I) * ((∏ i, (1+v i*(h/(t+c))))⁻¹ - 1) := by
  simp only [kernel, kernel_diagonal _ t ht.ne']
  have htc : t+c ≠ 0 := by positivity
  have hsplit (i : I) : t/(t+(c+h*v i)) = ratio c t * (1+v i*(h/(t+c)))⁻¹ := by
    have hr : t+(c+h*v i) = (t+c)*(1+v i*(h/(t+c))) := by field_simp; ring
    rw [hr, ratio, div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ratio,
    sub_sub_sub_cancel_left]
  ring

/-- The quadratic coefficient of classical subentropy at a uniform spectrum on a finite
space. The cubic remainder holds on a two-sided neighborhood in every zero-sum direction. -/
theorem uniform_tangent_expansion (v : I → ℝ) (hv : ∑ i, v i = 0) (c : ℝ) (hc : 0 < c)
    (hnorm : ∑ _ : I, c = 1) :
    (fun h : ℝ ↦ classicalSubentropy (fun _ : I ↦ c) - classicalSubentropy (fun i ↦ c+h*v i) -
        ((∑ i, v i^2)/2/(c*(Fintype.card I+1 : ℕ)))*h^2)
      =O[𝓝 0] (fun h ↦ h^3) := by
  let d := Fintype.card I
  let a := (∑ i, v i^2)/2
  let W := 1/(c*(d+1 : ℕ))
  let μ := volume.restrict (Ioi (0:ℝ))
  let w := fun t : ℝ ↦ (ratio c t)^d/(t+c)^2
  have hi : Integrable w μ := (integral_ratio_power c hc d).1
  have hw : (∫ t, w t ∂μ) = W := (integral_ratio_power c hc d).2
  obtain ⟨C,δ,hC,hδ,hR⟩ := reciprocal_product_remainder v hv
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, |h| < δ*c :=
    continuous_abs.continuousAt.eventually_lt_const (by simpa using mul_pos hδ hc)
  have hprob : ∀ᶠ h : ℝ in 𝓝 0, (fun i ↦ c+h*v i) ∈ Set.range (simplexCoordinates I) := by
    have hh : ∀ᶠ h : ℝ in 𝓝 0, ∀ i, 0 < c+h*v i := eventually_all.mpr fun i ↦
      (by fun_prop : Continuous (fun h : ℝ ↦ c+h*v i)).continuousAt.eventually_const_lt (by simpa)
    filter_upwards [hh] with h hh
    apply mem_simplexWeights.mpr
    exact ⟨fun i ↦ (hh i).le,by simp [Finset.sum_add_distrib,← Finset.mul_sum,hv,hnorm]⟩
  refine isBigO_iff.mpr ⟨C/c*W,?_⟩
  filter_upwards [hsmall,hprob] with h hh hprob
  let G := fun t ↦ kernel (fun _ : I ↦ c) t - kernel (fun i ↦ c+h*v i) t
  have hi₀ := kernel_integrable (show (fun _ : I ↦ c) ∈ Set.range (simplexCoordinates I) from
    mem_simplexWeights.mpr ⟨fun _ ↦ hc.le,hnorm⟩)
  have hi₁ := kernel_integrable hprob
  have hG : Integrable G μ := hi₀.sub hi₁
  have hbound : ∀ᵐ t ∂μ, ‖G t - (a*h^2)*w t‖ ≤ (C/c*|h|^3)*w t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hd : 0 < t+c := by linarith
    let b := (ratio c t)^d
    let z := h/(t+c)
    have hb : 0 ≤ b := pow_nonneg (div_nonneg ht'.le hd.le) d
    have hw' : 0 ≤ w t := div_nonneg hb (sq_nonneg _)
    have hz : |z| < δ := by
      rw [show |z|=|h|/(t+c) by rw [abs_div,abs_of_pos hd], div_lt_iff₀ hd]
      nlinarith [mul_pos hδ ht']
    have hpoint := hR z hz
    have he : G t - a*h^2*w t = b*((∏ i,(1+v i*z))⁻¹ - 1 - a*z^2) := by
      dsimp only [G,w,b,z,d]
      rw [kernel_difference v hc ht']
      generalize (∏ i, (1 + v i * (h / (t+c))))⁻¹ = p
      rw [div_pow]
      generalize t+c = s
      ring
    rw [Real.norm_eq_abs,he,abs_mul,abs_of_nonneg hb]
    calc
      _ ≤ b*(C*|z|^3) := mul_le_mul_of_nonneg_left hpoint hb
      _ = C/(t+c)*|h|^3*w t := by
        simp only [z,abs_div,abs_of_pos hd,w,b,div_pow]
        generalize t+c = s
        simp only [div_eq_mul_inv, ← inv_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC.le hc (by linarith)) (pow_nonneg (abs_nonneg _) 3)) hw'
  have hh' := norm_integral_le_of_norm_le (hi.const_mul (C/c*|h|^3)) hbound
  rw [integral_sub hG (hi.const_mul _), integral_const_mul, integral_const_mul, hw] at hh'
  have he : (∫ t, G t ∂μ) = classicalSubentropy (fun _ : I ↦ c) -
      classicalSubentropy (fun i ↦ c+h*v i) := integral_sub hi₀ hi₁
  rw [he] at hh'
  simp only [Real.norm_eq_abs,abs_pow] at hh' ⊢
  convert hh' using 1 <;> dsimp only [a,W,d] <;> ring

end Papers.arxiv_2611_30220.EndpointCurvature
