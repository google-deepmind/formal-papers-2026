/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPosteriorRotation
public import Papers.arxiv_2612_50207.PosteriorAveraging
import Mathlib.Tactic

/-! # Fixed-orientation risk under the spherical Gaussian experiment -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory WithLp SphericalDesign

/-- The pair of first coordinate vectors, used as the common orientation of the two views. -/
noncomputable def sphericalReferenceParameters (p q : ℕ) : SphericalParameters p q :=
  (⟨EuclideanSpace.single 0 1, by simp⟩,
   ⟨EuclideanSpace.single 0 1, by simp⟩)

variable (n p q : ℕ) (ρ : ℝ)
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "K" => sphericalSamplingKernel n p q ρ
local notation "π₀" => sphericalDirectionPrior p q
local notation "θ₀" => sphericalReferenceParameters p q
local notation "R[" A "," B "]" =>
  (fun (d : D) i ↦ toEuclideanCLM (𝕜 := ℝ) (frame A B)ᵀ (d i))

/-- The frame that sends the true directions to the first coordinate vectors sends the
entire sample law to the Gaussian sampling law with that reference orientation. -/
theorem sphericalSamplingKernel_frame_measurePreserving (hρ : |ρ| < 1) (a : Θ)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hu : Aᵀ *ᵥ a.1.val = Pi.single 0 1) (hv : Bᵀ *ᵥ a.2.val = Pi.single 0 1) :
    MeasurePreserving R[A,B] (K a) (K θ₀) := by
  let U := frame A B
  let S := SphericalDesign.covariance ρ a.1.val a.2.val
  have hS := posterior_spherical_covariance_posSemidef a.1.val a.2.val ρ
    (mem_sphere_zero_iff_norm.mp a.1.property) (mem_sphere_zero_iff_norm.mp a.2.property) hρ.le
  have hc : Uᵀ * S * U = SphericalDesign.covariance ρ (Pi.single 0 1) (Pi.single 0 1) :=
    covariance_rotated _ _ ρ A B hA hB hu hv
  have hl : MeasurePreserving (toEuclideanCLM (𝕜 := ℝ) Uᵀ) (multivariateGaussian 0 S)
      (multivariateGaussian 0 (SphericalDesign.covariance ρ (Pi.single 0 1) (Pi.single 0 1))) := by
    simpa only [map_zero,hc] using measurePreserving_gaussian_transpose U 0 S hS
  exact measurePreserving_pi _ _ (fun _ : Fin n ↦ hl)

/-- The risk at any fixed pair of directions is exactly its spherical-prior average
if the bounded loss is invariant under rotation to the reference orientation, almost
surely at each fixed parameter. The loss may include either centering convention. -/
theorem spherical_fixed_risk_eq_joint (hρ : |ρ| < 1) (F : D × Θ → ℝ)
    (hF : Measurable F) (C : ℝ) (hbound : ∀ z, ‖F z‖ ≤ C)
    (hinv : ∀ (a : Θ) (A : Matrix X X ℝ) (B : Matrix Y Y ℝ),
      Aᵀ * A = 1 → Bᵀ * B = 1 → Aᵀ *ᵥ a.1.val = Pi.single 0 1 →
      Bᵀ *ᵥ a.2.val = Pi.single 0 1 →
      ∀ᵐ d ∂K a, F (d,a) = F (R[A,B] d,θ₀)) (θ : Θ) :
    (∫ d, F (d,θ) ∂K θ) = ∫ z, F z ∂dataParameterLaw π₀ K := by
  have href : Measurable (fun d : D ↦ F (d,θ₀)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hconstant (a : Θ) : (∫ d, F (d,a) ∂K a) = ∫ d, F (d,θ₀) ∂K θ₀ := by
    obtain ⟨A,hA,hu⟩ := exists_frame _ (mem_sphere_zero_iff_norm.mp a.1.property)
    obtain ⟨B,hB,hv⟩ := exists_frame _ (mem_sphere_zero_iff_norm.mp a.2.property)
    have hR := sphericalSamplingKernel_frame_measurePreserving n p q ρ hρ a A B hA hB hu hv
    calc
      _ = ∫ d, F (R[A,B] d,θ₀) ∂K a := integral_congr_ae (hinv a A B hA hB hu hv)
      _ = _ := by
        rw [← hR.map_eq]
        exact (integral_map hR.measurable.aemeasurable href.aestronglyMeasurable).symm
  have hI : Integrable (F ∘ Prod.swap) (π₀ ⊗ₘ K) :=
    Integrable.of_bound (hF.comp measurable_swap).aestronglyMeasurable C
      (.of_forall fun z ↦ hbound _)
  symm
  calc
    _ = ∫ z, (F ∘ Prod.swap) z ∂(π₀ ⊗ₘ K) :=
      integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable
    _ = ∫ a, ∫ d, F (d,a) ∂K a ∂π₀ := Measure.integral_compProd hI
    _ = ∫ _ : Θ, (∫ d, F (d,θ) ∂K θ) ∂π₀ :=
      integral_congr_ae (.of_forall fun a ↦ (hconstant a).trans (hconstant θ).symm)
    _ = _ := by simp

end Papers.arxiv_2612_50207
