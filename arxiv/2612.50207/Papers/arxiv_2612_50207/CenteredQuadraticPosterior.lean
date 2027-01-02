/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredContrastPosterior
public import Papers.arxiv_2612_50207.GaussianBayesResidual
import Mathlib.Tactic

/-! # The quadratic posterior given the centered sample scatter -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory

private theorem interaction_smul {ι κ : Type*} (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ρ c : ℝ) :
    posteriorInteractionMatrix (c • S) ρ = c • posteriorInteractionMatrix S ρ := by
  ext (i | i) (j | j) <;>
    simp [posteriorInteractionMatrix, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, mul_left_comm]

private theorem scaled_gram_eq_scatter {n : ℕ} {ι : Type*} (Z : Matrix (Fin n) ι ℝ) :
    (n : ℝ) • empiricalGram Z = Zᵀ * Z := by
  cases n with
  | zero => ext i j; simp [empiricalGram, Matrix.mul_apply]
  | succ n =>
    have h : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [empiricalGram, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The exponent of the Gaussian likelihood depends on the scatter. This gives the
same quadratic posterior in centered coordinates and in any orthonormal contrast
coordinates, including the empty set of contrasts when the sample size is one. -/
theorem IsCenteringContrast.spherical_quadratic_posterior_eq
    {m p q : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O)
    (ρ : ℝ) (d : SphericalSample (m+1) p q) :
    sphericalQuadraticPosterior (m+1) p q
      (empiricalGram (fun i ↦ ((sphericalAnalysisSample true d) i).ofLp)) ρ =
    sphericalQuadraticPosterior m p q (empiricalGram (fun i ↦ ((contrastRows O d) i).ofLp)) ρ := by
  let X : Matrix (Fin (m+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ :=
    fun i ↦ ((sphericalAnalysisSample true d) i).ofLp
  let Y : Matrix (Fin m) (Fin (p+1) ⊕ Fin (q+1)) ℝ :=
    fun i ↦ ((contrastRows O d) i).ofLp
  have hscatter : ((m+1 : ℕ) : ℝ) • empiricalGram X = (m : ℝ) • empiricalGram Y := by
    exact (scaled_gram_eq_scatter X).trans
      ((hO.scatter_eq (fun i ↦ (d i).ofLp)).trans (scaled_gram_eq_scatter Y).symm)
  have hb := (interaction_smul (empiricalGram X) ρ ((m+1 : ℕ) : ℝ)).symm.trans
    ((congrArg (fun S ↦ posteriorInteractionMatrix S ρ) hscatter).trans
      (interaction_smul (empiricalGram Y) ρ (m : ℝ)))
  unfold sphericalQuadraticPosterior
  apply congrArg (tiltedSpherePosterior p q)
  funext z
  let w := posteriorJoined z.1 z.2
  have ht := congrArg (fun B ↦ w ⬝ᵥ (B *ᵥ w)) hb
  change w ⬝ᵥ ((((m+1 : ℕ) : ℝ) • posteriorInteractionMatrix (empiricalGram X) ρ) *ᵥ w) =
    w ⬝ᵥ (((m : ℝ) • posteriorInteractionMatrix (empiricalGram Y) ρ) *ᵥ w) at ht
  rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul] at ht
  change ((m+1 : ℕ) : ℝ) / 2 * (w ⬝ᵥ (posteriorInteractionMatrix (empiricalGram X) ρ *ᵥ w)) =
    (m : ℝ) / 2 * (w ⬝ᵥ (posteriorInteractionMatrix (empiricalGram Y) ρ *ᵥ w))
  simp only [smul_eq_mul] at ht
  linarith only [ht]

/-- The posterior given the centered observations is the quadratic posterior formed
with their empirical Gram matrix and the original sample size in the exponent. -/
theorem spherical_centered_condKernel_eq_quadratic_posterior (m p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ,
      (sphericalCenteredJointLaw m p q ρ).condKernel (sphericalAnalysisSample true d) =
        sphericalQuadraticPosterior (m+1) p q
          (empiricalGram (fun i ↦ ((sphericalAnalysisSample true d) i).ofLp)) ρ := by
  obtain ⟨O, hO⟩ := exists_centeringContrast m
  have hT := hO.spherical_data_contrasts (p := p) (q := q) hρ.le
  have h := spherical_condKernel_eq_quadratic_posterior m p q ρ hρ
  change ∀ᵐ z ∂sphericalDataLaw m p q ρ, _ at h
  rw [← hT.map_eq] at h
  filter_upwards [hO.spherical_centered_condKernel_ae (p := p) (q := q) hρ.le,
    ae_of_ae_map hT.measurable.aemeasurable h] with d hd hc
  exact hd.trans (hc.trans (hO.spherical_quadratic_posterior_eq ρ d).symm)

end Papers.arxiv_2612_50207
