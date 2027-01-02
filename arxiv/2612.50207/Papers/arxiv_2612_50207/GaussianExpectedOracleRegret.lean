/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BoundedRegretMean
public import Papers.arxiv_2612_50207.MeasurablePosteriorRegret
public import Papers.arxiv_2612_50207.GaussianPosteriorResidualLimit
public import Papers.arxiv_2612_50207.PosteriorOracleRegret
import Mathlib.Tactic

/-! # Expected regret at the original oracle penalties in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Filter NormedSpace MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- The two smallest eigenvalues of the posterior matrix, in increasing order. -/
noncomputable def sphericalPosteriorLowEigenvalues (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) : ℝ × ℝ :=
  let Z := fun i ↦ (d i).ofLp
  let S := empiricalGram Z
  let γx := ((p + 1 : ℕ) : ℝ) / n
  let γy := ((q + 1 : ℕ) : ℝ) / n
  let hP := posteriorOracleMatrix_isHermitian S (empiricalGram_posSemidef Z).isHermitian γx γy ρ
  let N := Fintype.card (Fin (p+1) ⊕ Fin (q+1))
  have dim : 2 ≤ N := by simp [N]; omega
  (hP.eigenvalues₀ ⟨N - 1, by omega⟩, hP.eigenvalues₀ ⟨N - 2, by omega⟩)

/-- The finite-sample event used for the oracle comparison. It imposes an eigenvalue
gap, upper bounds on the shifted ridge matrix and the sample Gram matrix, and a
positive lower bound on both original oracle penalties. -/
noncomputable def sphericalOracleSpectralEvent (n p q : ℕ)
    (ρ g M C ℓ : ℝ) : Set (SphericalSample n p q) := {d |
  let S := empiricalGram (fun i ↦ (d i).ofLp)
  let κ := sphericalPosteriorLowEigenvalues n p q ρ d
  let ε := (1 - ρ ^ 2) * κ.1 / ρ ^ 2
  let x := oracleRidgePenalty (((p + 1 : ℕ) : ℝ) / n) ρ
  let y := oracleRidgePenalty (((q + 1 : ℕ) : ℝ) / n) ρ
  κ.1 + g ≤ κ.2 ∧ ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x - ε) (y - ε) ≤ M • 1 ∧
    ‖S‖ ≤ C ∧ ℓ ≤ x ∧ ℓ ≤ y}

/-- In the spherical Gaussian model, convergence of the least posterior eigenvalue
to zero and high probability of the spectral event imply convergence of the original
oracle fit's conditional regret to zero in probability and in expectation. The two
view dimensions at sample size `n` are `p n + 1` and `q n + 1`. -/
theorem spherical_gaussian_expected_oracle_regret_tendsto_zero
    (p q : ℕ → ℕ) (ρ g M C ℓ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hg : 0 < g) (hM : 0 < M) (hC : 0 < C) (hℓ : 0 < ℓ)
    (hκ : TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n d ↦ (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d).1))
    (hG : Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ
      (sphericalOracleSpectralEvent n (p n) (q n) ρ g M C ℓ)ᶜ) atTop (𝓝 0)) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
        (fun n ↦ sphericalOracleRegret n (p n) (q n) ρ) ∧
      Tendsto (fun n ↦ ∫ d, sphericalOracleRegret n (p n) (q n) ρ d
        ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0) := by
  obtain ⟨K, hK, η, hη, hfit⟩ :=
    spherical_gaussian_oracle_conditional_regret ρ g M C ℓ hρ hρ₁ hg hM hC hℓ
  let c := g / 2
  have hc : 0 < c := half_pos hg
  let A := (1 - ρ ^ 2) / ρ ^ 2
  have hρabs : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hA : 0 < A :=
    div_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρabs)) (sq_pos_of_pos hρ)
  refine bounded_regret_mean_of_good_events
    (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
    (fun n ↦ sphericalOracleRegret n (p n) (q n) ρ)
    (fun n ↦ sphericalPosteriorResidual n (p n) (q n) ρ)
    (fun n d ↦ (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d).1)
    (fun n ↦ sphericalOracleSpectralEvent n (p n) (q n) ρ g M C ℓ)
    (a := 4 / Real.sqrt c) (b := 2 * Real.sqrt 2 * K * A) (η := min c (η / A))
    (by positivity) (by positivity) (lt_min hc (div_pos hη hA))
    (fun n ↦ measurable_sphericalOracleRegret n (p n) (q n) ρ)
    (fun n d ↦ sphericalOracleRegret_mem_Icc n (p n) (q n) ρ d)
    (.of_forall fun n ↦ integrable_sphericalPosteriorResidual n (p n) (q n) ρ hρabs)
    (fun n d ↦ sphericalPosteriorResidual_nonneg n (p n) (q n) ρ d)
    (spherical_gaussian_mean_residual_tendsto_zero p q ρ hρabs) hκ hG ?_
  intro n d hd hsmall
  let κ := sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d
  change |κ.1| < min c (η / A) at hsmall
  obtain ⟨hgap, hBM, hS, hx, hy⟩ := hd
  change κ.1 + g ≤ κ.2 at hgap
  have hk := (abs_lt.mp (lt_of_lt_of_le hsmall (min_le_left _ _))).1
  have hc₂ : c ≤ κ.2 := by
    dsimp only [c] at hk ⊢
    linarith only [hk, hgap]
  have hshift : |(1 - ρ ^ 2) * κ.1 / ρ ^ 2| = A * |κ.1| := by
    rw [show (1 - ρ ^ 2) * κ.1 / ρ ^ 2 = A * κ.1 by dsimp [A]; ring,
      abs_mul, abs_of_pos hA]
  have hε : |(1 - ρ ^ 2) * κ.1 / ρ ^ 2| < η := by
    rw [hshift, mul_comm]
    exact (lt_div_iff₀ hA).1 (lt_of_lt_of_le hsmall (min_le_right _ _))
  have h := (hfit n (p n) (q n) d c hgap hBM hS hx hy hε hc hc₂).2
  let δ := sphericalPosteriorResidual n (p n) (q n) ρ d
  change sphericalOracleRegret n (p n) (q n) ρ d ≤
    4 * Real.sqrt (δ / c) + 2 * Real.sqrt 2 * K * |(1 - ρ ^ 2) * κ.1 / ρ ^ 2| at h
  change sphericalOracleRegret n (p n) (q n) ρ d ≤
    4 / Real.sqrt c * Real.sqrt δ + 2 * Real.sqrt 2 * K * A * |κ.1|
  rw [Real.sqrt_div (sphericalPosteriorResidual_nonneg n (p n) (q n) ρ d) c, hshift] at h
  exact h.trans_eq (by ring)

end Papers.arxiv_2612_50207
