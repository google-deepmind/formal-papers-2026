/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOracleMatrix
public import Papers.arxiv_2612_50207.PosteriorCrossNorm
public import Papers.arxiv_2612_50207.PosteriorRadialDerivatives
public import Papers.arxiv_2612_50207.PosteriorRadialMoment

/-! # Conditional bound on the posterior residual in Appendix A.1

Fix the observations and let `μ` be the conditional law of the two directions.
The matrix identity obtained by integration by parts on the spheres is a hypothesis.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (ρ : ℝ)

local notation "Kₙ[" n "]" =>
  posteriorOracleMatrix S ((Fintype.card ι : ℝ) / n) ((Fintype.card κ : ℝ) / n) ρ
local notation "𝒞" => posteriorSecondMoment μ U V
local notation "J" =>
  fromBlocks (1 : Matrix ι ι ℝ) (Matrix.toBlocks₁₂ 𝒞) (Matrix.toBlocks₂₁ 𝒞) (1 : Matrix κ κ ℝ)
local notation "hₓ" => (fun ω ↦ posteriorRadialX S ρ (U ω) (V ω))
local notation "hᵧ" => (fun ω ↦ posteriorRadialY S ρ (U ω) (V ω))

/-- The exact posterior identity, eq:oracle-posterior-identity, with aspect ratios
`p/n` and `q/n` and the conditional expectation taken under `μ`. -/
def PosteriorMatrixIdentity (n : ℕ) : Prop :=
  Kₙ[n] * 𝒞 = (n : ℝ)⁻¹ • J - posteriorRadialMoment μ U V hₓ hᵧ

/-- The first inequality in eq:oracle-posterior-residual. The unit-norm conditions
give the constant two in the first term and the factor two under the square root. -/
theorem posterior_residual_bound_of_matrix_identity [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)
    (hid : PosteriorMatrixIdentity μ U V S ρ n) :
    ‖Kₙ[n] * 𝒞‖ ≤ 2 / (n : ℝ) + Real.sqrt (2 * ∫ ω, (hₓ ω) ^ 2 + (hᵧ ω) ^ 2 ∂μ) := by
  have hn' : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr (Nat.cast_pos.mpr hn)).le
  have hfirst : ‖(n : ℝ)⁻¹ • J‖ ≤ 2 / (n : ℝ) := calc
    ‖(n : ℝ)⁻¹ • J‖ = (n : ℝ)⁻¹ * ‖J‖ := by rw [norm_smul, Real.norm_of_nonneg hn']
    _ ≤ (n : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left
      (posterior_cross_block_norm_le_two μ U V hU hV hu hv) hn'
    _ = 2 / (n : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  obtain ⟨hmx, hmy⟩ := posteriorRadial_measurable S ρ U V hU hV
  have hsecond := posteriorRadialMoment_norm_le μ U V hₓ hᵧ hU hV hu hv hmx hmy
    (posteriorRadial_sq_sum_integrable μ S ρ U V hU hV hu hv)
  rw [show Kₙ[n] * 𝒞 = _ from hid]
  exact (norm_sub_le _ _).trans (add_le_add hfirst hsecond)

end Papers.arxiv_2612_50207
