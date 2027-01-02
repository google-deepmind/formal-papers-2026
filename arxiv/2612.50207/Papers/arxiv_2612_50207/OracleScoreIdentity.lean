/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeNormalization
public import Papers.arxiv_2612_50207.TrueOverlapTransfer
import Mathlib.Tactic

/-! # The fresh-score squared correlation of the spherical oracle ridge fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace
open scoped RealInnerProductSpace

/-- Population squared correlation of the scores of the empirical oracle ridge directions
on a fresh observation from the spherical model with true directions `θ`. -/
noncomputable def sphericalOracleFreshScoreSquaredCorrelation
    (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) (θ : SphericalParameters p q) : ℝ :=
  let v := sphericalOracleDirection n p q ρ d
  scoreCorrSq 1 (ρ • vecMulVec θ.1.val.ofLp θ.2.val.ofLp) 1 (v ∘ Sum.inl) (v ∘ Sum.inr)

theorem sq_dot_div_eq_normalized_inner_sq {k : ℕ} (a : Fin k → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    (a ⬝ᵥ u.ofLp) ^ 2 / (a ⬝ᵥ a) = ⟪normalize (toLp 2 a),u⟫ ^ 2 := by
  have h : ⟪toLp 2 a,u⟫ = a ⬝ᵥ u.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, star_trivial, dotProduct_comm]
  rw [dot_self_eq_normSq, NormedSpace.normalize, real_inner_smul_left, h, mul_pow, inv_pow,
    div_eq_mul_inv, mul_comm]

/-- At every fit the population target is the squared signal strength times the two squared
overlaps, also when a coefficient block has zero norm. -/
theorem sphericalOracleFreshScoreSquaredCorrelation_eq
    (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) (θ : SphericalParameters p q) :
    sphericalOracleFreshScoreSquaredCorrelation n p q ρ d θ =
      ρ ^ 2 * (sphericalOracleSquaredOverlaps n p q ρ d θ).1 *
        (sphericalOracleSquaredOverlaps n p q ρ d θ).2 := by
  let v := sphericalOracleDirection n p q ρ d
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  change scoreCorrSq 1 (ρ • vecMulVec θ.1.val.ofLp θ.2.val.ofLp) 1 a b =
    ρ ^ 2 * ⟪normalize (toLp 2 a),θ.1.val⟫ ^ 2 * ⟪normalize (toLp 2 b),θ.2.val⟫ ^ 2
  rw [← sq_dot_div_eq_normalized_inner_sq, ← sq_dot_div_eq_normalized_inner_sq]
  simp only [scoreCorrSq, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_smul]
  change (ρ * ((a ⬝ᵥ θ.1.val.ofLp) * (θ.2.val.ofLp ⬝ᵥ b))) ^ 2 / _ = _
  rw [dotProduct_comm θ.2.val.ofLp b]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The population score correlation is measurable jointly in the fit data and true directions. -/
theorem measurable_sphericalOracleFreshScoreSquaredCorrelation (n p q : ℕ) (ρ : ℝ) :
    Measurable (Function.uncurry (sphericalOracleFreshScoreSquaredCorrelation n p q ρ)) := by
  let O := Function.uncurry (sphericalOracleSquaredOverlaps n p q ρ)
  have hm : Measurable O := measurable_sphericalOracleSquaredOverlaps n p q ρ
  have h : Function.uncurry (sphericalOracleFreshScoreSquaredCorrelation n p q ρ) =
      fun z ↦ ρ ^ 2 * (O z).1 * (O z).2 := by
    funext z
    exact sphericalOracleFreshScoreSquaredCorrelation_eq n p q ρ z.1 z.2
  rw [h]
  exact (measurable_const.mul hm.fst).mul hm.snd

end Papers.arxiv_2612_50207
