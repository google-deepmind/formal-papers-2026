/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Population
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variance bounds from ridge normalization

Section 3 normalizes the two ridge quadratic forms to one half. On an event where
the sample covariance norms are bounded, this fixes a positive lower bound for the
population score variances in Theorems 6.1 and 7.1, uniformly in the penalties.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {p q : ℕ}

/-- The coordinate dot product of a vector with itself is its squared Euclidean norm. -/
theorem dot_self_eq_normSq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    a ⬝ᵥ a = ‖toLp 2 a‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- An upper bound on a quadratic form in terms of the Euclidean operator norm. -/
theorem quadratic_le_opNorm (S : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ) :
    a ⬝ᵥ (S *ᵥ a) ≤ ‖S‖ * ‖toLp 2 a‖ ^ 2 := by
  let x := toLp 2 a
  calc
    a ⬝ᵥ (S *ᵥ a) = ⟪x, toEuclideanCLM (𝕜 := ℝ) S x⟫ :=
      (inner_toEuclideanCLM S x x).symm
    _ ≤ ‖x‖ * ‖toEuclideanCLM (𝕜 := ℝ) S x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖S‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) S).le_opNorm x) (norm_nonneg x)
    _ = ‖S‖ * ‖toLp 2 a‖ ^ 2 := by dsimp [x]; ring

/-- The two bounds on squared Euclidean length from the balanced ridge normalization.
The lower bound specializes to the formula in Appendix C.2 at C = ‖S‖ and L = λ. -/
theorem ridge_direction_normSq_bounds (S : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ)
    {penalty ℓ L C : ℝ} (hpsd : S.PosSemidef) (hS : ‖S‖ ≤ C)
    (hℓ : 0 < ℓ) (hpenalty : penalty ∈ Set.Icc ℓ L)
    (hnormal : a ⬝ᵥ ((S + penalty • 1) *ᵥ a) = 1 / 2) :
    1 / (2 * (C + L)) ≤ ‖toLp 2 a‖ ^ 2 ∧ ‖toLp 2 a‖ ^ 2 ≤ 1 / (2 * ℓ) := by
  have hN := sq_nonneg ‖toLp 2 a‖
  have hquad : 0 ≤ a ⬝ᵥ (S *ᵥ a) := by simpa using hpsd.dotProduct_mulVec_nonneg a
  have hupper := (quadratic_le_opNorm S a).trans (mul_le_mul_of_nonneg_right hS hN)
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq] at hnormal
  have hden : 0 < C + L := add_pos_of_nonneg_of_pos ((norm_nonneg S).trans hS)
    ((hℓ.trans_le hpenalty.1).trans_le hpenalty.2)
  constructor
  · apply (div_le_iff₀ (mul_pos zero_lt_two hden)).2
    linarith [mul_le_mul_of_nonneg_right hpenalty.2 hN]
  · apply (le_div_iff₀ (mul_pos zero_lt_two hℓ)).2
    linarith [mul_le_mul_of_nonneg_right hpenalty.1 hN]

/-- The population marginal bound Σ ≽ cI turns a bound on squared length into a
lower bound on the variance of the fitted score. -/
theorem ridge_scoreVariance_lower_bound (S pop : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ)
    {penalty ℓ L C c : ℝ} (hpsd : S.PosSemidef) (hS : ‖S‖ ≤ C)
    (hℓ : 0 < ℓ) (hpenalty : penalty ∈ Set.Icc ℓ L) (hc : 0 ≤ c) (hPop : (pop - c • 1).PosSemidef)
    (hnormal : a ⬝ᵥ ((S + penalty • 1) *ᵥ a) = 1 / 2) :
    c / (2 * (C + L)) ≤ a ⬝ᵥ (pop *ᵥ a) := by
  have h := hPop.dotProduct_mulVec_nonneg a
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq] at h
  have ha := (ridge_direction_normSq_bounds S a hpsd hS hℓ hpenalty hnormal).1
  calc
    c / (2 * (C + L)) = c * (1 / (2 * (C + L))) := by ring
    _ ≤ c * ‖toLp 2 a‖ ^ 2 := mul_le_mul_of_nonneg_left ha hc
    _ ≤ a ⬝ᵥ (pop *ᵥ a) := sub_nonneg.mp h

/-- Both diagonal entries of the population score covariance have the same positive
lower bound for every candidate. The index can be any set of penalty pairs. -/
theorem ridge_scoreCovariance_variance_floor {I : Type*} [Nonempty I]
    (Sxx popX : Matrix (Fin p) (Fin p) ℝ) (Syy popY : Matrix (Fin q) (Fin q) ℝ)
    (popXY : Matrix (Fin p) (Fin q) ℝ) (a : I → Fin p → ℝ) (b : I → Fin q → ℝ)
    (penaltyX penaltyY : I → ℝ) {ℓ L C c : ℝ}
    (hSx : Sxx.PosSemidef) (hSy : Syy.PosSemidef) (hx : ‖Sxx‖ ≤ C) (hy : ‖Syy‖ ≤ C)
    (hc : 0 < c) (hPopX : (popX - c • 1).PosSemidef) (hPopY : (popY - c • 1).PosSemidef)
    (hℓ : 0 < ℓ) (hpx : ∀ k, penaltyX k ∈ Set.Icc ℓ L) (hpy : ∀ k, penaltyY k ∈ Set.Icc ℓ L)
    (hax : ∀ k, a k ⬝ᵥ ((Sxx + penaltyX k • 1) *ᵥ a k) = 1 / 2)
    (hby : ∀ k, b k ⬝ᵥ ((Syy + penaltyY k • 1) *ᵥ b k) = 1 / 2) :
    0 < c / (2 * (C + L)) ∧ ∀ k,
      c / (2 * (C + L)) ≤ scoreCovariance popX popXY popY (a k) (b k) 0 0 ∧
      c / (2 * (C + L)) ≤ scoreCovariance popX popXY popY (a k) (b k) 1 1 := by
  obtain ⟨k₀⟩ := ‹Nonempty I›
  have hL := (hℓ.trans_le (hpx k₀).1).trans_le (hpx k₀).2
  refine ⟨div_pos hc (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos
    ((norm_nonneg Sxx).trans hx) hL)), fun k ↦ ?_⟩
  exact ⟨ridge_scoreVariance_lower_bound Sxx popX (a k) hSx hx hℓ (hpx k) hc.le hPopX (hax k),
    ridge_scoreVariance_lower_bound Syy popY (b k) hSy hy hℓ (hpy k) hc.le hPopY (hby k)⟩

end Papers.arxiv_2612_50207
