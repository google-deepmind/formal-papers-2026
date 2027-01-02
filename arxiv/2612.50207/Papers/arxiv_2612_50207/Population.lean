/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Population score correlation for one canonical pair

The three matrices below are the xx, xy and yy covariance blocks. All statements
about score correlations are interpreted on directions of positive score variance.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix

variable {p q : ℕ}

/-- Squared population score correlation from the covariance blocks. -/
noncomputable def scoreCorrSq (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Sxy : Matrix (Fin p) (Fin q) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) : ℝ :=
  (a ⬝ᵥ (Sxy *ᵥ b)) ^ 2 / ((a ⬝ᵥ (Sxx *ᵥ a)) * (b ⬝ᵥ (Syy *ᵥ b)))

/-- The squared correlation extracted from a two-score covariance matrix.
Division in ℝ gives the paper's value zero when either variance vanishes. -/
noncomputable def covarianceCorrSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A 0 1) ^ 2 / (A 0 0 * A 1 1)

/-- The two score variances and their common cross-covariance in eq:population-matrix. -/
noncomputable def scoreCovariance (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Sxy : Matrix (Fin p) (Fin q) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := a ⬝ᵥ (Sxy *ᵥ b)
  !![a ⬝ᵥ (Sxx *ᵥ a), c; c, b ⬝ᵥ (Syy *ᵥ b)]

/-- Taking the ratio of the score covariance matrix recovers eq:target exactly. -/
theorem covarianceCorrSq_scoreCovariance (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Sxy : Matrix (Fin p) (Fin q) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    covarianceCorrSq (scoreCovariance Sxx Sxy Syy a b) = scoreCorrSq Sxx Sxy Syy a b := rfl

/-- The zero-variance convention for either score. -/
theorem covarianceCorrSq_of_zero_variance (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : A 0 0 = 0 ∨ A 1 1 = 0) : covarianceCorrSq A = 0 := by
  rcases h with h | h <;> simp [covarianceCorrSq, h]

/-- Squared directional overlap with a unit signal direction. -/
noncomputable def overlapSq (a u : Fin p → ℝ) : ℝ :=
  (a ⬝ᵥ u) ^ 2 / (a ⬝ᵥ a)

/-- With identity marginals and cross-covariance ρuvᵀ, the target factors
as in eq:overlap-target. The identity also holds under Lean's total division. -/
theorem spherical_scoreCorrSq (ρ : ℝ) (u a : Fin p → ℝ) (v b : Fin q → ℝ) :
    scoreCorrSq 1 (ρ • vecMulVec u v) 1 a b =
      ρ ^ 2 * overlapSq a u * overlapSq b v := by
  unfold scoreCorrSq overlapSq
  rw [one_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul]
  change (ρ * ((a ⬝ᵥ u) * (v ⬝ᵥ b))) ^ 2 / _ = _
  rw [dotProduct_comm v b, div_eq_mul_inv, mul_inv_rev]
  simp only [div_eq_mul_inv]
  ring

/-- A squared overlap is between zero and one on a positive-variance direction. -/
theorem overlapSq_mem_unitInterval (a u : Fin p → ℝ) (ha : 0 < a ⬝ᵥ a)
    (hu : u ⬝ᵥ u = 1) : 0 ≤ overlapSq a u ∧ overlapSq a u ≤ 1 := by
  refine ⟨div_nonneg (sq_nonneg _) ha.le, (div_le_one ha).2 ?_⟩
  have h : (a ⬝ᵥ u) ^ 2 ≤ (a ⬝ᵥ a) * (u ⬝ᵥ u) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a u
  simpa [hu] using h

/-- The squared population optimum is attained by the same pair (u,v) at every ρ.
The other directions quantified here all have positive score variances. -/
theorem spherical_optimum (u : Fin p → ℝ) (v : Fin q → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (ρ : ℝ) :
    scoreCorrSq 1 (ρ • vecMulVec u v) 1 u v = ρ ^ 2 ∧
    ∀ (a : Fin p → ℝ) (b : Fin q → ℝ), 0 < a ⬝ᵥ a → 0 < b ⬝ᵥ b →
      scoreCorrSq 1 (ρ • vecMulVec u v) 1 a b ≤ ρ ^ 2 := by
  constructor
  · simp [spherical_scoreCorrSq, overlapSq, hu, hv]
  · intro a b ha hb
    obtain ⟨_, hax'⟩ := overlapSq_mem_unitInterval a u ha hu
    obtain ⟨hby, hby'⟩ := overlapSq_mem_unitInterval b v hb hv
    rw [spherical_scoreCorrSq, mul_assoc]
    simpa using mul_le_mul_of_nonneg_left (mul_le_mul hax' hby' hby zero_le_one) (sq_nonneg ρ)

/-- At zero signal all fitted pairs have exactly zero squared population correlation. -/
theorem spherical_null (u a : Fin p → ℝ) (v b : Fin q → ℝ) :
    scoreCorrSq 1 ((0 : ℝ) • vecMulVec u v) 1 a b = 0 := by
  rw [spherical_scoreCorrSq]
  simp

end Papers.arxiv_2612_50207
