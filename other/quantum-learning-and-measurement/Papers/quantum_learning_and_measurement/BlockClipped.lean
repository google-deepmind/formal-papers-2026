/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.BlockBias

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Divergence forced by estimation accuracy

A success probability of one half suffices. Coordinate clipping handles
all remaining outcomes with no assumptions on the estimates they report.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ Ω : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (β τ : ℝ)

omit [Fintype Ω] in
/-- The diagonal derivative of each output coordinate is at most β.
This controls how much total derivative can be lost to clipping. -/
theorem clipped_derivative {β : ℝ} (hb : 0 ≤ β)
    (x : κ → ℝ) (hx : ∑ i, x i ^ 2 ≤ (Fintype.card d : ℝ) / 256)
    (y : Ω) :
    β * ∑ i, slope τ (residual q t β x y i) - β * Fintype.card κ / 8 ≤
      ∑ i, slope τ (residual q t β x y i) * part (value q β i) x i := by
  have h (i : κ) :
      part (value q β i) x i - β + β * slope τ (residual q t β x y i) ≤
        slope τ (residual q t β x y i) * part (value q β i) x i := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (diag_upper q hb x i))
      (sub_nonneg.mpr (slope_le τ (residual q t β x y i)))]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => h i)
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h₀ := divergence_lower q hb x hx
  unfold divergence at h₀
  linarith only [h₀]

theorem main_lower {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ) (x : κ → ℝ)
    (hx : ∑ i, x i ^ 2 ≤ (Fintype.card d : ℝ) / 256)
    {e : Experiment κ Ω} (he : AtPoint q p (model q β x) e)
    (hs : Succeeds (p (model q β x))
      (fun y => ∑ i, residual q t β x y i ^ 2 ≤ Fintype.card κ * τ ^ 2 / 4)) :
    β * Fintype.card κ / 4 ≤ mainTerm q p t β τ x := by
  unfold mainTerm weight
  rw [← he.base]
  rw [← he.base] at hs
  have hm := slope_mean ht (residual q t β x) e.nonneg hs
  refine le_trans ?_ (sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (clipped_derivative q t τ hb.le x hx y) (e.nonneg y))
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, e.total, one_mul]
  have hk : ∑ y, e.p y * (β * ∑ i, slope τ (residual q t β x y i)) =
      β * ∑ y, e.p y * ∑ i, slope τ (residual q t β x y i) := by
    rw [Finset.mul_sum univ _ β]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hk]
  linarith only [mul_le_mul_of_nonneg_left hm hb.le]

omit [Fintype Ω] in
theorem u_sq {τ : ℝ} (ht : 0 ≤ τ) (x : κ → ℝ) (y : Ω) :
    ∑ i, u q t β τ x y i ^ 2 ≤ Fintype.card κ * (2 * τ) ^ 2 := by
  have hi (i : κ) : u q t β τ x y i ^ 2 ≤ (2 * τ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (clip_bound ht _) _
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => hi i

theorem score_lower {τ : ℝ} (ht : 0 ≤ τ) (x : κ → ℝ)
    (hp : ∀ y, ContDiff ℝ 1 (fun X => p X y))
    {e : Experiment κ Ω} (he : AtPoint q p (model q β x) e) (c : ℝ) :
    -(β ^ 2 * (Fintype.card κ * (2 * τ) ^ 2) + 2 * c ^ 2 * e.info) ≤
      2 * c * scoreTerm q p t β τ x := by
  exact he.mean _ hp (fun y => model_deriv_self q β x (u q t β τ x y))
    (fun y => (model_deriv_bound q β x (u q t β τ x y)).trans
      (mul_le_mul_of_nonneg_left (u_sq q t β ht x y) (sq_nonneg _))) c

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
