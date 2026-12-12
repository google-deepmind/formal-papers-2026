/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticStatistic
public import Papers.arxiv_2611_30220.PinchingOrbitIntegral
public import Papers.arxiv_2611_30220.BinaryReadout

/-!
# Gram matrices and the measurement posteriors

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Representations Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B Y : Type*} [Fintype X] [Fintype B] [Fintype Y]

/-- The joint classical–quantum matrix has one diagonal block per prior-weighted signal. -/
@[expose] def jointState [DecidableEq X] (A : X → Matrix B B ℂ) : Matrix (X × B) (X × B) ℂ :=
  fun i j ↦ if i.1 = j.1 then A i.1 i.2 j.2 else 0

/-- Conditional subentropy of a family of prior-weighted signals. -/
@[expose] def conditionalQ [DecidableEq X] [DecidableEq B] (A : X → Matrix B B ℂ) : ℝ :=
  matrixSubentropy (jointState A) - matrixSubentropy (∑ x, A x)

/-- Born probability of the specified measurement outcome. -/
@[expose] def outcome (A : X → Matrix B B ℂ) (F : Matrix B B ℂ) : ℝ :=
  (F * ∑ x, A x).trace.re

/-- Posterior label probabilities for an outcome of positive Born probability. -/
@[expose] def posterior (A : X → Matrix B B ℂ) (F : Matrix B B ℂ) (x : X) : ℝ :=
  (F * A x).trace.re / outcome A F

open scoped Classical in
/-- Average classical subentropy of the posteriors over outcomes of positive probability. -/
@[expose] def posteriorAverage [DecidableEq X] (A : X → Matrix B B ℂ) (F : Y → Matrix B B ℂ) :=
  ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
    outcome A (F y) * classicalSubentropy (posterior A (F y))

/-- The rectangular row formed by juxtaposing the square roots has the average state as its
left Gram product. -/
theorem row_average (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) :
    rowRoot A * (rowRoot A).conjTranspose = ∑ x, A x := by
  ext i j
  change (∑ k : X × B, signalRoot (A k.1) i k.2 * star (signalRoot (A k.1) j k.2)) = _
  rw [Fintype.sum_prod_type, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  exact congrFun₂ (root_contract _ (hA x)) i j

theorem mass_effect (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (F : Matrix B B ℂ) :
    mass (effectGram A F) = outcome A F := by
  unfold mass effectGram outcome
  rw [Matrix.trace_mul_comm _ (rowRoot A), ← Matrix.mul_assoc, row_average A hA,
    Matrix.trace_mul_comm]

theorem posterior_effect (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (F : Matrix B B ℂ) :
    labelPosterior (effectGram A F) = posterior A F := by
  funext x
  rw [labelPosterior, labelMass_effectGram A hA, mass_effect A hA, posterior]

variable [DecidableEq X] [DecidableEq B]

omit [Fintype X] [DecidableEq B] in
theorem pinch_gram (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) :
    blockPinch ((rowRoot A).conjTranspose * rowRoot A) = jointState A := by
  classical
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x = y
  · subst y
    simp only [blockPinch, jointState, ite_true]
    change ((signalRoot (A x)).conjTranspose * signalRoot (A x)) i j = _
    have hh : (signalRoot (A x)).conjTranspose = signalRoot (A x) :=
      (CFC.sqrt_nonneg (A x)).isSelfAdjoint.star_eq
    have hr : (signalRoot (A x)).conjTranspose * signalRoot (A x) = A x := by
      simpa only [hh] using root_contract _ (hA x)
    exact congrFun₂ hr i j
  · simp [blockPinch, jointState, h]

theorem conditional_eq_gain (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) :
    conditionalQ A = gain ((rowRoot A).conjTranspose * rowRoot A) := by
  rw [gain, pinch_gram A hA, matrixSubentropy_rectangular_gram, row_average A hA, conditionalQ]

/-- Coordinate projection onto the block of label `x`. -/
@[expose] def blockProjector (x : X) : Matrix (X × B) (X × B) ℂ :=
  Matrix.diagonal (fun i ↦ if i.1 = x then 1 else 0)

theorem row_block_contraction (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (x : X) :
    rowRoot A * blockProjector (B := B) x * (rowRoot A).conjTranspose = A x := by
  let R := signalRoot (A x)
  have heq : ((rowRoot A * blockProjector (B := B) x : Matrix B (X × B) ℂ) *
      (rowRoot A).conjTranspose : Matrix B B ℂ) =
      R * R.conjTranspose := by
    ext b c
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [blockProjector, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [heq, root_contract _ (hA x)]

end Papers.arxiv_2611_30220.Measurement
