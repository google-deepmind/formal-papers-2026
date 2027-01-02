/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeMatrixTraceTest
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # The matrix weak law with an explicit observation count -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Gram" n => Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ

/-- Global weak convergence of the empirical matrix measure when the divisor is the
observation count `N n`. A test is fixed before taking the probability limit. -/
def HasRidgeMatrixWeakLimitAtSize (N : ℕ → ℕ) (P : ∀ n, Measure (Ω n))
    (S : ∀ n, Ω n → Gram n) (x y : ℕ → ℝ) (μ : VectorMeasure ℝ Two) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
    ‖ridgeMatrixTraceTest (N n) (S n ω) (x n) (y n) f - (∫ᵛ z, f z ∂•μ)‖)

/-- Both centering conventions share a positive matrix-valued weak limit with finite
trace measure. No edge estimate is part of this global assertion. -/
def HasCommonRidgeMatrixWeakLimitAtSize (N : ℕ → ℕ) (P : ∀ n, Measure (Ω n))
    (S : Bool → ∀ n, Ω n → Gram n) (x y : ℕ → ℝ) : Prop :=
  ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
    (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
    (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
    ∀ c, HasRidgeMatrixWeakLimitAtSize N P (S c) x y μ

end Papers.arxiv_2612_50207
