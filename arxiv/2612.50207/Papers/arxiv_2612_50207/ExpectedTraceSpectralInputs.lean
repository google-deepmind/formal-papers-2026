/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurWeightedFittedLimit

/-! # Bulk hypotheses along convergent sequences of ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The limiting weighted trace evaluated at the limiting full leading root.
At a bulk edge, `schurTraceMatrixAt` uses the boundary values of the two traces. -/
noncomputable def fittedSchurTraceLimit (g k ρ : ℝ) (z : ℝ × ℝ) : Two :=
  let s := fullRootLimit g k ρ z
  let E := (dysonCoefficient s)⁻¹
  (-E) + E * schurTraceMatrixAt g k z s * E

/-- The local Schur estimates and global weighted weak law of Appendix C along
every convergent penalty sequence in `K`. The two centerings share a limiting
weighted measure along each sequence. Different sequences may use different measures. -/
def HasMovingBulkTraceEstimatesOn {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Y : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (q n)) ℝ)
    (hp₁ : ∀ n, 0 < p n) (g k : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ (z : ℕ → ℝ × ℝ), (∀ n, z n ∈ K) → ∀ z₀ ∈ K, Tendsto z atTop (𝓝 z₀) →
    let x := fun n ↦ (z n).1
    let y := fun n ↦ (z n).2
    let e := (candidateEdgeValues g k z₀).1
    let S := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    HasBulkSchurEdgeEstimates P X Y x y hp₁ g z₀.1 e ∧
      ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
        (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
        (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
        (∀ᵐ t ∂ν, t ≤ e) ∧ (∀ c, HasRidgeMatrixWeakLimit P (S c) x y μ)

end Papers.arxiv_2612_50207.SphericalDesign
