/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedPosteriorMatrix
import Mathlib.Tactic

/-! # Projecting the weighted posterior identity and taking its trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory
variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "A" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "Θ" => SphericalParameters p q

/-- The two off-diagonal blocks of the weighted posterior moment. -/
noncomputable def posteriorWeightedOffDiag (μ : Measure Θ) (g : E × F → ℝ) : A :=
  let C := posteriorWeightedSecondMoment μ g
  fromBlocks 0 C.toBlocks₁₂ C.toBlocks₂₁ 0

/-- The three correction terms after testing the identity against a matrix H. -/
noncomputable def posteriorWeightedTraceError (μ : Measure Θ) (S : A) (ρ : ℝ)
    (n : ℕ) (g : E × F → ℝ) (H : A) : ℝ :=
  (n : ℝ)⁻¹ * (H * posteriorWeightedOffDiag μ g).trace +
    (n : ℝ)⁻¹ * (H * posteriorTangentMoment μ g).trace -
      (H * posteriorWeightedRadialMoment μ S ρ g).trace

/-- If H K = P, tracing the weighted identity against H gives the trace of P C_g. -/
theorem PosteriorWeightedMatrixIdentity.projected_trace {μ : Measure Θ} {S : A} {ρ : ℝ}
    {n : ℕ} {g : E × F → ℝ} (hid : PosteriorWeightedMatrixIdentity μ S ρ n g)
    (H P : A) (hHK : H * posteriorOracleMatrix S (((p+1 : ℕ) : ℝ)/n)
      (((q+1 : ℕ) : ℝ)/n) ρ = P) :
    (P * posteriorWeightedSecondMoment μ g).trace =
      (H.trace / n) * (∫ θ, g (θ.1.val,θ.2.val) ∂μ) +
        posteriorWeightedTraceError μ S ρ n g H := by
  let C := posteriorWeightedSecondMoment μ g
  let a := ∫ θ : Θ, g (θ.1.val, θ.2.val) ∂μ
  have hblock : fromBlocks (a • (1 : Matrix I I ℝ)) C.toBlocks₁₂ C.toBlocks₂₁
      (a • (1 : Matrix J J ℝ)) = a • (1 : A) + posteriorWeightedOffDiag μ g := by
    ext (i | i) (j | j) <;> simp [posteriorWeightedOffDiag, C, Matrix.one_apply]
  rw [← hHK, Matrix.mul_assoc, show _ = _ from hid, hblock]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_add, trace_smul, smul_eq_mul, posteriorWeightedTraceError]
  dsimp only [a]
  ring

/-- Removing a single eigendirection from the inverse still gives H K = P for
H = P G whenever P kills the removed direction. -/
theorem projected_reduced_inverse_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P G K : Matrix ι ι ℝ) (w : ι → ℝ) (hG : G*K = 1 - vecMulVec w w)
    (hP : P *ᵥ w = 0) : P*G*K = P := by
  rw [Matrix.mul_assoc, hG, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, hP]
  simp [vecMulVec]
  rfl

end Papers.arxiv_2612_50207
