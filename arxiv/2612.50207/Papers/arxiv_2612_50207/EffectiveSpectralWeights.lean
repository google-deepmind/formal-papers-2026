/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventSpectralRepresentation
public import Papers.arxiv_2612_50207.SphericalDysonSchur
import Mathlib.Tactic

/-! # Finite spectral representation of the four effective traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The normalized inner product of two view scores of the same generalized
eigenvector. These signed weights are independent of the resolvent shift. -/
noncomputable def effectiveTraceSpectralWeight (n : ℕ) (W : Matrix (Fin r) I ℝ)
    (x y : ℝ) (a b : Fin 2) (k : Fin (Fintype.card I)) : ℝ :=
  let P := sphericalSignalMap (Fin r) 0
  let z := viewDesign n W *ᵥ selectedRidgeDirection x y k (bulkGram n W)
  ((P a *ᵥ z) ⬝ᵥ (P b *ᵥ z)) / n

private theorem projection_observation (r : ℕ) (t : ℝ) (i : Fin 2) :
    let P := sphericalSignalMap (Fin r) 0
    P i * observationForm r t = ∑ a, dysonCoefficient t i a • P a := by
  dsimp only
  fin_cases i <;>
    simp [sphericalSignalMap, observationForm, dysonCoefficient, Fin.sum_univ_two,
      fromCols_mul_fromBlocks] <;>
    ext k (j|j) <;> simp [fromCols, smul_eq_mul]

private theorem projection_observation_projection (r : ℕ) (t : ℝ) (i j : Fin 2) :
    let P := sphericalSignalMap (Fin r) 0
    P i * observationForm r t * (P j)ᵀ = dysonCoefficient t i j • 1 := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp [sphericalSignalMap, observationForm, dysonCoefficient, fromCols_mul_fromBlocks,
      transpose_fromCols, fromCols_mul_fromRows]

/-- Each normalized effective trace is a linear combination of four signed
spectral sums, valid at every shift outside the finite generalized spectrum. -/
theorem effectiveBlock_trace_spectral (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ k, t ≠ selectedRidgeRoot x y k (bulkGram n W)) (i j : Fin 2) :
    (effectiveBlock n x y t i j W).trace / n =
      ((r : ℝ) / n) * dysonCoefficient t i j -
        ∑ a : Fin 2, ∑ b : Fin 2, dysonCoefficient t i a * dysonCoefficient t j b *
          (∑ k, effectiveTraceSpectralWeight n W x y a b k /
            (t - selectedRidgeRoot x y k (bulkGram n W))) := by
  let P := sphericalSignalMap (Fin r) 0
  let V := viewDesign n W
  let O := observationForm r t
  let R := (bulkShiftedPencil n W x y t)⁻¹
  let E := dysonCoefficient t
  let T := V * R * Vᵀ
  have hO : Oᵀ = O := by simp [O, observationForm, fromBlocks_transpose]
  have hproj (a : Fin 2) : P a * O = ∑ b, E a b • P b :=
    projection_observation r t a
  have hproj' : O * (P j)ᵀ = ∑ b, E j b • (P b)ᵀ := by
    simpa only [transpose_mul, hO, transpose_sum, transpose_smul] using
      congrArg transpose (hproj j)
  have hform : effectiveBlock n x y t i j W = P i * (O - O*V*R*Vᵀ*O) * (P j)ᵀ := by
    have h := pencil_design n W x y t
    change bulkShiftedPencil n W x y t = t • penalty p q x y + Vᵀ*O*V at h
    dsimp only [R]
    rw [h]
    rfl
  have hsplit : effectiveBlock n x y t i j W =
      E i j • 1 - (P i*O)*T*(O*(P j)ᵀ) := by
    rw [hform, Matrix.mul_sub, Matrix.sub_mul, projection_observation_projection]
    simp only [T, E, Matrix.mul_assoc]
  have htrace (a b : Fin 2) : (P a * T * (P b)ᵀ).trace / n =
      ∑ k, effectiveTraceSpectralWeight n W x y a b k /
        (t - selectedRidgeRoot x y k (bulkGram n W)) := by
    have he : P a * T * (P b)ᵀ = (P a * V) * R * (P b * V)ᵀ := by
      simp only [T, transpose_mul, Matrix.mul_assoc]
    rw [he]
    dsimp only [R]
    rw [bulkShiftedPencil_inverse_spectral_sum n W hx hy ht]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose, trace_sum, trace_smul,
      smul_eq_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    change _ * (_ ⬝ᵥ _) / _ = _
    simp only [effectiveTraceSpectralWeight, mulVec_mulVec, P, V, div_eq_mul_inv]
    ring
  rw [hsplit, trace_sub, sub_div, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    hproj, hproj']
  congr 1
  · ring
  simp_rw [← htrace]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_sum, trace_smul, smul_eq_mul]
  simp only [Fin.sum_univ_two, E]
  ring

end Papers.arxiv_2612_50207.SphericalDesign
