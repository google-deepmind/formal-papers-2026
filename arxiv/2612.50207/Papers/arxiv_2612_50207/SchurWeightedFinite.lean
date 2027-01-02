/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EffectiveSpectralWeights
public import Papers.arxiv_2612_50207.RidgeMatrixTraceTest
import Mathlib.Tactic

/-! # The finite Schur trace identity for the covariance-weighted bulk resolvent -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The observation-space spectral weight is the coefficient-space score covariance
of the same mode, divided by the original sample size. -/
theorem effectiveTraceSpectralWeight_eq_edgeModeWeight (n : ℕ) (W : Matrix (Fin r) I ℝ)
    (x y : ℝ) (i j : Fin 2) (k : Fin (Fintype.card I)) :
    effectiveTraceSpectralWeight n W x y i j k =
      edgeModeWeight (bulkGram n W) (selectedRidgeDirection x y k (bulkGram n W)) i j / n := by
  obtain ⟨X,Y,rfl⟩ : ∃ X Y, W = fromCols X Y := ⟨_,_,(fromCols_toCols W).symm⟩
  let v := selectedRidgeDirection x y k (bulkGram n (fromCols X Y))
  let c := (Real.sqrt n)⁻¹
  let P := sphericalSignalMap (Fin r) 0
  let V := viewDesign n (fromCols X Y)
  have h₀ : P 0 *ᵥ (V *ᵥ v) = c • (X *ᵥ (v ∘ Sum.inl)) := by
    rw [mulVec_mulVec]
    simp [P, V, c, sphericalSignalMap, viewDesign, fromCols_mul_fromBlocks, fromCols_mulVec,
      Matrix.mul_smul, smul_mulVec]
  have h₁ : P 1 *ᵥ (V *ᵥ v) = c • (Y *ᵥ (v ∘ Sum.inr)) := by
    rw [mulVec_mulVec]
    simp [P, V, c, sphericalSignalMap, viewDesign, fromCols_mul_fromBlocks, fromCols_mulVec,
      Matrix.mul_smul, smul_mulVec]
  have hcc : c*c = (n:ℝ)⁻¹ := by
    dsimp only [c]
    rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have bilinear {a b : ℕ} (D : Matrix (Fin r) (Fin a) ℝ) (E : Matrix (Fin r) (Fin b) ℝ)
      (u : Fin a → ℝ) (w : Fin b → ℝ) :
      u ⬝ᵥ (((n:ℝ)⁻¹ • (Dᵀ*E)) *ᵥ w) = (c • (D *ᵥ u)) ⬝ᵥ (c • (E *ᵥ w)) := by
    simp only [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, ← mul_assoc, hcc]
    rw [dotProduct_comm (E *ᵥ w)]
  have hS : bulkGram n (fromCols X Y) =
      fromBlocks ((n:ℝ)⁻¹ • (Xᵀ*X)) ((n:ℝ)⁻¹ • (Xᵀ*Y))
        ((n:ℝ)⁻¹ • (Yᵀ*X)) ((n:ℝ)⁻¹ • (Yᵀ*Y)) := by
    simp only [bulkGram, transpose_fromCols, fromRows_mul_fromCols, fromBlocks_smul]
  change ((P i *ᵥ (V *ᵥ v)) ⬝ᵥ (P j *ᵥ (V *ᵥ v))) / n =
    edgeModeWeight (bulkGram n (fromCols X Y)) v i j / n
  congr 1
  have hcomp (a : Fin 2) : P a *ᵥ (V *ᵥ v) =
      ![c • (X *ᵥ (v ∘ Sum.inl)), c • (Y *ᵥ (v ∘ Sum.inr))] a := by
    fin_cases a
    · exact h₀
    · exact h₁
  rw [hcomp, hcomp, hS]
  simp only [edgeModeWeight, scoreCovariance, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₂, bilinear]
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact dotProduct_comm _ _
  · rfl

/-- Observation-space Schur traces equal a two-sided multiplication of the actual
covariance-weighted bulk resolvent. The term r/n preserves the original divisor when
the r rows are unscaled centering contrasts. -/
theorem effectiveBlock_trace_eq_weighted_resolvent (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ k, t ≠ selectedRidgeRoot x y k (bulkGram n W)) :
    let E := dysonCoefficient t
    let G := ridgeMatrixTraceTest n (bulkGram n W) x y (fun d ↦ (d-t)⁻¹)
    (fun i j ↦ (effectiveBlock n x y t i j W).trace / n) = ((r:ℝ)/n) • E + E*G*E := by
  intro E G
  let S := bulkGram n W
  let d := fun k ↦ selectedRidgeRoot x y k S
  have hs (i j : Fin 2) : ∑ k, effectiveTraceSpectralWeight n W x y i j k / (t-d k) = -G i j := by
    simp only [effectiveTraceSpectralWeight_eq_edgeModeWeight, G, ridgeMatrixTraceTest,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show t-d k = -(d k-t) by ring]
    simp only [div_eq_mul_inv, inv_neg, d, S]
    ring
  ext i j
  rw [effectiveBlock_trace_spectral n W hx hy ht i j]
  change (r:ℝ)/n*E i j - ∑ a, ∑ b, E i a * E j b *
    (∑ k, effectiveTraceSpectralWeight n W x y a b k/(t-d k)) = _
  simp_rw [hs]
  have he (a b : Fin 2) : E a b = E b a := by fin_cases a <;> fin_cases b <;> rfl
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rw [he j 0, he j 1]
  ring

end Papers.arxiv_2612_50207.SphericalDesign
