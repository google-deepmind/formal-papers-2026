/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalEmpiricalSchur
import Mathlib.Tactic

/-! # The two matching-coordinate cross traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory

/-- The effective observation-space form is symmetric. Its two matching-coordinate
cross traces are therefore equal, including when the bulk matrix is singular. -/
theorem effectiveBlock_trace_swap {p q m : ℕ} (n : ℕ) (x y t : ℝ) (i j : Fin 2)
    (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    (effectiveBlock n x y t i j W).trace = (effectiveBlock n x y t j i W).trace := by
  let E := observationForm m t
  let Z := viewDesign n W
  let B := t • penalty p q x y + Zᵀ * E * Z
  let L := sphericalSignalMap (Fin m) 0
  have hE : Eᵀ = E := by simp [E, observationForm, fromBlocks_transpose]
  have hP : (penalty p q x y)ᵀ = penalty p q x y := by
    simp [penalty, frame, fromBlocks_transpose]
  have hB : Bᵀ = B := by
    simp only [B, transpose_add, transpose_smul, hP, transpose_mul, transpose_transpose, hE,
      Matrix.mul_assoc]
  let A := E - E * Z * B⁻¹ * Zᵀ * E
  have hA : Aᵀ = A := by
    simp only [A, transpose_sub, transpose_mul, transpose_nonsing_inv, hB, hE,
      transpose_transpose, Matrix.mul_assoc]
  change (L i * A * (L j)ᵀ).trace = (L j * A * (L i)ᵀ).trace
  rw [← trace_transpose (L i * A * (L j)ᵀ)]
  simp only [transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]

/-- Convergence on the upper triangle of symmetric trace matrices gives convergence
for each ordered pair. The row and column dimensions of the data may vary with n. -/
theorem effectiveBlock_trace_limits_of_upper {p q m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (t scale : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (hs : Fᵀ = F)
    (htrace : ∀ i j : Fin 2, i ≤ j → TendsToZeroInProbability P (fun n ω ↦
      scale * (effectiveBlock n (x n) (y n) t i j (W n ω)).trace / n - F i j)) (i j : Fin 2) :
    TendsToZeroInProbability P (fun n ω ↦
      scale * (effectiveBlock n (x n) (y n) t i j (W n ω)).trace / n - F i j) := by
  rcases le_total i j with h | h
  · exact htrace i j h
  · have hF : F i j = F j i := congrFun (congrFun hs j) i
    simp_rw [effectiveBlock_trace_swap _ _ _ _ i j, hF]
    exact htrace j i h

end Papers.arxiv_2612_50207.SphericalDesign
