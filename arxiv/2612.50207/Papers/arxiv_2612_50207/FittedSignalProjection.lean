/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedResolventBound
public import Papers.arxiv_2612_50207.SignalResolventCompression
public import Papers.arxiv_2612_50207.SignalOverlapCoordinates
import Mathlib.Tactic

/-! # Resolvent bounds for the signal overlaps in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder

variable {n p q : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y

/-- For any data matrix, the inverse signal Schur complement bounds both squared
overlaps of a leading ridge fit and hence its absolute fresh-score covariance.
The same inequality applies to the known-mean and sample-centered data matrices. -/
theorem empirical_signal_projection_bound (Z : Matrix (Fin n) I ℝ)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1)
    {dim : 2 ≤ Fintype.card I} {z : ℝ × ℝ} {w : I → ℝ} {t : ℝ}
    (hx : 0 < z.1) (hy : 0 < z.2)
    (hw : IsNormalizedLeadingRidgeDirection (empiricalGram Z) dim z w)
    (ht : selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) (empiricalGram Z) < t) :
    let s := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) (empiricalGram Z)
    let M := (signalSchurComplement (empiricalShiftedBlocks Z z.1 z.2 t (frame A B) (order p q)))⁻¹
    let x := u ⬝ᵥ (w ∘ Sum.inl)
    let y := v ⬝ᵥ (w ∘ Sum.inr)
    let pop := covariance ρ u v
    let V := scoreCovariance pop.toBlocks₁₁ pop.toBlocks₁₂ pop.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    vecMulVec ![x,y] ![x,y] ≤ (t - s) • M ∧
      x ^ 2 + y ^ 2 ≤ (t - s) * M.trace ∧ 2 * |V 0 1| ≤ |ρ| * ((t - s) * M.trace) := by
  intro s M x y pop V
  let S := empiricalGram Z
  let H := t • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2 - ridgeCrossMatrix S
  let l := fun i : Fin 2 ↦ ((frame A B)ᵀ *ᵥ w) (order p q (Sum.inl i))
  have hU : (frame A B)ᵀ * frame A B = 1 := by
    simp [frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  obtain ⟨hH, horder⟩ := IsNormalizedLeadingRidgeDirection.resolvent_bound
    (empiricalGram_posSemidef Z) hw hx hy ht
  obtain ⟨hM, htr⟩ := signal_projection_outer_trace_le H (frame A B) (order p q) hU hH horder
  change vecMulVec l l ≤ (t - s) • M at hM
  change l 0 ^ 2 + l 1 ^ 2 ≤ (t - s) * M.trace at htr
  obtain ⟨h0, h1⟩ := signal_overlap_coordinates A B u v w hA hB hu hv
  have hl : l = ![x,y] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [hl] at hM
  rw [show l 0 = x from h0, show l 1 = y from h1] at htr
  refine ⟨hM, htr, ?_⟩
  have hcov : V 0 1 = ρ * x * y := (scoreCovariance_offDiagonal ρ u v w).1
  have hxy : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  calc
    2 * |V 0 1| = |ρ| * (2 * (|x| * |y|)) := by rw [hcov, abs_mul, abs_mul]; ring
    _ ≤ |ρ| * ((t - s) * M.trace) := mul_le_mul_of_nonneg_left (hxy.trans htr) (abs_nonneg _)

end Papers.arxiv_2612_50207.SphericalDesign
