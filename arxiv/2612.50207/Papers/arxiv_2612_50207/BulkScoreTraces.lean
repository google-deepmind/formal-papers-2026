/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Finite-sample trace equations for the two views of the bulk resolvent -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private abbrev score (v : I → ℝ) := scoreMap (v ∘ Sum.inl) (v ∘ Sum.inr)

private noncomputable def contribution (n : ℕ) (v : I → ℝ) (t : ℝ) : M :=
  (score v)ᵀ * ((n : ℝ)⁻¹ • deletionScoreMatrix t) * score v

private theorem pencil_sum (n : ℕ) (Z : Matrix (Fin r) I ℝ) (x y t : ℝ) :
    bulkShiftedPencil n Z x y t = t • penalty p q x y + ∑ i, contribution n (Z i) t := by
  induction r with
  | zero =>
    have hz : bulkGram n Z = 0 := by ext a b; simp [bulkGram]
    have hc : ridgeCrossMatrix (0 : M) = 0 := by ext (a|a) (b|b) <;> rfl
    have hs : (∑ i : Fin 0, contribution n (Z i) t) = 0 := by simp
    simp only [bulkShiftedPencil, hz, hc, sub_zero, hs, add_zero]
    congr 1
    simp [penalty, frame, ridgeMatrix, toBlocks₁₁, toBlocks₂₂]
    exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [bulkShiftedPencil_restore_row n Z 0, ih, Fin.sum_univ_succ]
    simp only [transpose_transpose, Fin.succAbove_zero]
    let tail := ∑ i : Fin r, contribution n (Z i.succ) t
    let first := contribution n (Z 0) t
    change t • penalty p q x y + tail + first = t • penalty p q x y + (first + tail)
    abel

private noncomputable def blockTrace {m : ℕ} (f : Fin m → I) : M →ₗ[ℝ] ℝ where
  toFun A := ∑ j, A (f j) (f j)
  map_add' A B := by simp [Finset.sum_add_distrib]
  map_smul' a A := by simp [Finset.mul_sum]

private theorem penalty_traces (R : M) (x y t : ℝ) :
    blockTrace Sum.inl ((t • penalty p q x y)*R) = t*x*blockTrace Sum.inl R ∧
    blockTrace Sum.inr ((t • penalty p q x y)*R) = t*y*blockTrace Sum.inr R := by
  obtain ⟨A,B,C,D,rfl⟩ :
      ∃ A B C D, R = fromBlocks A B C D :=
    ⟨_,_,_,_, (fromBlocks_toBlocks R).symm⟩
  simp [penalty, frame, fromBlocks_multiply, Matrix.smul_mul, blockTrace, Finset.mul_sum,
    mul_assoc]

private theorem score_traces (v : I → ℝ) (T : Matrix (Fin 2) I ℝ) :
    blockTrace Sum.inl ((score v)ᵀ*T) = (T*(score v)ᵀ) 0 0 ∧
    blockTrace Sum.inr ((score v)ᵀ*T) = (T*(score v)ᵀ) 1 1 := by
  have x₁ (j : Fin p) : score v 1 (.inl j) = 0 := rfl
  have y₀ (j : Fin q) : score v 0 (.inr j) = 0 := rfl
  simp [blockTrace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    x₁, y₀, mul_comm]

private theorem contribution_traces (n : ℕ) (v : I → ℝ) (R : M) (t : ℝ) :
    let L := deletionScoreMatrix t * ((n:ℝ)⁻¹ • (score v * R * (score v)ᵀ))
    blockTrace Sum.inl (contribution n v t * R) = L 0 0 ∧
    blockTrace Sum.inr (contribution n v t * R) = L 1 1 := by
  intro L
  simpa only [L, contribution, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using
    score_traces v (((n:ℝ)⁻¹ • deletionScoreMatrix t) * score v * R)

/-- Taking the two block traces in (tB₀−C₀)R=I gives exact identities for
the view dimensions divided by n. Each summand uses the full inverse R.
The sample divisor n can differ from the number of rows. -/
theorem bulkResolventTraces_full_row_equations (n : ℕ) (Z : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) :
    let R := (bulkShiftedPencil n Z x y t)⁻¹
    let S := fun i ↦ scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr)
    let C := fun i ↦ (n:ℝ)⁻¹ • (S i * R * (S i)ᵀ)
    let u := bulkResolventTraces n Z x y t
    (p:ℝ)/n = t*x*u.1 + (∑ i, (deletionScoreMatrix t * C i) 0 0)/n ∧
    (q:ℝ)/n = t*y*u.2 + (∑ i, (deletionScoreMatrix t * C i) 1 1)/n := by
  intro R S C u
  let H := bulkShiftedPencil n Z x y t
  have hu : H.PosDef := (posDef_and_inverse_norm_of_lower_bound H
    (mul_pos (zero_lt_one.trans_le ht) (lt_min hx hy))
    (bulkShiftedPencil_lower_bound n Z (min_le_left _ _) (min_le_right _ _) ht)).1
  have hi : H*R = 1 := mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hu.isUnit)
  have hr : (t • penalty p q x y)*R + ∑ i, contribution n (Z i) t * R = 1 := by
    simpa only [H, pencil_sum n Z x y t, add_mul, Finset.sum_mul] using hi
  have h₁ := congrArg (blockTrace (p := p) (q := q) Sum.inl) hr
  have h₂ := congrArg (blockTrace (p := p) (q := q) Sum.inr) hr
  have hp₁ : blockTrace (p := p) (q := q) Sum.inl 1 = (p : ℝ) := by simp [blockTrace]
  have hp₂ : blockTrace (p := p) (q := q) Sum.inr 1 = (q : ℝ) := by simp [blockTrace]
  simp only [map_add, map_sum, (penalty_traces R x y t).1,
    (contribution_traces n _ R t).1, hp₁] at h₁
  simp only [map_add, map_sum, (penalty_traces R x y t).2,
    (contribution_traces n _ R t).2, hp₂] at h₂
  constructor
  · change (p:ℝ)/n = t*x*(blockTrace Sum.inl R/n) + _
    simpa only [add_div, mul_div_assoc] using congrArg (fun a : ℝ ↦ a/n) h₁.symm
  · change (q:ℝ)/n = t*y*(blockTrace Sum.inr R/n) + _
    simpa only [add_div, mul_div_assoc] using congrArg (fun a : ℝ ↦ a/n) h₂.symm

end Papers.arxiv_2612_50207.SphericalDesign
