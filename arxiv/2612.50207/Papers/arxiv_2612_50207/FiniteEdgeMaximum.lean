/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeBranch
import Mathlib.Tactic

/-! # The maximum of the finite edge map before the first pole -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- At a solution of the scalar equation the difference of two edge values factors
as a square times a weighted sum of squares. -/
theorem finiteEdgeMap_sub_eq_at_solution {n : ℕ} {γ u v : ℝ} (r : Fin n → ℝ)
    (hv : v ≠ 0) (hdu : ∀ j, 1 + u * r j ≠ 0)
    (hdv : ∀ j, 1 + v * r j ≠ 0) (hroot : finiteEdgeEquation r u = γ) :
    finiteEdgeMap γ r u - finiteEdgeMap γ r v =
      (n : ℝ)⁻¹ * ∑ j, (u-v)^2 * (r j)^2 / (v * (1+u*r j)^2 * (1+v*r j)) := by
  let a := fun j ↦ (u * r j / (1 + u * r j))^2
  calc
    _ = (n : ℝ)⁻¹ * ∑ j, (-(a j / u) + r j / (1+u*r j) -
          (-(a j / v) + r j / (1+v*r j))) := by
      unfold finiteEdgeMap
      rw [← hroot]
      unfold finiteEdgeEquation
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_div]
      dsimp only [a]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [a]
      field_simp [hv, hdu j, hdv j]
      ring_nf
      have hvj : 1 + r j * v ≠ 0 := by simpa only [mul_comm] using hdv j
      field_simp [hvj]
      ring

/-- The selected critical point maximizes the finite edge map throughout the
interval between zero and the first positive pole. -/
theorem finiteEdgeMap_le_at_criticalPoint {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j))
    {v : ℝ} (hv : v ∈ Ioo 0 (t / ((⨆ j, h j) - t^2))) :
    finiteEdgeMap ((p : ℝ)/n) (finiteSchurWeights h t) v ≤
      finiteEdgeMap ((p : ℝ)/n) (finiteSchurWeights h t) (finiteSchurCriticalPoint p h t) := by
  have hs := finiteSchurCriticalPoint_spec hn hp h ht htop
  have hdu := finiteSchurCriticalPoint_denominator_pos hn hp h ht htop
  have hsq := (Real.lt_sqrt ht.le).mp htop
  have hvb := (lt_div_iff₀ (sub_pos.mpr hsq)).mp hv.2
  have hdv (j : Fin n) : 0 < 1 + v * finiteSchurWeights h t j := by
    have hj := le_ciSup (finite_range h).bddAbove j
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hj (t^2)) hv.1.le
    calc
      0 < (t - v * (h j - t^2)) / t := div_pos (sub_pos.mpr (hle.trans_lt hvb)) ht
      _ = 1 + v * finiteSchurWeights h t j := by
        unfold finiteSchurWeights
        field_simp [ht.ne']
        ring
  apply sub_nonneg.mp
  rw [finiteEdgeMap_sub_eq_at_solution _ hv.1.ne' (fun j ↦ (hdu j).ne')
    (fun j ↦ (hdv j).ne') hs.2]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hv.1.le (sq_nonneg _)) (hdv j).le)

end Papers.arxiv_2612_50207
