/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventSpectralRepresentation
import Mathlib.Tactic

/-! # A bound on the change in the first marginal noise trace

If all noise roots lie below a proposed edge by at least η, the two resolvent
denominators in a difference quotient are each at least η. The total spectral
weight of the first view then bounds that quotient independently of the design.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "J" => Fin (Fintype.card I)

/-- Largest signed ridge root of the noise design, with value zero for the empty pencil. -/
noncomputable def largestNoiseRoot (n : ℕ) (W : Matrix (Fin r) I ℝ) (x y : ℝ) : ℝ :=
  if h : (Finset.univ : Finset J).Nonempty then
    Finset.univ.sup' h fun j ↦ selectedRidgeRoot x y j (bulkGram n W)
  else 0

/-- Each selected root is at most the largest noise root. -/
theorem selectedRidgeRoot_le_largestNoiseRoot (n : ℕ) (W : Matrix (Fin r) I ℝ) (x y : ℝ)
    (j : J) : selectedRidgeRoot x y j (bulkGram n W) ≤ largestNoiseRoot n W x y := by
  have hj : j ∈ (Finset.univ : Finset J) := Finset.mem_univ j
  rw [largestNoiseRoot, dite_eq_left ⟨j, hj⟩]
  exact Finset.le_sup' (fun i ↦ selectedRidgeRoot x y i (bulkGram n W)) hj

/-- A nonnegative threshold strictly below the maximum is exceeded by a selected root. -/
theorem exists_root_gt_of_lt_largestNoiseRoot (n : ℕ) (W : Matrix (Fin r) I ℝ)
    (x y : ℝ) {a : ℝ} (ha : 0 ≤ a) (h : a < largestNoiseRoot n W x y) :
    ∃ j, a < selectedRidgeRoot x y j (bulkGram n W) := by
  unfold largestNoiseRoot at h
  split at h
  · simpa only [Finset.lt_sup'_iff, Finset.mem_univ, true_and] using h
  · exact (ha.not_gt h).elim

private theorem pole_secant_le {w d η s t : ℝ} (hw : 0 ≤ w) (hη : 0 < η)
    (hs : η ≤ s-d) (hst : s < t) :
    w/(s-d) - w/(t-d) ≤ w * ((t-s)/η^2) := by
  have ht : η ≤ t-d := by linarith
  have hs' := hη.trans_le hs
  have ht' := hη.trans_le ht
  have hden : η^2 ≤ (s-d)*(t-d) := by
    rw [sq]
    exact mul_le_mul hs ht hη.le hs'.le
  calc
    w/(s-d) - w/(t-d) = w * ((t-s)/((s-d)*(t-d))) := by
      field_simp [hs'.ne', ht'.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hst.le) (sq_pos_of_pos hη) hden) hw

/-- If the largest noise root is at most e−η, the change in the first marginal
trace between two exterior shifts is at most their distance times p/(nxη²). -/
theorem bulkResolventTraces_fst_secant_le (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y e η s t : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (hs : e < s)
    (hst : s < t) (hd : largestNoiseRoot n W x y ≤ e-η) :
    (bulkResolventTraces n W x y s).1 - (bulkResolventTraces n W x y t).1 ≤
      ((p : ℝ)/(n*x))/η^2 * (t-s) := by
  classical
  let d (j : J) := selectedRidgeRoot x y j (bulkGram n W)
  let w (j : J) := blockSpectralWeight n Sum.inl (selectedRidgeDirection x y j (bulkGram n W))
  have hb (j) : d j ≤ e-η := (selectedRidgeRoot_le_largestNoiseRoot n W x y j).trans hd
  have rep {z : ℝ} (hz : e < z) :
      (bulkResolventTraces n W x y z).1 = ∑ j, w j/(z-d j) := by
    exact congrArg Prod.fst (bulkResolventTraces_spectral_sum n W hx hy
      (fun j ↦ (show d j < z by linarith [hb j]).ne'))
  rw [rep hs, rep (hs.trans hst), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, w j * ((t-s)/η^2) := by
      apply Finset.sum_le_sum
      intro j _
      exact pole_secant_le (blockSpectralWeight_nonneg _ _ _) hη (by linarith [hb j]) hst
    _ = (∑ j, w j) * ((t-s)/η^2) := (Finset.sum_mul ..).symm
    _ ≤ ((p : ℝ)/(n*x)) * ((t-s)/η^2) := mul_le_mul_of_nonneg_right
      (bulkSpectralWeight_total_bounds n W hx hy).1
      (div_nonneg (sub_nonneg.mpr hst.le) (sq_nonneg η))
    _ = _ := by ring

end Papers.arxiv_2612_50207.SphericalDesign
