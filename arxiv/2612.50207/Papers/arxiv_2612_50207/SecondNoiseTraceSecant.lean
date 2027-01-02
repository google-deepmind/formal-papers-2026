/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NoiseTraceSecant
import Mathlib.Tactic

/-! # Marginal trace secants with one exceptional noise root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "J" => Fin (Fintype.card I)

/-- The first marginal weight of an individual noise direction is at most
the reciprocal of the Gram divisor times the smaller ridge penalty. -/
theorem bulkSpectralWeight_fst_le (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (j : J) :
    blockSpectralWeight n Sum.inl (selectedRidgeDirection x y j (bulkGram n W)) ≤
      1/((n : ℝ)*min x y) := by
  let S := bulkGram n W
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  obtain ⟨F, _, hv⟩ := selectedRidgeBasis_spec S hS hx hy
  let v := F.basis j
  have hnorm : v ⬝ᵥ (B *ᵥ v) = 1 := by simpa [v, B] using F.orth j j
  have hB : min x y • 1 ≤ B := ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl)
    (hS.submatrix Sum.inr) (min_le_left _ _) (min_le_right _ _)
  have hm := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm, sub_nonneg] at hm
  have hvv : v ⬝ᵥ v ≤ 1/min x y := (le_div_iff₀ (lt_min hx hy)).mpr (by linarith only [hm])
  have hsum : blockSpectralWeight n Sum.inl v + blockSpectralWeight n Sum.inr v ≤
      (1/min x y)/n := by
    simpa only [blockSpectralWeight, ← add_div, dotProduct, Fintype.sum_sum_type, sq] using
      div_le_div_of_nonneg_right hvv (Nat.cast_nonneg n)
  change blockSpectralWeight n Sum.inl (selectedRidgeDirection x y j S) ≤ _
  rw [← hv j]
  calc
    _ ≤ blockSpectralWeight n Sum.inl v + blockSpectralWeight n Sum.inr v :=
      le_add_of_nonneg_right (blockSpectralWeight_nonneg ..)
    _ ≤ _ := hsum
    _ = _ := by rw [div_div, mul_comm (min x y)]

private theorem pole_change_le {w d η s t : ℝ} (hw : 0 ≤ w) (hη : 0 < η)
    (hs : η ≤ s-d) (hst : s < t) : w/(s-d) - w/(t-d) ≤ w * ((t-s)/η^2) := by
  have ht : η ≤ t-d := by linarith
  have sd := hη.trans_le hs
  have td := hη.trans_le ht
  have den : η^2 ≤ (s-d)*(t-d) := by
    rw [sq]
    exact mul_le_mul hs ht hη.le sd.le
  calc
    _ = w*((t-s)/((s-d)*(t-d))) := by field_simp [sd.ne',td.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hst.le) (sq_pos_of_pos hη) den) hw

private theorem sum_zeroth_le (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ j : Fin k, if j.val = 0 then c else 0) ≤ c := by
  cases k with
  | zero => simpa using hc
  | succ k => simp

/-- If all nonleading roots are at most e−η, the leading root contributes only
an additional term of order 1/n to the exterior marginal trace secant. -/
theorem bulkResolventTraces_fst_secant_le_of_nonleading (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y e η s t : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (hs : e < s)
    (hst : s < t) (hall : ∀ j, selectedRidgeRoot x y j (bulkGram n W) ≤ (e+s)/2)
    (htail : ∀ j : J, 1 ≤ j.val → selectedRidgeRoot x y j (bulkGram n W) ≤ e-η) :
    (bulkResolventTraces n W x y s).1 - (bulkResolventTraces n W x y t).1 ≤
      (((p : ℝ)/(n*x))/η^2 + 4/((n : ℝ)*min x y*(s-e)^2))*(t-s) := by
  classical
  let d (j : J) := selectedRidgeRoot x y j (bulkGram n W)
  let w (j : J) := blockSpectralWeight n Sum.inl (selectedRidgeDirection x y j (bulkGram n W))
  let L := (t-s)/η^2
  let H := (t-s)/((s-e)/2)^2
  let C := (1/((n : ℝ)*min x y))*H
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr hst.le) (sq_nonneg η)
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hst.le) (sq_nonneg _)
  have hc : 0 ≤ C := mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n)
    (lt_min hx hy).le)) hH
  have hw (j : J) : 0 ≤ w j := blockSpectralWeight_nonneg ..
  have hmain (j : J) : (s-e)/2 ≤ s-d j := by dsimp [d]; linarith only [hall j]
  have rep {z : ℝ} (hz : s ≤ z) :
      (bulkResolventTraces n W x y z).1 = ∑ j, w j/(z-d j) := by
    exact congrArg Prod.fst (bulkResolventTraces_spectral_sum n W hx hy
      (fun j ↦ (show d j < z by linarith only [hmain j,hs,hz]).ne'))
  rw [rep le_rfl, rep hst.le, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, (w j*L + if j.val = 0 then C else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj]
        exact (pole_change_le (hw j) (half_pos (sub_pos.mpr hs)) (hmain j) hst).trans
          ((mul_le_mul_of_nonneg_right (bulkSpectralWeight_fst_le n W hx hy j) hH).trans
            (le_add_of_nonneg_left (mul_nonneg (hw j) hL)))
      · rw [ite_eq_right hj,add_zero]
        have htail' : d j ≤ e-η := htail j (by omega)
        exact pole_change_le (hw j) hη (by linarith only [htail',hs]) hst
    _ = (∑ j, w j)*L + ∑ j : J, (if j.val = 0 then C else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_mul]
    _ ≤ ((p : ℝ)/(n*x))*L + C := add_le_add
      (mul_le_mul_of_nonneg_right (bulkSpectralWeight_total_bounds n W hx hy).1 hL)
      (sum_zeroth_le _ hc)
    _ = _ := by
      dsimp [L,C,H]
      by_cases hn : n = 0
      · simp [hn]
      · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp [hn', hx.ne', (lt_min hx hy).ne', (sub_pos.mpr hs).ne', hη.ne']
        ring

end Papers.arxiv_2612_50207.SphericalDesign
