/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EndpointNoiseMargin
public import Papers.arxiv_2612_50207.InversePerturbationBounds
import Mathlib.Tactic

/-! # Perturbing the two penalties in an exterior bulk pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

private theorem penalty_diagonal (x y : ℝ) :
    penalty p q x y = diagonal (Sum.elim (fun _ ↦ x) (fun _ ↦ y)) := by
  ext (i|i) (j|j) <;>
    simp [penalty, frame, Matrix.diagonal, Matrix.one_apply, fromBlocks, smul_eq_mul, mul_ite]

/-- A change in the two ridge penalties smaller than half the original spectral floor
leaves half that floor. The inverse difference is bounded by the resolvent identity. -/
theorem bulk_oracle_penalty_resolvent (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y x' y' t η : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hη : 0 < η)
    (he : BulkExterior n x y t η W) (hsmall : t * max |x'-x| |y'-y| ≤ (min x y * η)/2) :
    ((min x y * η)/2) • 1 ≤ bulkShiftedPencil n W x' y' t ∧
      ‖(bulkShiftedPencil n W x' y' t)⁻¹ - (bulkShiftedPencil n W x y t)⁻¹‖ ≤
        (1 / ((min x y * η)/2))^2 * (t * max |x'-x| |y'-y|) := by
  let H := bulkShiftedPencil n W x y t
  let H' := bulkShiftedPencil n W x' y' t
  let L := min x y * η
  let b := L/2
  let d : I → ℝ := Sum.elim (fun _ ↦ t*(x'-x)) (fun _ ↦ t*(y'-y))
  let δ := t * max |x'-x| |y'-y|
  have hL : 0 < L := mul_pos (lt_min hx hy) hη
  have hb : 0 < b := half_pos hL
  have hδ : 0 ≤ δ := mul_nonneg ht ((abs_nonneg _).trans (le_max_left _ _))
  have hdiag : H'-H = diagonal d := by
    let V := viewDesign n W
    have hrepr (a b' : ℝ) : bulkShiftedPencil n W a b' t =
        t • penalty p q a b' + Vᵀ * observationForm r t * V := pencil_design n W a b' t
    change bulkShiftedPencil n W x' y' t - bulkShiftedPencil n W x y t = _
    rw [hrepr, hrepr, add_sub_add_right_eq_sub, penalty_diagonal, penalty_diagonal,
      ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    congr 1
    funext i
    cases i <;> simp [d, mul_sub]
  have hd (i : I) : |d i| ≤ δ := by
    cases i with
    | inl i =>
      simpa only [d, Sum.elim_inl, abs_mul, abs_of_nonneg ht, δ] using
        mul_le_mul_of_nonneg_left (le_max_left |x'-x| |y'-y|) ht
    | inr i =>
      simpa only [d, Sum.elim_inr, abs_mul, abs_of_nonneg ht, δ] using
        mul_le_mul_of_nonneg_left (le_max_right |x'-x| |y'-y|) ht
  have hnorm : ‖H'-H‖ ≤ δ := by
    rw [hdiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hδ]
    exact hd
  have hfloor : L • 1 ≤ H := by
    by_cases hk : 0 < Fintype.card I
    · have h := (bulk_exterior_inverse W n hk (lt_min hx hy) hη
        (min_le_left x y) (min_le_right x y) (he ⟨0,hk⟩)).1
      change L • 1 ≤ bulkShiftedPencil n W x y t
      exact h.trans_eq (pencil_design n W x y t).symm
    · let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hk)
      exact (Subsingleton.elim _ _).le
  have hlower : (-b) • (1 : M) ≤ H'-H := by
    have hc : (-b) • (1 : M) = diagonal (fun _ ↦ -b) := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.diagonal]
    rw [hdiag, hc, Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr ((abs_le.mp ((hd i).trans hsmall)).1)
  have hfloor' : b • 1 ≤ H' := by
    have h := add_le_add hlower hfloor
    rwa [← add_smul, show -b+L = b by dsimp [b]; ring, sub_add_cancel] at h
  have h := posDef_and_inverse_norm_of_lower_bound H hL hfloor
  have h' := posDef_and_inverse_norm_of_lower_bound H' hb hfloor'
  have hi := inverse_sub_opNorm_le H' H h'.1.isUnit h.1.isUnit h'.2
    (h.2.trans (one_div_le_one_div_of_le hb (half_le_self hL.le)))
  exact ⟨hfloor', hi.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))⟩

/-- The perturbed penalties retain a positive distance from every noise root.
Apply the floor estimate at a slightly smaller spectral parameter and evaluate
the resulting positive quadratic form on each generalized eigenvector. -/
theorem bulk_oracle_penalty_exterior (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y x' y' t η : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (ht : 0 < t) (hη : 0 < η) (he : BulkExterior n x y t η W)
    (hsmall : t * max |x'-x| |y'-y| ≤ (min x y * (η/2))/2) :
    BulkExterior n x' y' t (min (η/2) (t/2)) W := by
  let d := min (η/2) (t/2)
  let s := t-d
  have hd : 0 < d := lt_min (half_pos hη) (half_pos ht)
  have hs : 0 ≤ s := sub_nonneg.mpr ((min_le_right _ _).trans (half_le_self ht.le))
  have he' : BulkExterior n x y s (η/2) W := by
    intro i
    dsimp only [s]
    linarith only [he i, show d ≤ η/2 from min_le_left _ _]
  have hsmall' := (mul_le_mul_of_nonneg_right (sub_le_self t hd.le)
    ((abs_nonneg (x'-x)).trans (le_max_left _ |y'-y|))).trans hsmall
  have hb := (bulk_oracle_penalty_resolvent n W hx hy hs (half_pos hη) he' hsmall').1
  let S := bulkGram n W
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x' y'
  let C := ridgeCrossMatrix S
  have hH : (s • B-C).PosSemidef :=
    (posDef_and_inverse_norm_of_lower_bound _
      (half_pos (mul_pos (lt_min hx hy) (half_pos hη))) hb).1.posSemidef
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨F, hf, _⟩ := selectedRidgeBasis_spec S hS hx' hy'
  intro i
  let v := F.basis i
  have hv : v ⬝ᵥ (B *ᵥ v) = 1 := by simpa [v,B] using F.orth i i
  have hek : C *ᵥ v = F.root i • (B *ᵥ v) := F.eigen i
  have h := hH.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, hek,
    dotProduct_smul, smul_eq_mul, hv, mul_one, sub_nonneg] at h
  change selectedRidgeRoot x' y' i S + d ≤ t
  rw [← hf i]
  exact le_sub_iff_add_le.mp h

end Papers.arxiv_2612_50207.SphericalDesign
