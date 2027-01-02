/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingAngleBound
public import Papers.arxiv_2612_50207.RankOneProjector
import Mathlib.Tactic

/-! # Inverting the shifted matrix on the leading and complementary eigenspaces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.OrderedPencilBasis
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d] {H : Matrix d d ℝ}
local notation "N" => Fintype.card d
local notation:max "lead" dim:arg => Fin.castLE dim (0 : Fin 2)
local notation:max "nextRoot" dim:arg => Fin.castLE dim (1 : Fin 2)

variable (F : OrderedPencilBasis H 1)

/-- Adding the leading projector replaces the zero eigenvalue of the shifted
matrix by one and preserves its action on the orthogonal complement. -/
noncomputable def shiftedLeadingMatrix (dim : 2 ≤ N) : Matrix d d ℝ :=
  H - F.root (lead dim) • 1 + unitVectorProjector (F.basis (lead dim))

private theorem euclidean_orth (i j : Fin N) :
    F.basis i ⬝ᵥ F.basis j = if i = j then 1 else 0 := by
  simpa only [one_mulVec] using F.orth i j

/-- The eigenvalues of the shifted matrix in its original orthonormal eigenbasis. -/
theorem shiftedLeadingMatrix_mulVec_basis (dim : 2 ≤ N) (j : Fin N) :
    F.shiftedLeadingMatrix dim *ᵥ F.basis j =
      (if j = lead dim then 1 else F.root j - F.root (lead dim)) • F.basis j := by
  rw [shiftedLeadingMatrix, add_mulVec, sub_mulVec, smul_mulVec, F.eigen, one_mulVec,
    unitVectorProjector_mulVec, F.euclidean_orth]
  by_cases h : j = lead dim
  · simp [h]
  · simp [h, Ne.symm h, sub_smul]

private theorem gap_le_root_sub (dim : 2 ≤ N) {g : ℝ}
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) (j : Fin N) (hj : j ≠ lead dim) :
    g ≤ F.root (lead dim) - F.root j := by
  have hj' : nextRoot dim ≤ j := by
    change 1 ≤ j.val
    by_contra! h
    exact hj (Fin.ext (by change j.val = 0; omega))
  exact hgap.trans (sub_le_sub_left (F.decreasing hj') _)

private theorem shifted_weight_ne_zero (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) (j : Fin N) :
    (if j = lead dim then 1 else F.root j - F.root (lead dim)) ≠ 0 := by
  split_ifs with h
  · exact one_ne_zero
  · have h' := F.gap_le_root_sub dim hgap j h
    linarith

private theorem inv_weight_le (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) (j : Fin N) (hj : j ≠ lead dim) :
    |(F.root j - F.root (lead dim))⁻¹| ≤ 1/g := by
  have hsep := F.gap_le_root_sub dim hgap j hj
  rw [abs_inv, abs_sub_comm, abs_of_pos (hg.trans_le hsep), one_div]
  exact inv_anti₀ hg hsep

private theorem spectral_coeff (L : Matrix d d ℝ) (a : Fin N → ℝ)
    (hL : ∀ j, L *ᵥ F.basis j = a j • F.basis j) (v : d → ℝ) (j : Fin N) :
    F.basis.repr (L *ᵥ v) j = a j * F.basis.repr v j := by
  calc
    _ = F.basis j ⬝ᵥ (L *ᵥ (∑ i, F.basis.repr v i • F.basis i)) := by
      rw [F.basis.sum_repr, F.repr_eq_dotProduct]
    _ = _ := by
      simp only [mulVec_sum, mulVec_smul, hL, dotProduct_sum, dotProduct_smul,
        F.euclidean_orth, smul_eq_mul, mul_ite]
      simp [mul_comm]

/-- A positive leading gap makes the shifted matrix invertible. -/
theorem shiftedLeadingMatrix_isUnit (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) :
    IsUnit (F.shiftedLeadingMatrix dim) := by
  apply mulVec_injective_iff_isUnit.mp
  intro v w hv
  apply F.basis.repr.injective
  ext j
  have h := congrArg (fun z ↦ F.basis.repr z j) hv
  simp only [F.spectral_coeff _ _ (F.shiftedLeadingMatrix_mulVec_basis dim)] at h
  exact mul_left_cancel₀ (F.shifted_weight_ne_zero dim hg hgap j) h

/-- The inverse acts by one on the leading line and by reciprocal root differences
on every complementary basis vector. -/
theorem shiftedLeadingMatrix_inv_mulVec_basis (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) (j : Fin N) :
    (F.shiftedLeadingMatrix dim)⁻¹ *ᵥ F.basis j =
      (if j = lead dim then 1 else (F.root j - F.root (lead dim))⁻¹) • F.basis j := by
  let T := F.shiftedLeadingMatrix dim
  have hT := F.shiftedLeadingMatrix_isUnit dim hg hgap
  apply (mulVec_injective_iff_isUnit.mpr hT)
  rw [mulVec_mulVec, mul_nonsing_inv _ (T.isUnit_iff_isUnit_det.mp hT), one_mulVec,
    mulVec_smul, F.shiftedLeadingMatrix_mulVec_basis, smul_smul]
  by_cases hj : j = lead dim
  · simp [hj]
  · have hz := F.shifted_weight_ne_zero dim hg hgap j
    simp only [ite_eq_right hj] at hz ⊢
    rw [inv_mul_cancel₀ hz, one_smul]

private theorem norm_sq_coords (v : d → ℝ) :
    ‖toLp 2 v‖^2 = ∑ j, (F.basis.repr v j)^2 := by
  calc
    _ = v ⬝ᵥ (∑ j, F.basis.repr v j • F.basis j) := by
      rw [F.basis.sum_repr, dot_self_eq_normSq]
    _ = _ := by
      rw [dotProduct_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [dotProduct_smul, dotProduct_comm v, ← F.repr_eq_dotProduct, smul_eq_mul, sq]

private theorem spectral_opNorm_le (L : Matrix d d ℝ) (a : Fin N → ℝ)
    (hL : ∀ j, L *ᵥ F.basis j = a j • F.basis j) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ j, |a j| ≤ c) : ‖L‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro w
  let v := ofLp w
  change ‖toLp 2 (L *ᵥ v)‖ ≤ c * ‖toLp 2 v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [F.norm_sq_coords, mul_pow, F.norm_sq_coords, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [F.spectral_coeff L a hL, mul_pow]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  rw [sq_abs] at hsq
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- The inverse has norm at most the larger of one and the reciprocal gap. -/
theorem shiftedLeadingMatrix_inv_opNorm_le (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) :
    ‖(F.shiftedLeadingMatrix dim)⁻¹‖ ≤ max 1 (1/g) := by
  apply F.spectral_opNorm_le _ _ (F.shiftedLeadingMatrix_inv_mulVec_basis dim hg hgap)
    (zero_le_one.trans (le_max_left _ _))
  intro j
  by_cases hj : j = lead dim
  · simp [hj]
  · simpa only [ite_eq_right hj] using (F.inv_weight_le dim hg hgap j hj).trans (le_max_right 1 _)

/-- Removing the leading projector sets its inverse weight to zero. -/
theorem shiftedLeadingMatrix_inv_sub_projector_mulVec_basis (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) (j : Fin N) :
    ((F.shiftedLeadingMatrix dim)⁻¹ - unitVectorProjector (F.basis (lead dim))) *ᵥ F.basis j =
      (if j = lead dim then 0 else (F.root j - F.root (lead dim))⁻¹) • F.basis j := by
  rw [sub_mulVec, F.shiftedLeadingMatrix_inv_mulVec_basis dim hg hgap j,
    unitVectorProjector_mulVec, F.euclidean_orth]
  by_cases hj : j = lead dim
  · simp [hj]
  · simp [hj, Ne.symm hj]

/-- Subtracting the leading projector leaves only the reciprocal complementary gaps. -/
theorem shiftedLeadingMatrix_inv_sub_projector_opNorm_le (dim : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root (lead dim) - F.root (nextRoot dim)) :
    ‖(F.shiftedLeadingMatrix dim)⁻¹ - unitVectorProjector (F.basis (lead dim))‖ ≤ 1/g := by
  apply F.spectral_opNorm_le _ _ (F.shiftedLeadingMatrix_inv_sub_projector_mulVec_basis dim hg hgap)
    (by positivity)
  intro j
  by_cases hj : j = lead dim
  · simp [hj, hg.le]
  · simpa only [ite_eq_right hj] using F.inv_weight_le dim hg hgap j hj

private theorem abs_weight_le_opNorm (L : Matrix d d ℝ) (j : Fin N) {a : ℝ}
    (hL : L *ᵥ F.basis j = a • F.basis j) : |a| ≤ ‖L‖ := by
  have hu : ‖toLp 2 (F.basis j)‖ = 1 := by
    have hs : ‖toLp 2 (F.basis j)‖^2 = 1 := by
      simpa [one_mulVec, dot_self_eq_normSq] using F.orth j j
    nlinarith only [hs, norm_nonneg (toLp 2 (F.basis j))]
  have h := L.l2_opNorm_mulVec (toLp 2 (F.basis j))
  change ‖toLp 2 (L *ᵥ F.basis j)‖ ≤ ‖L‖ * ‖toLp 2 (F.basis j)‖ at h
  simpa only [hL, toLp_smul, norm_smul, Real.norm_eq_abs, hu, mul_one] using h

omit [DecidableEq d] in
private theorem next_ne_lead (dim : 2 ≤ N) : nextRoot dim ≠ lead dim := by
  intro he
  have h := congrArg Fin.val he
  change 1 = 0 at h
  omega

/-- The leading and second basis vectors attain the two candidate inverse norms. -/
theorem shiftedLeadingMatrix_inv_opNorm_eq (dim : 2 ≤ N)
    (hgap : 0 < F.root (lead dim) - F.root (nextRoot dim)) :
    ‖(F.shiftedLeadingMatrix dim)⁻¹‖ = max 1 (1/(F.root (lead dim) - F.root (nextRoot dim))) := by
  apply le_antisymm (F.shiftedLeadingMatrix_inv_opNorm_le dim hgap le_rfl)
  apply max_le
  · have h := F.abs_weight_le_opNorm _ _ (F.shiftedLeadingMatrix_inv_mulVec_basis dim hgap
        le_rfl (lead dim))
    simpa using h
  · have h := F.abs_weight_le_opNorm _ _ (F.shiftedLeadingMatrix_inv_mulVec_basis dim hgap
        le_rfl (nextRoot dim))
    rw [ite_eq_right (next_ne_lead dim), abs_inv, abs_sub_comm, abs_of_pos hgap, ← one_div] at h
    exact h

/-- The reciprocal observed gap is the exact reduced norm, attained on the second basis vector. -/
theorem shiftedLeadingMatrix_inv_sub_projector_opNorm_eq (dim : 2 ≤ N)
    (hgap : 0 < F.root (lead dim) - F.root (nextRoot dim)) :
    ‖(F.shiftedLeadingMatrix dim)⁻¹ - unitVectorProjector (F.basis (lead dim))‖ =
      1/(F.root (lead dim) - F.root (nextRoot dim)) := by
  apply le_antisymm (F.shiftedLeadingMatrix_inv_sub_projector_opNorm_le dim hgap le_rfl)
  have h := F.abs_weight_le_opNorm _ _ (F.shiftedLeadingMatrix_inv_sub_projector_mulVec_basis dim
    hgap le_rfl (nextRoot dim))
  rw [ite_eq_right (next_ne_lead dim), abs_inv, abs_sub_comm, abs_of_pos hgap, ← one_div] at h
  exact h

/-- A tied leading root leaves a zero complementary direction, so the positive-gap
condition is also necessary for the ordinary inverse to exist. -/
theorem shiftedLeadingMatrix_isUnit_iff (dim : 2 ≤ N) :
    IsUnit (F.shiftedLeadingMatrix dim) ↔ 0 < F.root (lead dim) - F.root (nextRoot dim) := by
  constructor
  · intro hT
    by_contra! hgap
    have hle : lead dim ≤ nextRoot dim := by change (0 : ℕ) ≤ 1; decide
    have heq : F.root (nextRoot dim) - F.root (lead dim) = 0 := by
      linarith only [hgap, F.decreasing hle]
    have hzero : F.shiftedLeadingMatrix dim *ᵥ F.basis (nextRoot dim) =
        F.shiftedLeadingMatrix dim *ᵥ 0 := by
      rw [F.shiftedLeadingMatrix_mulVec_basis, ite_eq_right (next_ne_lead dim), heq, zero_smul,
        mulVec_zero]
    exact F.basis.ne_zero _ ((mulVec_injective_iff_isUnit.mpr hT) hzero)
  · intro hg
    exact F.shiftedLeadingMatrix_isUnit dim hg le_rfl

end Papers.arxiv_2612_50207.OrderedPencilBasis
