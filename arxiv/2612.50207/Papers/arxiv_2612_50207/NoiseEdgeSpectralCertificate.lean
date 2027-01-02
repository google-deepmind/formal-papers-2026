/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EndpointNoiseMargin
import Mathlib.Tactic

/-! # Excluding noise roots by a polynomial norm bound

The sufficient norm bound below concerns a degree-two polynomial of the scaled
design. It can therefore be tested by strong convergence without taking the
inverse square root of an empirical Gram matrix.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix WithLp MeasureTheory Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {p q r : ℕ}
local notation "K" => Fin p ⊕ Fin q

/-- The shifted noise pencil is positive semidefinite precisely when all its
generalized roots are at most the shift. This includes equality and empty designs. -/
theorem bulkShiftedPencil_posSemidef_iff (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    (bulkShiftedPencil n W x y t).PosSemidef ↔
      ∀ j, selectedRidgeRoot x y j (bulkGram n W) ≤ t := by
  let S := bulkGram n W
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨F, hroot, _⟩ := selectedRidgeBasis_spec S hS hx hy
  change (t • B - C).PosSemidef ↔ ∀ j, selectedRidgeRoot x y j S ≤ t
  constructor
  · intro h j
    have hp := h.dotProduct_mulVec_nonneg (F.basis j)
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, B, C, F.eigen,
      dotProduct_smul, smul_eq_mul, F.orth, ite_true, mul_one, sub_nonneg] at hp
    exact (hroot j).ge.trans hp
  · intro h
    have hC : C.IsHermitian := by
      apply IsHermitian.ext
      intro a b
      cases a <;> cases b <;> first | exact hS.isHermitian.apply _ _ | simp [C, ridgeCrossMatrix]
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      ((F.metric_pos.isHermitian.smul (show IsSelfAdjoint t from rfl)).sub hC)
    intro v
    let c := F.basis.repr v
    let w := ∑ j, c j • F.basis j
    have hw : w = v := F.basis.sum_repr v
    have hden : w ⬝ᵥ (B *ᵥ w) = ∑ j, (c j)^2 := by
      simp [w, B, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
        dotProduct_smul, F.orth, mul_ite, sq]
    have hnum : w ⬝ᵥ (C *ᵥ w) = ∑ j, F.root j * (c j)^2 := by
      simp [w, C, mulVec_sum, mulVec_smul, F.eigen, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, F.orth, sq, mul_comm, mul_left_comm]
    change 0 ≤ star v ⬝ᵥ ((t • B - C) *ᵥ v)
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    rw [← hw, hnum, hden, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ((hroot j).le.trans (h j))
      (sq_nonneg _)

private theorem quadratic_nonneg_of_translate_norm {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) {R : ℝ} (hA : ‖R • 1 - A‖ ≤ R) (v : d → ℝ) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  let T := R • 1 - A
  let z := toLp 2 v
  have hq : v ⬝ᵥ (T *ᵥ v) ≤ R * ‖z‖ ^ 2 := calc
    _ = ⟪z, toEuclideanCLM (𝕜 := ℝ) T z⟫ := (inner_toEuclideanCLM T z z).symm
    _ ≤ ‖z‖ * ‖toEuclideanCLM (𝕜 := ℝ) T z‖ := real_inner_le_norm _ _
    _ ≤ ‖z‖ * (R * ‖z‖) := mul_le_mul_of_nonneg_left
      (((toEuclideanCLM (𝕜 := ℝ) T).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg z))) (norm_nonneg z)
    _ = _ := by ring
  dsimp only [T, z] at hq
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq] at hq
  linarith only [hq]

/-- Bounding the norm of the translated design polynomial by its translation
constant gives a non-strict upper bound on every sample noise root. -/
theorem noise_roots_le_of_polynomial_norm (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y t R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ‖R • 1 - (t • penalty p q x y +
      (viewDesign n W)ᵀ * observationForm r t * viewDesign n W)‖ ≤ R) :
    ∀ j, selectedRidgeRoot x y j (bulkGram n W) ≤ t := by
  let A := bulkShiftedPencil n W x y t
  have hA : ‖R • 1 - A‖ ≤ R := by
    rw [show A = t • penalty p q x y +
      (viewDesign n W)ᵀ * observationForm r t * viewDesign n W from pencil_design n W x y t]
    exact h
  have hS : (bulkGram n W).PosSemidef := by
    simpa only [bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨F,hroot,_⟩ := selectedRidgeBasis_spec (bulkGram n W) hS hx hy
  intro j
  have hq := quadratic_nonneg_of_translate_norm A hA (F.basis j)
  simp only [A, bulkShiftedPencil, sub_mulVec, smul_mulVec, dotProduct_sub,
    F.eigen, dotProduct_smul, smul_eq_mul, F.orth, ite_true, mul_one, sub_nonneg] at hq
  exact (hroot j).ge.trans hq

/-- A limiting polynomial norm strictly smaller than the translation constant
gives an upper bound on the sample noise roots with probability tending to one.
The row count and the Gram divisor may differ. -/
theorem noise_roots_upper_tail_of_polynomial_norm {p q m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    {x y t R L : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : L < R)
    (h : TendsToZeroInProbability P (fun n ω ↦
      ‖R • 1 - (t • penalty (p n) (q n) x y + (viewDesign n (W n ω))ᵀ *
        observationForm (m n) t * viewDesign n (W n ω))‖ - L)) :
    Tendsto (fun n ↦ P n {ω | ∃ j, t < selectedRidgeRoot x y j (bulkGram n (W n ω))})
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (R-L) (sub_pos.mpr hL))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro ω ⟨j,hj⟩
  simp only [Set.mem_ofPred_eq]
  apply le_trans _ (le_abs_self _)
  apply sub_le_sub_right _ L
  apply le_of_not_ge
  intro hnorm
  exact (not_le_of_gt hj) (noise_roots_le_of_polynomial_norm n (W n ω) hx hy hnorm j)

end Papers.arxiv_2612_50207.SphericalDesign
