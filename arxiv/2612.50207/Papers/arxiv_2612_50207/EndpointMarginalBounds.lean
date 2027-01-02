/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkRowInverse
public import Papers.arxiv_2612_50207.InversePerturbationBounds
import Mathlib.Tactic

/-! # Marginal resolvent bounds at the threshold one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

private theorem penalty_norm_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖penalty p q x y‖ ≤ max x y := by
  let d : I → ℝ := Sum.elim (fun _ ↦ x) (fun _ ↦ y)
  have hdiag : penalty p q x y = diagonal d := by
    ext (i|i) (j|j) <;>
      simp [penalty, frame, d, Matrix.diagonal, Matrix.one_apply, fromBlocks, smul_eq_mul, mul_ite]
  rw [hdiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (hx.trans (le_max_left x y))]
  rintro (i|i)
  · simp [d, Real.norm_eq_abs, abs_of_nonneg hx]
  · simp [d, Real.norm_eq_abs, abs_of_nonneg hy]

private theorem pencil_sub_one (n : ℕ) (W : Matrix (Fin r) I ℝ) (x y t : ℝ) :
    bulkShiftedPencil n W x y t - bulkShiftedPencil n W x y 1 =
      (t-1) • (penalty p q x y + (viewDesign n W)ᵀ * viewDesign n W) := by
  let V := viewDesign n W
  have hE : observationForm r t - observationForm r 1 = (t-1) • 1 := by
    ext (i|i) (j|j) <;>
      simp [observationForm, Matrix.one_apply, fromBlocks, smul_eq_mul, mul_ite] <;>
      split <;> simp_all
  have hrepr (s : ℝ) : bulkShiftedPencil n W x y s =
      s • penalty p q x y + Vᵀ * observationForm r s * V := pencil_design n W x y s
  rw [hrepr, hrepr, smul_add, sub_smul]
  have hg : Vᵀ * observationForm r t * V - Vᵀ * observationForm r 1 * V =
      (t-1) • (Vᵀ * V) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hE, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  change _ = _ + ((t-1) • (Vᵀ * V))
  rw [← hg]
  abel

/-- Positive penalties bound the inverse pencil at one. On a bounded design, its change
above one is at most a constant times the distance to one. -/
theorem bulkShiftedPencil_inv_sub_one_norm_le (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t M : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t)
    (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M) :
    ‖(bulkShiftedPencil n W x y t)⁻¹ - (bulkShiftedPencil n W x y 1)⁻¹‖ ≤
      ((min x y)⁻¹ ^ 2 * (max x y + M ^ 2)) * (t-1) := by
  let V := viewDesign n W
  have hV : ‖V‖ ≤ M := (viewDesign_norm_le n W).trans hW
  have hV2 : ‖Vᵀ * V‖ ≤ M^2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg V) hV 2
  have hℓ : 0 < min x y := lt_min hx hy
  have bound (s : ℝ) (hs : 1 ≤ s) : (bulkShiftedPencil n W x y s).PosDef ∧
      ‖(bulkShiftedPencil n W x y s)⁻¹‖ ≤ (min x y)⁻¹ := by
    have hb := posDef_and_inverse_norm_of_lower_bound _
      (mul_pos (zero_lt_one.trans_le hs) hℓ)
      (bulkShiftedPencil_lower_bound n W (min_le_left x y) (min_le_right x y) hs)
    refine ⟨hb.1, hb.2.trans ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le hℓ (le_mul_of_one_le_left hℓ.le hs)
  have ht' := bound t ht
  have h₁ := bound 1 le_rfl
  have hdiff := inverse_sub_opNorm_le _ _ ht'.1.isUnit h₁.1.isUnit ht'.2 h₁.2
  rw [pencil_sub_one, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)] at hdiff
  have hmetric : ‖penalty p q x y + Vᵀ * V‖ ≤ max x y + M^2 :=
    (norm_add_le _ _).trans (add_le_add (penalty_norm_le hx.le hy.le) hV2)
  exact hdiff.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmetric (sub_nonneg.mpr ht)) (sq_nonneg _)).trans_eq (by ring))

private theorem diag_entry_bound (A : Matrix I I ℝ) (a : I) : |A a a| ≤ ‖A‖ := by
  let e := EuclideanSpace.single a (1 : ℝ)
  let z := toLp 2 (A *ᵥ ofLp e)
  have h₁ : |z a| ≤ ‖z‖ := PiLp.norm_apply_le z a
  have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
  simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂

/-- A normalized trace on m coordinates inherits the inverse bound with factor m/n. -/
theorem bulkResolventTrace_sub_one_abs_le (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {m : ℕ} (f : Fin m → I) {x y t M : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M) :
    |bulkResolventTrace n W x y f t - bulkResolventTrace n W x y f 1| ≤
      ((m : ℝ)/n) * (((min x y)⁻¹ ^ 2 * (max x y + M^2)) * (t-1)) := by
  let R (s : ℝ) := (bulkShiftedPencil n W x y s)⁻¹
  let A := R t - R 1
  have hsum : |∑ i, A (f i) (f i)| ≤ (m : ℝ) * ‖A‖ := by
    calc
      _ ≤ ∑ i, |A (f i) (f i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, ‖A‖ := Finset.sum_le_sum fun i _ ↦ diag_entry_bound A (f i)
      _ = _ := by simp
  change |(∑ i, R t (f i) (f i)) / (n : ℝ) - (∑ i, R 1 (f i) (f i)) / n| ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  have hnorm := bulkShiftedPencil_inv_sub_one_norm_le n W hx hy ht hW
  calc
    _ ≤ ((m : ℝ) * ‖A‖) / n := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)
    _ = ((m : ℝ)/n) * ‖A‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- Simultaneous continuity bound for the two marginal traces in the product metric. -/
theorem bulkResolventTraces_dist_one_le (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t M D : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t)
    (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M) (hp : (p : ℝ)/n ≤ D) (hq : (q : ℝ)/n ≤ D) :
    dist (bulkResolventTraces n W x y t) (bulkResolventTraces n W x y 1) ≤
      (D * ((min x y)⁻¹ ^ 2 * (max x y + M^2))) * (t-1) := by
  have hxy : 0 ≤ max x y := hx.le.trans (le_max_left x y)
  have hK : 0 ≤ ((min x y)⁻¹ ^ 2 * (max x y + M^2)) * (t-1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hxy (sq_nonneg M))) (sub_nonneg.mpr ht)
  have step {m : ℕ} (f : Fin m → I) (hm : (m : ℝ)/n ≤ D) :=
    (bulkResolventTrace_sub_one_abs_le n W f hx hy ht hW).trans
      (mul_le_mul_of_nonneg_right hm hK)
  rw [mul_assoc D]
  exact max_le (step Sum.inl hp) (step Sum.inr hq)

end Papers.arxiv_2612_50207.SphericalDesign
