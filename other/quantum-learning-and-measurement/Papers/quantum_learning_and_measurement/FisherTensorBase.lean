/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PhaseTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local information and the Gram matrices of product amplitudes

A derivative is inserted in each slot and the insertions are summed before
squaring. All outcomes are retained. Division by zero contributes zero,
as in the convention for information at the given point.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k Ω : Type*} {M : ℕ}

/-- One nonconstant factor in a string of identical factors. -/
def slot (i : Fin M) (X D : Mat n) : Mat (Fin M → n) :=
  tensor (Function.update (fun _ => X) i D)

/-- First-order term of the tensor power. -/
def tangent (M : ℕ) (X D : Mat n) : Mat (Fin M → n) :=
  ∑ i : Fin M, tensor (Function.update (fun _ => X) i D)

/-- Information of a finite family of joint effects. -/
def fisher [Fintype n] [Fintype Ω] (H : Ω → Mat (Fin M → n)) (X D : Mat n) : ℝ :=
  ∑ y, rp (H y) (tangent M X D) ^ 2 / rp (H y) (copies M X)

lemma slot_apply (i : Fin M) (X D : Mat n) (x y : Fin M → n) :
    slot i X D x y = D (x i) (y i) *
      ∏ j ∈ Finset.univ.erase i, X (x j) (y j) := by
  rw [slot, tensor, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma slot_add (i : Fin M) (X D E : Mat n) :
    slot i X (D + E) = slot i X D + slot i X E := by
  ext x y
  rw [Matrix.add_apply, slot_apply, slot_apply, slot_apply, Matrix.add_apply, add_mul]

lemma slot_smul (i : Fin M) (X D : Mat n) (c : ℂ) :
    slot i X (c • D) = c • slot i X D := by
  ext x y
  rw [Matrix.smul_apply, slot_apply, slot_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]

lemma slot_adj (i : Fin M) (X D : Mat n) :
    (slot i X D)ᴴ = slot i Xᴴ Dᴴ := by
  ext x y
  simp [slot_apply]

lemma slot_self (i : Fin M) (X : Mat n) : slot i X X = copies M X := by
  unfold slot copies
  congr 1
  exact Function.update_eq_self i (fun _ => X)

lemma tangent_slots (M : ℕ) (X D : Mat n) : tangent M X D = ∑ i : Fin M, slot i X D := rfl

lemma tangent_add (M : ℕ) (X D E : Mat n) :
    tangent M X (D + E) = tangent M X D + tangent M X E := by
  simp only [tangent_slots, slot_add, Finset.sum_add_distrib]

lemma tangent_adj (M : ℕ) (X D : Mat n) :
    (tangent M X D)ᴴ = tangent M Xᴴ Dᴴ := by
  simp only [tangent_slots, conjTranspose_sum, slot_adj]

/-- A rectangular tensor, with no rank assumption on its columns. -/
def rect (Y : Fin M → Matrix n k ℂ) : Matrix (Fin M → n) (Fin M → k) ℂ :=
  Matrix.of fun i j => ∏ t, Y t (i t) (j t)

/-- `amplitude` is given by `rect fun _ => U`. -/
def amplitude (M : ℕ) (U : Matrix n k ℂ) : Matrix (Fin M → n) (Fin M → k) ℂ :=
  rect fun _ => U

/-- `insertion` is given by `rect (Function.update (fun _ => U) i W)`. -/
def insertion (i : Fin M) (U W : Matrix n k ℂ) : Matrix (Fin M → n) (Fin M → k) ℂ :=
  rect (Function.update (fun _ => U) i W)

/-- The amplitude derivative, with all positions added coherently. -/
def velocity (M : ℕ) (U W : Matrix n k ℂ) : Matrix (Fin M → n) (Fin M → k) ℂ :=
  ∑ i : Fin M, insertion i U W

variable [Fintype k]

/-- The product over private column indices factors independently. -/
theorem rect_gram (Y Z : Fin M → Matrix n k ℂ) :
    rect Y * (rect Z)ᴴ = tensor (fun t => Y t * (Z t)ᴴ) := by
  ext i j
  simp only [rect, tensor, Matrix.mul_apply, of_apply, conjTranspose_apply,
    star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin M => k)
    (fun t a => Y t (i t) a * star (Z t (j t) a))).symm

lemma amplitude_gram (M : ℕ) (U : Matrix n k ℂ) :
    amplitude M U * (amplitude M U)ᴴ = copies M (U * Uᴴ) :=
  rect_gram _ _

lemma insertion_gram (i : Fin M) (U W : Matrix n k ℂ) :
    insertion i U W * (insertion i U W)ᴴ = slot i (U * Uᴴ) (W * Wᴴ) := by
  rw [insertion, slot, rect_gram]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

lemma insertion_overlap (i : Fin M) (U W : Matrix n k ℂ) :
    insertion i U W * (amplitude M U)ᴴ = slot i (U * Uᴴ) (W * Uᴴ) := by
  rw [insertion, amplitude, slot, rect_gram]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem velocity_overlap (M : ℕ) (U W : Matrix n k ℂ) :
    velocity M U W * (amplitude M U)ᴴ = tangent M (U * Uᴴ) (W * Uᴴ) := by
  simp only [velocity, Matrix.sum_mul, tangent_slots, insertion_overlap]

/-- `energy` is given by `velocity M U W * (velocity M U W)ᴴ`. -/
def energy (M : ℕ) (U W : Matrix n k ℂ) : Mat (Fin M → n) :=
  velocity M U W * (velocity M U W)ᴴ

lemma energy_psd (M : ℕ) (U W : Matrix n k ℂ) :
    (energy M U W).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

/-- Block positivity linking the aggregate overlap and the aggregate energy. -/
theorem velocity_block (M : ℕ) (U W : Matrix n k ℂ) :
    (fromBlocks (energy M U W) (tangent M (U * Uᴴ) (W * Uᴴ))
      (tangent M (U * Uᴴ) (W * Uᴴ))ᴴ (copies M (U * Uᴴ))).PosSemidef := by
  rw [energy, ← amplitude_gram, ← velocity_overlap, conjTranspose_mul,
    conjTranspose_conjTranspose, ← fromRows_mul_fromCols,
    ← conjTranspose_fromRows_eq_fromCols_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

variable [Fintype n] [Fintype Ω]

omit [Fintype k] [Fintype Ω] in
lemma outcome_le {H A J X : Mat n} (hh : H.PosSemidef)
    (h : (fromBlocks A J Jᴴ X).PosSemidef) :
    rp H (J + Jᴴ) ^ 2 / rp H X ≤ 4 * rp H A := by
  have ha := rp_nonneg hh (psd_corner_left h)
  rcases (rp_nonneg hh (psd_corner_right h)).eq_or_lt with hzero | hp
  · rw [← hzero, div_zero]
    positivity
  rw [rp_add, rp_conj hh.isHermitian, div_le_iff₀ hp]
  have hr : rp H J ^ 2 ≤ ‖(H * J).trace‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  linarith only [hr.trans (block_cauchy hh h)]

omit [Fintype k] in
lemma rp_sum (A : Mat n) (B : Ω → Mat n) :
    rp A (∑ y, B y) = ∑ y, rp A (B y) := by
  simp only [rp, Matrix.mul_sum, trace_sum, Complex.re_sum]

omit [Fintype k] [Fintype n] in
lemma effects_psd {H : Ω → Mat n} (hh : ∀ y, (H y).PosSemidef) :
    (∑ y, H y).PosSemidef := by
  classical
  exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun y _ => (hh y).nonneg)

/-- The full finite-outcome information is bounded by four times the
tested energy. No assumption on the derivative of total mass is used. -/
theorem fisher_le_energy {H : Ω → Mat (Fin M → n)} {U W : Matrix n k ℂ} {X D : Mat n}
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) :
    fisher H X D ≤ 4 * rp (∑ y, H y) (energy M U W) := by
  have hadj : (tangent M (U * Uᴴ) (W * Uᴴ))ᴴ = tangent M (U * Uᴴ) (U * Wᴴ) := by
    rw [tangent_adj, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  rw [fisher, rp_comm, rp_sum, Finset.mul_sum, hX, hD, tangent_add, ← hadj]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [rp_comm (energy M U W)]
  exact outcome_le (hH y) (velocity_block M U W)


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
