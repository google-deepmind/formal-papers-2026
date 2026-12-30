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

public import Papers.quantum_learning_and_measurement.StreamVelocity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complex tensor paths and order on independent products

The matrix path used for the contour has entries that are products
of affine complex functions. Tensor monotonicity follows by replacing
one positive factor at a time, leaving every other factor positive.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    {X Y : ∀ i, Mat (n i)}

/-- Complex derivative of the tensor amplitude at any argument. -/
theorem tensor_deriv (V U : ∀ i, Mat (n i)) (z : ℂ) (x y : ∀ i, n i) :
    HasDerivAt (fun a : ℂ => Stream.tensor (fun i => V i + a • U i) x y)
      (Stream.velocity Finset.univ (fun i => V i + z • U i) U x y) z := by
  have h (i : ι) : HasDerivAt
      (fun a : ℂ => (V i + a • U i) (x i) (y i)) (U i (x i) (y i)) z := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' z).mul_const (U i (x i) (y i))).const_add (V i (x i) (y i))
  rw [Stream.velocity, Matrix.sum_apply]
  simp only [Stream.slot_apply, mul_comm (U _ _ _), Stream.tensor_apply]
  exact HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i)

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

omit [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem tensor_mono [∀ i, Finite (n i)] (hx : ∀ i, (X i).PosSemidef) (he : ∀ i, X i ≤ Y i) :
    Stream.tensor X ≤ Stream.tensor Y := by
  classical
  let P (s : Finset ι) := fun i => if i ∈ s then Y i else X i
  have hp (s : Finset ι) (i : ι) : (P s i).PosSemidef := by
    unfold P
    split
    · exact Matrix.nonneg_iff_posSemidef.mp ((hx i).nonneg.trans (he i))
    · exact hx i
  have h (s : Finset ι) : Stream.tensor X ≤ Stream.tensor (P s) := by
    induction s using Finset.induction_on with
    | empty => simp [P]
    | @insert i s hi ih =>
      have hy : P (insert i s) = Function.update (P s) i (Y i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [P]
        · simp [P, hj]
      have hX : Function.update (P s) i (X i) = P s := by
        have h : X i = P s i := by simp [P, hi]
        rw [h, Function.update_eq_self]
      have hd := Stream.slot_psd (hp s) (Matrix.le_iff.mp (he i))
      rw [Stream.slot_sub, Stream.slot, Stream.slot, ← hy, hX] at hd
      exact ih.trans (Matrix.le_iff.mpr hd)
  simpa [P] using h Finset.univ

omit [∀ i, DecidableEq (n i)] in
/-- Tensor the deterministic majorants and pair with any positive word
total. No separate normalization of that word is needed. -/
theorem tensor_bound {T : Mat (∀ i, n i)} (ht : T.PosSemidef) (a : ι → ℝ)
    (hx : ∀ i, (X i).PosSemidef) (he : ∀ i, (a i • Y i - X i).PosSemidef) :
    rp T (Stream.tensor X) ≤ rp T (Stream.tensor Y) * ∏ i, a i := by
  have h := tensor_mono (Y := fun i => a i • Y i) hx (fun i => Matrix.le_iff.mpr (he i))
  have h' := rp_nonneg ht (Matrix.le_iff.mp h)
  rwa [Stream.tensor_smul, rp_sub, rp_smul, mul_comm, sub_nonneg] at h'

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
