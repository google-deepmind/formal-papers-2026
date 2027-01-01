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

public import Papers.quantum_learning_and_measurement.FisherLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing independent amplitude columns and describing the gauge freedom

Only the strictly positive eigenvalues contribute columns. The resulting
amplitude has an explicit left inverse and therefore every other velocity
with the same physical derivative differs by a Hermitian gauge.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n]

/-- Factor a nonnegative diagonal using only its positive coordinates. -/
theorem positive_columns (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∃ (U : Matrix n {i // 0 < d i} ℂ) (L : Matrix {i // 0 < d i} n ℂ),
      U * Uᴴ = diagonal (fun i => (d i : ℂ)) ∧ L * U = 1 := by
  let U : Matrix n {i // 0 < d i} ℂ :=
    Matrix.of fun i j => if i = j.val then ↑(Real.sqrt (d i)) else 0
  let L : Matrix {i // 0 < d i} n ℂ :=
    Matrix.of fun i j => if j = i.val then (↑(Real.sqrt (d j)) : ℂ)⁻¹ else 0
  refine ⟨U,L,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    rcases (hd i).eq_or_lt with h0 | hi
    · rw [diagonal_apply, ← h0, Complex.ofReal_zero, ite_self]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : i ≠ a.val := fun h => (ne_of_lt a.property) (h ▸ h0)
      simp [U,hne]
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : {i // 0 < d i})]
      · by_cases h : i = j
        · subst j
          simp only [U, of_apply, conjTranspose_apply, ite_true, Complex.star_def,
            Complex.conj_ofReal, diagonal_apply_eq]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
        · simp [U, h, Ne.symm h, diagonal_apply_ne]
      · intro a _ hne
        have h : i ≠ a.val := fun h => hne (Subtype.ext h.symm)
        simp [U,h]
      · simp
  · ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
    · by_cases h : i = j
      · subst j
        have hne : (↑(Real.sqrt (d i.val)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos i.property).ne'
        simp [L,U,hne]
      · have h' : i.val ≠ j.val := fun he => h (Subtype.ext he)
        simp [L,U,h,h']
    · intro a _ h
      simp [L,h]
    · simp

variable {X D : Mat n} {V : Submodule ℝ (Mat n)}

omit [DecidableEq n] in
/-- A rectangular factorization in canonical finite column coordinates. -/
theorem factor_with_left_inverse (hx : X.PosSemidef) :
    ∃ (m : ℕ) (U : Matrix n (Fin m) ℂ) (L : Matrix (Fin m) n ℂ),
      X = U * Uᴴ ∧ L * U = 1 := by
  classical
  obtain ⟨Q,d,h₁,h₂,he⟩ := real_spectrum hx.isHermitian
  have hd (i : n) : 0 ≤ d i := by
    have h := (hx.conjTranspose_mul_mul_same Q).diag_nonneg (i := i)
    rw [he,diagonal_apply_eq,Complex.nonneg_iff] at h
    exact h.1
  obtain ⟨S,R,hs,hr⟩ := positive_columns d hd
  have hX : X = Q * S * (Q * S)ᴴ := by
    rw [← transport, hs, ← he, restore h₂]
  have hL : R * Qᴴ * (Q * S) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, h₁, Matrix.one_mul, hr]
  let e := (Fintype.equivFin {i // 0 < d i}).symm
  refine ⟨_,(Q * S).submatrix id e,(R * Qᴴ).submatrix e id,?_,?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    exact hX
  · rw [show id = ⇑(Equiv.refl n) from rfl, submatrix_mul_equiv, hL, submatrix_one_equiv]

/-- A nonzero deterministic process has a nonempty independent factor. -/
theorem process_factor [Nonempty n] (hv : traceless V) (hx : proc V X) :
    ∃ (m : ℕ) (_ : 0 < m) (U : Matrix n (Fin m) ℂ) (L : Matrix (Fin m) n ℂ),
      X = U * Uᴴ ∧ L * U = 1 ∧ Function.Injective U.mulVec ∧ LinearIndependent ℂ U.col := by
  obtain ⟨m,U,L,hX,hl⟩ := factor_with_left_inverse hx.1
  have hm : 0 < m := by
    by_contra! h
    have he : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    have hz : U * Uᴴ = 0 := by ext; simp [Matrix.mul_apply]
    have ht := proc.trace_re hv hx
    rw [hX,hz,trace_zero,Complex.zero_re] at ht
    exact (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card n).ne ht
  have hi : Function.Injective U.mulVec := by
    intro x y h
    have he := congrArg L.mulVec h
    rwa [mulVec_mulVec, mulVec_mulVec, hl, Matrix.one_mulVec, Matrix.one_mulVec] at he
  exact ⟨m,hm,U,L,hX,hl,hi,mulVec_injective_iff.mp hi⟩

variable [Fintype k] {U W W' : Matrix n k ℂ}

omit [DecidableEq n] [Fintype n] in
theorem add_gauge (hd : D = W * Uᴴ + U * Wᴴ) {h : Mat k} (hh : h.IsHermitian) :
    D = (W + Complex.I • (U * h)) * Uᴴ + U * (W + Complex.I • (U * h))ᴴ := by
  rw [hd, Matrix.add_mul, Matrix.smul_mul, conjTranspose_add, conjTranspose_smul,
    Complex.star_def, Complex.conj_I, conjTranspose_mul U h, hh.eq, Matrix.mul_add,
    Matrix.mul_smul, ← Matrix.mul_assoc U h, neg_smul]
  abel

omit [DecidableEq n] in
/-- Two lifts through an independent factor differ only by a private
Hermitian change of gauge. -/
theorem gauge_freedom [DecidableEq k] {L : Matrix k n ℂ} (hl : L * U = 1)
    (hd : D = W * Uᴴ + U * Wᴴ) (hd' : D = W' * Uᴴ + U * W'ᴴ) :
    ∃ h : Mat k, h.IsHermitian ∧ W' = W + Complex.I • (U * h) := by
  let B := W' - W
  have hz : B * Uᴴ + U * Bᴴ = 0 := by
    unfold B
    rw [Matrix.sub_mul, conjTranspose_sub, Matrix.mul_sub, sub_add_sub_comm, ← hd, ← hd', sub_self]
  have hu : Uᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul, hl, conjTranspose_one]
  let C := L * B
  have hb : B + U * Cᴴ = 0 := by
    have h := congrArg (fun Z => Z * Lᴴ) hz
    rw [Matrix.add_mul, Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_assoc] at h
    rw [show C = L * B from rfl, conjTranspose_mul]
    exact h
  have hc : C + Cᴴ = 0 := by
    have h := congrArg (fun Z => L * Z) hb
    rw [Matrix.mul_add, ← Matrix.mul_assoc L U, hl, Matrix.one_mul, Matrix.mul_zero] at h
    exact h
  have hstar : Cᴴ = -C := neg_eq_of_add_eq_zero_right hc |>.symm
  have he : B = U * C := by
    rw [hstar, Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] at hb
    exact hb
  refine ⟨-Complex.I • C,?_,?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I,
      neg_neg, hstar, smul_neg, neg_smul]
  · rw [Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← he,
      show B = W' - W from rfl, add_sub_cancel]


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
