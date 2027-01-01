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

public import Papers.quantum_learning_and_measurement.StopBridgeFisher

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r h l : ℕ}

/-- `expanded` is given by `Matrix.of fun i a => Option.elim a 0 (B i)`. -/
def expanded (B : Matrix (Fin h) (Fin r) ℝ) : Matrix (Fin h) (Direction r) ℝ :=
  Matrix.of fun i a => Option.elim a 0 (B i)

theorem expanded_gram (B : Matrix (Fin h) (Fin r) ℝ) :
    expanded B * (expanded B)ᵀ = B * Bᵀ := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_option,expanded,Function.swap]

theorem factor_covariance {V : Matrix (Fin h) (Fin h) ℝ} (hv : V.PosSemidef) :
    ∃ C : Matrix (Fin h) (Fin h) ℝ, C * Cᵀ = V := by
  refine ⟨CFC.sqrt V,?_⟩
  have he := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at he
  rw [he,CFC.sqrt_mul_sqrt_self V (Matrix.nonneg_iff_posSemidef.mpr hv)]

/-- A final measurement with extra orthogonal columns for any excess covariance. -/
structure Panel (M : Matrix (Fin l) (Direction r) ℝ)
    (N : Matrix (Fin l) (Fin h) ℝ) : Prop where
  /-- `Panel.base` has type `∀ w, M w none ≠ 0`. -/
  base : ∀ w, M w none ≠ 0
  /-- `Panel.active` has type `Mᵀ * M = 1`. -/
  active : Mᵀ * M = 1
  /-- `Panel.noise` has type `Nᵀ * N = 1`. -/
  noise : Nᵀ * N = 1
  /-- `Panel.cross` has type `Mᵀ * N = 0`. -/
  cross : Mᵀ * N = 0

theorem panel_exists (r h : ℕ) :
    ∃ (l : ℕ) (M : Matrix (Fin l) (Direction r) ℝ) (N : Matrix (Fin l) (Fin h) ℝ),
      Panel M N := by
  let α := Fin r ⊕ Option (Fin h)
  let j : Direction r → Option α := Option.map Sum.inl
  let k : Fin h → Option α := fun w => some (Sum.inr (some w))
  let e := (Fintype.equivFin (Option α)).symm
  let R := readBasis α
  have hi : Function.Injective j := by
    rintro (_|a) (_|b) <;> simp [j,α]
  have hk : Function.Injective k := by
    intro a b
    simp [k,α]
  refine ⟨_,R.submatrix e j,R.submatrix e k,?_,?_,?_,?_⟩
  · intro w
    have hn := read_nonzero (α:=α) Fintype.card_pos (e w)
    rw [at_basis] at hn
    exact hn
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,read_orthogonal,
      Matrix.submatrix_one j hi]
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,read_orthogonal,
      Matrix.submatrix_one k hk]
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,read_orthogonal]
    ext a w
    cases a <;> simp [j,k]

variable {M : Matrix (Fin l) (Direction r) ℝ} {N : Matrix (Fin l) (Fin h) ℝ}

theorem Panel.coefficients (hh : Panel M N) {B : Matrix (Fin h) (Fin r) ℝ}
    {V : Matrix (Fin h) (Fin h) ℝ} (hv : (V - B * Bᵀ).PosSemidef) :
    ∃ R : Matrix (Fin h) (Fin l) ℝ, R * M = expanded B ∧ R * Rᵀ = V := by
  obtain ⟨C,hc⟩ := factor_covariance hv
  let R := expanded B * Mᵀ + C * Nᵀ
  have ho : Nᵀ * M = 0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using
      congrArg Matrix.transpose hh.cross
  have hm : R * M = expanded B := by
    simp only [R,Matrix.add_mul,Matrix.mul_assoc,hh.active,ho,Matrix.mul_one,
      Matrix.mul_zero,add_zero]
  have hn : R * N = C := by
    simp only [R,Matrix.add_mul,Matrix.mul_assoc,hh.noise,hh.cross,Matrix.mul_one,
      Matrix.mul_zero,zero_add]
  refine ⟨R,hm,?_⟩
  have hr : Rᵀ = M * (expanded B)ᵀ + N * Cᵀ := by simp [R]
  rw [hr,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hm,hn,expanded_gram,hc]
  abel

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
