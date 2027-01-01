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

public import Papers.quantum_learning_and_measurement.FisherOneBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Singular symmetric logarithmic derivatives

The diagonal formula uses the sum of two eigenvalues as denominator.
If that sum is zero then both corresponding amplitude rows vanish.
This directly proves the equation on the zero-eigenvalue block, without
assuming a positive spectral gap.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n]
  {A B X Q S : Mat n} {d : n → ℝ}

/-- Real diagonalization, stated with explicit basis-change equations. -/
theorem real_spectrum (ha : A.IsHermitian) :
    ∃ (Q : Mat n) (d : n → ℝ), Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      Qᴴ * A * Q = diagonal (fun i => (d i : ℂ)) := by
  let Q : Mat n := ha.eigenvectorUnitary
  have h₁ : Qᴴ * Q = 1 := ha.eigenvectorUnitary.property.1
  have h₂ : Q * Qᴴ = 1 := ha.eigenvectorUnitary.property.2
  refine ⟨Q,ha.eigenvalues,h₁,h₂,?_⟩
  have he : A = Q * diagonal (fun i => (ha.eigenvalues i : ℂ)) * Qᴴ :=
    ha.spectral_theorem
  calc
    _ = Qᴴ * (Q * diagonal (fun i => (ha.eigenvalues i : ℂ)) * Qᴴ) * Q := by
      exact congrArg (fun Z => Qᴴ * Z * Q) he
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, one_mul,
      Matrix.mul_assoc, h₁, mul_one]

lemma restore (h : Q * Qᴴ = 1) (A : Mat n) :
    Q * (Qᴴ * A * Q) * Qᴴ = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc, h, mul_one]

lemma conj_product (h : Q * Qᴴ = 1) (A B : Mat n) :
    (Qᴴ * A * Q) * (Qᴴ * B * Q) = Qᴴ * (A * B) * Q := by
  rw [Matrix.mul_assoc (Qᴴ * A) Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q,
    h, one_mul]
  simp only [Matrix.mul_assoc]

lemma conj_injective (h : Q * Qᴴ = 1) (he : Qᴴ * A * Q = Qᴴ * B * Q) : A = B :=
  (restore h A).symm.trans ((congrArg (fun Z => Q * Z * Qᴴ) he).trans (restore h B))

lemma lift_diag (h : Qᴴ * Q = 1) (A : Mat n) :
    Qᴴ * (Q * A * Qᴴ) * Q = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc, h, mul_one]

omit [DecidableEq n] in
/-- A generalized inverse with exactly the identity needed on the range. -/
theorem inner_inverse (h : X.IsHermitian) : ∃ G : Mat n, X * G * X = X := by
  classical
  obtain ⟨Q,d,h₁,h₂,he⟩ := real_spectrum h
  refine ⟨Q * diagonal (fun i => (d i : ℂ)⁻¹) * Qᴴ,conj_injective h₂ ?_⟩
  rw [← conj_product h₂, ← conj_product h₂, lift_diag h₁, he,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_inv_mul_cancel _

/-- Full-rank tests can be represented by an invertible amplitude. -/
theorem invertible_factor (ha : A.PosDef) :
    ∃ S R : Mat n, A = Sᴴ * S ∧ R * S = 1 ∧ S * R = 1 := by
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hS
  have hu : IsUnit (Sᴴ * S) := hS ▸ ha.isUnit
  have hd := (isUnit_iff_isUnit_det S).mp (isUnit_of_mul_isUnit_right hu)
  exact ⟨S,S⁻¹,hS,nonsing_inv_mul S hd,mul_nonsing_inv S hd⟩

omit [Fintype n] [DecidableEq n] in
lemma gram_derivative_hermitian [Fintype k] (U W : Matrix n k ℂ) :
    (W * Uᴴ + U * Wᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]

variable [Fintype k] {U W : Matrix n k ℂ}

omit [Fintype n] [DecidableEq n] in
lemma zero_gram_row (i : n) (h : (U * Uᴴ) i i = 0) : U i = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [dotProduct_comm]
  exact h

lemma diagonal_sld (hd : U * Uᴴ = diagonal (fun i => (d i : ℂ))) (W : Matrix n k ℂ) :
    ∃ L : Mat n, L.IsHermitian ∧ W * Uᴴ + U * Wᴴ = L * (U * Uᴴ) + (U * Uᴴ) * L := by
  let D := W * Uᴴ + U * Wᴴ
  have hh : D.IsHermitian := gram_derivative_hermitian _ _
  have hd0 (i : n) : 0 ≤ d i := by
    have h := (posSemidef_self_mul_conjTranspose U).diag_nonneg (i := i)
    rw [hd, diagonal_apply_eq, Complex.nonneg_iff] at h
    exact h.1
  have hr (i : n) (h : d i = 0) : U i = 0 :=
    zero_gram_row i (by rw [hd, diagonal_apply_eq, h, Complex.ofReal_zero])
  have hz (i j : n) (h : d i + d j = 0) : D i j = 0 := by
    have hi := hr i (by linarith only [h,hd0 i,hd0 j])
    have hj := hr j (by linarith only [h,hd0 i,hd0 j])
    simp [D, Matrix.mul_apply, hi, hj]
  let L : Mat n := Matrix.of fun i j => D i j / (↑(d i + d j) : ℂ)
  refine ⟨L,?_,?_⟩
  · change Lᴴ = L
    ext i j
    rw [conjTranspose_apply]
    simp only [L, of_apply, Complex.star_def, map_div₀, Complex.conj_ofReal,
      show conj (D j i) = D i j from hh.apply i j, add_comm (d j)]
  · change D = _
    rw [hd]
    ext i j
    rw [Matrix.add_apply, mul_diagonal, diagonal_mul, mul_comm (d i : ℂ),
      ← mul_add, add_comm (d j : ℂ), ← Complex.ofReal_add]
    by_cases h : d i + d j = 0
    · rw [h, Complex.ofReal_zero, mul_zero, hz i j h]
    · exact (div_mul_cancel₀ (D i j) (Complex.ofReal_ne_zero.mpr h)).symm

omit [DecidableEq n] in
/-- Simultaneous transport of an amplitude and a derivative. -/
lemma transport (S : Mat n) (U W : Matrix n k ℂ) :
    S * (W * Uᴴ) * Sᴴ = (S * W) * (S * U)ᴴ := by
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- One half of the symmetric logarithmic derivative in the convention
`D = L X + X L`. The process itself may be singular. -/
theorem half_sld (U W : Matrix n k ℂ) :
    ∃ L : Mat n, L.IsHermitian ∧ W * Uᴴ + U * Wᴴ = L * (U * Uᴴ) + (U * Uᴴ) * L := by
  classical
  obtain ⟨Q,d,h₁,h₂,he⟩ :=
    real_spectrum (posSemidef_self_mul_conjTranspose U).isHermitian
  have ht (U W : Matrix n k ℂ) :
      Qᴴ * (W * Uᴴ) * Q = (Qᴴ * W) * (Qᴴ * U)ᴴ := by
    simpa only [conjTranspose_conjTranspose] using transport Qᴴ U W
  rw [ht] at he
  obtain ⟨L,hL,hl⟩ := diagonal_sld he (Qᴴ * W)
  refine ⟨Q * L * Qᴴ,?_,conj_injective h₂ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hL.eq, Matrix.mul_assoc]
  · rw [mul_add, add_mul, mul_add, add_mul, ← conj_product h₂ _ (U * Uᴴ),
      ← conj_product h₂ (U * Uᴴ) _, lift_diag h₁, ht, ht, ht]
    exact hl


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
