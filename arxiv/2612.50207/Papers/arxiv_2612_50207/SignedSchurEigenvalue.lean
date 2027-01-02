/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSchurIncrement
public import Papers.arxiv_2612_50207.HermitianEigenvalueIncrement
import Mathlib.Tactic

/-! # Ordered eigenvalues of the sample Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

variable {r p q : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
    (x y : ℝ)

/-- The sample Schur matrix is real symmetric for every spectral parameter. -/
theorem signedSampleSchur_isHermitian (t : ℝ) : (signedSampleSchur n X Y x y t).IsHermitian := by
  simp only [signedSampleSchur, ridgeHatMatrix, ← conjTranspose_eq_transpose_of_trivial]
  apply (isHermitian_one.smul (show IsSelfAdjoint (t*x) from rfl)).add
  apply IsHermitian.smul _ (show IsSelfAdjoint (n:ℝ)⁻¹ from rfl)
  apply isHermitian_conjTranspose_mul_mul
  apply (isHermitian_one.smul (show IsSelfAdjoint t from rfl)).sub
  apply IsHermitian.smul _ (show IsSelfAdjoint t⁻¹ from rfl)
  apply isHermitian_mul_mul_conjTranspose
  exact ((isHermitian_conjTranspose_mul_self Y).add
    (isHermitian_one.smul (show IsSelfAdjoint ((n:ℝ)*y) from rfl))).inv

/-- The `j`th largest eigenvalue of the sample Schur matrix, counting multiplicity. -/
noncomputable def signedSampleSchurEigenvalue (t : ℝ) (j : Fin p) : ℝ :=
  (signedSampleSchur_isHermitian n X Y x y t).eigenvalues₀ (j.cast (Fintype.card_fin p).symm)

/-- The same ordered index is used at both endpoints, including repeated eigenvalues. -/
theorem signedSampleSchurEigenvalue_increment {u v l h : ℝ}
    (hl : l • 1 ≤ signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u)
    (hh : signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u ≤ h • 1) (j : Fin p) :
    l ≤ signedSampleSchurEigenvalue n X Y x y v j - signedSampleSchurEigenvalue n X Y x y u j ∧
      signedSampleSchurEigenvalue n X Y x y v j - signedSampleSchurEigenvalue n X Y x y u j ≤ h :=
  hermitian_eigenvalue_increment_bounds (signedSampleSchur_isHermitian n X Y x y u)
    (signedSampleSchur_isHermitian n X Y x y v) hl hh (j.cast (Fintype.card_fin p).symm)

/-- A first-view Gram bound gives two slope bounds for every ordered Schur eigenvalue. -/
theorem signedSampleSchurEigenvalue_increment_order {a M u v : ℝ}
    (hn : 0 < n) (hy : 0 < y) (ha : 0 < a) (hGram : (n:ℝ)⁻¹ • (Xᵀ*X) ≤ M • 1)
    (hu : a ≤ u) (huv : u ≤ v) (j : Fin p) :
    let Δ := signedSampleSchurEigenvalue n X Y x y v j - signedSampleSchurEigenvalue n X Y x y u j
    x*(v-u) ≤ Δ ∧ Δ ≤ (x+(1+(a^2)⁻¹)*M)*(v-u) := by
  obtain ⟨lo, hi⟩ := signedSampleSchur_increment_order n X Y x hn hy ha hGram hu huv
  exact signedSampleSchurEigenvalue_increment n X Y x y lo hi j

/-- On the matrix increment event a zero within distance R of e gives an eigenvalue
in [−CR, CR] at e. Both e and the zero may be at the lower endpoint. -/
theorem signedSampleSchurEigenvalue_abs_le_of_zero {a C e t R : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    (he : a ≤ e) (ht : a ≤ t) (hR : |t-e| ≤ R) (j : Fin p)
    (hz : signedSampleSchurEigenvalue n X Y x y t j = 0) :
    |signedSampleSchurEigenvalue n X Y x y e j| ≤ C*R := by
  rcases le_total t e with h | h
  · obtain ⟨lo, hi⟩ := hmat t e ht h
    obtain ⟨lower, upper⟩ := signedSampleSchurEigenvalue_increment n X Y x y lo hi j
    rw [hz, sub_zero] at lower upper
    rw [abs_of_nonneg ((mul_nonneg hx (sub_nonneg.mpr h)).trans lower)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hR
    exact upper.trans (mul_le_mul_of_nonneg_left hR hC)
  · obtain ⟨lo, hi⟩ := hmat e t he h
    obtain ⟨lower, upper⟩ := signedSampleSchurEigenvalue_increment n X Y x y lo hi j
    rw [hz, zero_sub] at lower upper
    rw [abs_of_nonpos (neg_nonneg.mp ((mul_nonneg hx (sub_nonneg.mpr h)).trans lower))]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hR
    exact upper.trans (mul_le_mul_of_nonneg_left hR hC)

end Papers.arxiv_2612_50207
