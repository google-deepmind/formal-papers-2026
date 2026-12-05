/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierScalarRevealPencil
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-! A zero terminal positive inertia bounds the literal principal restriction. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarRevealNorm
open Matrix Finset RandomHermitianGap RandomHermitianBorder RandomDenseCompression
  FourierScalarRevealPencil
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}

/-- For positive semidefinite matrices inertia excludes operator norm above s. -/
theorem norm_le_of_zero_inertia {A : Matrix I I ℂ} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (h : npos (shift_hermitian hA.isHermitian (-s)) = 0) : ‖A‖ ≤ s := by
  rw [npos_shift hA.isHermitian (-s)] at h
  have empty := Fintype.card_eq_zero_iff.mp h
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  rw [hA.isHermitian.spectral_theorem]
  change ‖U * diagonal (fun i => (hA.isHermitian.eigenvalues i:ℂ)) * star U‖ ≤ _
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hA.isHermitian.eigenvectorUnitary.2),
    CStarRing.norm_mem_unitary_mul _ hA.isHermitian.eigenvectorUnitary.2,
    RandomColorVariance.euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg hs]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA.eigenvalues_nonneg i)]
  by_contra! ht
  exact empty.false ⟨i,by linarith⟩

theorem projectionSum_psd (U : Matrix I I ℂ) (S : Finset I) :
    (coordP S + Uᴴ * coordP S * U).PosSemidef := by
  have pos : (coordP S).PosSemidef := posSemidef_self_mul_conjTranspose _
  exact pos.add (pos.conjTranspose_mul_mul_same U)

theorem principal_le_of_zero_inertia (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ))
    (S : Finset I) {s : ℝ} (hs : 1 ≤ s)
    (zero : npos (shift_hermitian (projectionSum_psd U S).isHermitian (-s)) = 0) :
    principalNorm U S ≤ s - 1 := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · have hz : principalNorm U ∅ = 0 := by
      unfold principalNorm
      rw [Subsingleton.elim (U.submatrix (Subtype.val : (∅ : Finset I) → I) Subtype.val) 0,
          norm_zero]
    linarith
  · have h := norm_le_of_zero_inertia (projectionSum_psd U S) (by linarith) zero
    rw [principalNorm_projection_sum U hU S hS] at h
    linarith

/-- On full exposure the vanishing actual pencil count gives the desired upper bound. -/
theorem principal_le_of_terminal_zero (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ))
    (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) {s : ℝ} (hs : 1 ≤ s)
    (complete : ∀ i, (τ i).1.val < J) (zero : npos (pencil_hermitian U τ e J s) = 0) :
    principalNorm U (selector τ) ≤ s - 1 := by
  apply principal_le_of_zero_inertia U hU (selector τ) hs
  have heq := final_eq U τ e s complete
  exact (npos_congruent (pencil_hermitian U τ e J s) _ (heq ▸ Congruent.refl _)).symm.trans zero

end FourierScalarRevealNorm

end

end Papers.fourier_ten_percent
