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

public import Papers.quantum_learning_and_measurement.UnitaryGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging insertion amplitudes before taking their Gram matrix

The exact residual is a sum of positive Gram matrices. This controls
every complex linear combination, including the imaginary parts of the
off-diagonal entries of the derivative Gram matrix.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {m p : ℕ} {α β n : Type}

/-- `matrixMean` is given by `(m : ℂ)⁻¹ • ∑ b, X b`. -/
def matrixMean (X : Fin m → Matrix β α ℂ) : Matrix β α ℂ :=
  (m : ℂ)⁻¹ • ∑ b, X b

lemma sum_matrixMean (hm : 0 < m) (X : Fin m → Matrix β α ℂ) :
    ∑ b, X b = (m : ℂ) • matrixMean X := by
  rw [matrixMean, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

lemma matrixMean_const (hm : 0 < m) (U : Matrix β α ℂ) :
    matrixMean (fun _ : Fin m => U) = U := by
  rw [matrixMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

lemma matrixMean_positive (hm : 0 < m) (ρ : Fin m → Mat n) (h : ∀ b, (ρ b).PosSemidef) :
    (matrixMean ρ).PosSemidef :=
  (Matrix.posSemidef_sum _ fun b _ => h b).smul (show 0 ≤ (m : ℂ)⁻¹ by positivity)

lemma matrixMean_trace [Fintype n] (hm : 0 < m) (ρ : Fin m → Mat n)
    (h : ∀ b, (ρ b).trace = 1) : (matrixMean ρ).trace = 1 := by
  rw [matrixMean, Matrix.trace_smul, Matrix.trace_sum]
  simp [h, Nat.cast_ne_zero.mpr hm.ne']

lemma Q_matrixMean [Fintype n] (A : Option (Fin p) → Mat n) (ρ : Fin m → Mat n) :
    Q A (matrixMean ρ) = matrixMean (fun b => Q A (ρ b)) := by
  ext i j
  simp only [Q_apply, matrixMean, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul,
    Matrix.trace_sum, Matrix.smul_apply, Matrix.sum_apply]

theorem mean_gram_bound [Fintype β] (hm : 0 < m) {T : Mat β} (ht : T.PosSemidef)
    (X : Fin m → Matrix β α ℂ) :
    (matrixMean (fun b => (X b)ᴴ * T * X b) - (matrixMean X)ᴴ * T * matrixMean X).PosSemidef := by
  let Z := matrixMean X
  have he : ∑ b, X b = (m : ℂ) • Z := sum_matrixMean hm X
  have h₁ : ∑ b, (X b)ᴴ * T * Z = (m : ℂ) • (Zᴴ * T * Z) := by
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.conjTranspose_sum, he,
      Matrix.conjTranspose_smul, star_natCast, Matrix.smul_mul, Matrix.smul_mul]
  have h₂ : ∑ b, Zᴴ * T * X b = (m : ℂ) • (Zᴴ * T * Z) := by
    rw [← Matrix.mul_sum, he, Matrix.mul_smul]
  have h₃ : ∑ _ : Fin m, Zᴴ * T * Z = (m : ℂ) • (Zᴴ * T * Z) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hz := Matrix.posSemidef_sum Finset.univ
    (fun b _ => ht.conjTranspose_mul_mul_same (X b - Z))
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Finset.sum_sub_distrib, h₁, h₂, h₃, sub_self, sub_zero] at hz
  have hs := hz.smul (show 0 ≤ (m : ℂ)⁻¹ by positivity)
  rw [smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at hs
  exact hs

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
