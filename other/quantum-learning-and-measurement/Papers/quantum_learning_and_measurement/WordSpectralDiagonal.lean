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

public import Papers.quantum_learning_and_measurement.WordSpectralCayley
public import Papers.quantum_learning_and_measurement.FisherSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Diagonalization of every finite unitary over the complex numbers
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

lemma diagonal_from_cayley {z : ℂ} {d : n → ℝ}
    (h : (diagonal (fun i => (d i : ℂ))) * (z • (1 : Mat n) - U) =
      Complex.I • (z • (1 : Mat n) + U)) :
    U = diagonal (fun i => U i i) := by
  ext i j
  by_cases hij : i = j
  · simp [hij]
  have he := congrArg (fun M : Mat n => M i j) h
  simp only [diagonal_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij,
    mul_zero, zero_sub,zero_add,smul_eq_mul,mul_neg] at he
  have hn : -(d i:ℂ) ≠ Complex.I := by
    intro hh
    have ht := congrArg Complex.im hh
    simp at ht
  rw [diagonal_apply_ne _ hij]
  exact (mul_eq_mul_right_iff.mp (show -(d i:ℂ) * U i j = Complex.I * U i j by
    rw [neg_mul,he])).resolve_left hn

theorem diagonalize (hu : Uᴴ * U = 1) :
    ∃ (Q : Mat n) (e : n → ℂ), Qᴴ * Q = 1 ∧
      Qᴴ * U * Q = diagonal e ∧ ∀ i, ‖e i‖ = 1 := by
  obtain ⟨z,H,hh,he⟩ := cayley hu
  obtain ⟨Q,d,hq,hq',hd⟩ := real_spectrum hh
  have hk := congrArg (fun M => Qᴴ * M * Q) he
  rw [← conj_product hq',hd] at hk
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul,hq] at hk
  have hD := diagonal_from_cayley (U:=Qᴴ * U * Q) (d:=d) (z:=z) (by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]; exact hk)
  refine ⟨Q,_,hq,hD,fun i => ?_⟩
  have hh' : (Qᴴ * U * Q)ᴴ * (Qᴴ * U * Q) = 1 := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Qᴴ Uᴴ Q,conj_product hq',hu,Matrix.mul_one,hq]
  rw [hD] at hh'
  have ho := congrArg (fun M : Mat n => M i i) hh'
  simp [Complex.conj_mul'] at ho
  refine ho.resolve_right fun h => ?_
  have hh₀ := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] at hh₀
  linarith [norm_nonneg ((Qᴴ * U * Q) i i)]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
