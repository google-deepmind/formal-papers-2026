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

public import Papers.quantum_learning_and_measurement.CombFactorSample

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matrix Fejér–Riesz factorization in the required orientation

First make a rectangular polynomial by appending the weighted square
roots of the corrected samples. Minimum moment and compression then give
a square polynomial invertible on the entire closed disk.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I : Type} {L : ℕ}

/-- `rectangular` is given by `Matrix.of fun i r => conj ((sample L r.1 : ℂ)^n) * C r.1 i r.2`. -/
def rectangular (C : Fin (sampleCount L) → Matrix I I ℂ) (n : ℕ) :
    Matrix I (Fin (sampleCount L) × I) ℂ :=
  Matrix.of fun i r => conj ((sample L r.1 : ℂ)^n) * C r.1 i r.2

theorem rectangular_entry (C : Fin (sampleCount L) → Matrix I I ℂ)
    (i j : I) (z : ℂ) (t : Fin (sampleCount L)) :
    series L (rectangular C) z i (t,j) = dirichlet L z (sample L t) * C t i j := by
  simp only [series, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rectangular, of_apply,
    dirichlet, Finset.sum_mul, mul_assoc]

variable [Fintype I]

theorem rectangular_gram (C : Fin (sampleCount L) → Matrix I I ℂ) (z : ℂ) (i j : I) :
    (series L (rectangular C) z * (series L (rectangular C) z)ᴴ) i j =
      ∑ t : Fin (sampleCount L), kernel L z (sample L t) * (C t * (C t)ᴴ) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl (fun t _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [conjTranspose_apply, conjTranspose_apply, rectangular_entry, rectangular_entry,
    Complex.star_def, map_mul, kernel]
  ring

theorem matrixFejerRiesz : MatrixFejerRiesz := by
  intro J _ _ M ht hp
  obtain ⟨L, B, hb, he⟩ := sample_scaled ht hp
  choose C hc using fun t => constant_square (hb t)
  apply square_outer (L := L) (q := rectangular C) hp
  intro z hz
  ext i j
  rw [rectangular_gram]
  simp_rw [hc]
  exact he ⟨z, mem_boundary.mpr hz⟩ i j

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
