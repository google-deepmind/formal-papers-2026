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

public import Papers.quantum_learning_and_measurement.WordSpectralPole

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A Hermitian matrix with the same eigenspaces
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

lemma hermitian_fraction (ha : IsUnit A) (he : Aᴴ * B = Bᴴ * A) :
    (B * A⁻¹).IsHermitian := by
  have h := A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp ha)
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_one] at h'
  rw [Matrix.IsHermitian,conjTranspose_mul]
  calc
    _ = (A⁻¹)ᴴ * Bᴴ * (A * A⁻¹) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc (A⁻¹)ᴴ Bᴴ,← he,
      ← Matrix.mul_assoc,h', Matrix.one_mul]

theorem cayley (hu : Uᴴ * U = 1) :
    ∃ (z : ℂ) (H : Mat n), H.IsHermitian ∧
      H*(z • (1:Mat n) - U) = Complex.I • (z • (1:Mat n) + U) := by
  obtain ⟨z,hn,hz⟩ := pole U
  let A := z • (1:Mat n) - U
  let B := Complex.I • (z • (1:Mat n) + U)
  refine ⟨z,B*A⁻¹,hermitian_fraction hz ?_,?_⟩
  · simp only [A,B,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      conjTranspose_add,Complex.star_def,Complex.conj_I,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,hu]
    have hg : z • (conj z) • (1:Mat n) = 1 := by rw [smul_smul, Complex.mul_conj',hn]; simp
    rw [smul_sub z, smul_comm z (-Complex.I), smul_add z, hg]
    module
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hz),
      Matrix.mul_one]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
