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

public import Papers.quantum_learning_and_measurement.EchoChannelGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common Gram matrix for all insertion positions

The averaged branch Gram remains a tensor product with the sensor
output identity. Its nominal compression is exactly the external input
identity. The Gram of the arithmetic mean is dominated by this average.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n a h : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype h] {m : ℕ} {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × (n × a)) a ℂ} {C : Matrix h (n × (n × a)) ℂ}

/-- `channelGram` is given by `matrixMean fun b => (channelBranch K U b)ᴴ * channelBranch K U b`.
-/
def channelGram (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) : Mat (n × n × a) :=
  matrixMean fun b => (channelBranch K U b)ᴴ * channelBranch K U b

omit [DecidableEq a] in
theorem ChannelTest.gram (ht : ChannelTest K) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ R : Mat (n × a), R.PosSemidef ∧ channelGram K U = carry n R := by
  classical
  choose R hp he using ht.branch_gram hu
  refine ⟨matrixMean R,matrixMean_positive hm R hp,?_⟩
  rw [channelGram]
  simp_rw [he]
  ext i j
  simp only [matrixMean, carry, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

omit [DecidableEq a] [Fintype a] in
theorem channelGram_bound (hm : 0 < m) (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) :
    (channelGram K U - (channelMean K U)ᴴ * channelMean K U).PosSemidef := by
  classical
  have h := mean_gram_bound hm (Matrix.PosSemidef.one (n := h) (R := ℂ)) (channelBranch K U)
  simp only [Matrix.mul_one] at h
  exact h

theorem ChannelTest.gram_nominal (ht : ChannelTest K) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    (channelEmbed (a := a) U)ᴴ * channelGram K U * channelEmbed (a := a) U = 1 := by
  let E : Matrix (n × n × a) a ℂ := channelEmbed U
  have hb (b : Fin m) :
      Eᴴ * ((channelBranch K U b)ᴴ * channelBranch K U b) * E = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, show channelBranch K U b * E =
      channelOutput K U from channelBranch_nominal K U b,
      ← Matrix.conjTranspose_mul, show channelBranch K U b * E =
      channelOutput K U from channelBranch_nominal K U b, ht.output hu]
  change Eᴴ * channelGram K U * E = 1
  rw [channelGram, matrixMean, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [hb]
  exact matrixMean_const hm (1 : Mat a)

omit [Fintype h] in
lemma channelMean_nominal (hm : 0 < m) (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) :
    channelMean K U * channelEmbed U = channelOutput K U := by
  rw [channelMean, matrixMean, Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [channelBranch_nominal]
  exact matrixMean_const hm _


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
