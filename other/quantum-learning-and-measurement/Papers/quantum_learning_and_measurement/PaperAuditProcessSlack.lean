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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessWeight

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extension of the score slack from Hermitian tests
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- The slack, as one real linear form on a block matrix. -/
def slack (A : L → Mat D) (c : ℝ) : Mat (D × L) →ₗ[ℝ] ℝ where
  toFun T := c * (∑ i, rp 1 (T.blockDiag i)) - score A T.blockDiag
  map_add' S T := by
    simp only [blockDiag_add, Pi.add_apply, rp_add, sum_add_distrib, score]
    ring
  map_smul' a T := by
    simp only [blockDiag_smul, Pi.smul_apply, rp_smul, score, ← mul_sum, RingHom.id_apply,
      smul_eq_mul]
    ring

lemma slack_nonneg {A : L → Mat D} {c : ℝ} (ha : ∀ i, (A i).PosSemidef)
    (hc : c ∈ upperBounds (values V A)) (T : Mat (D × L)) (ht : T ∈ slab L V)
    (hp : (T + Tᴴ).PosSemidef) : 0 ≤ slack A c T := by
  have hh (P : Mat D) (hp : P.IsHermitian) (i : L) :
      rp P ((T+Tᴴ).blockDiag i) = rp P (T.blockDiag i) + rp P (T.blockDiag i) := by
    rw [blockDiag_add, Pi.add_apply, blockDiag_conjTranspose, rp_add, rp_conj hp]
  have hs : ∀ i, ((T+Tᴴ).blockDiag i).PosSemidef := fun i =>
    hp.submatrix (fun d => (d,i))
  have hn : ∀ P, proc V P →
      (∑ i, rp P ((T+Tᴴ).blockDiag i)) = ∑ i, rp 1 ((T+Tᴴ).blockDiag i) := by
    intro P hP
    simp only [hh _ hP.1.isHermitian, hh _ isHermitian_one, sum_add_distrib, ht P hP]
  have h := homogeneous hc hs hn
  simp only [score, hh 1 isHermitian_one, hh _ (ha _).isHermitian, sum_add_distrib] at h
  change 0 ≤ c * (∑ i, rp 1 (T.blockDiag i)) - ∑ i, rp (A i) (T.blockDiag i)
  linarith

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
