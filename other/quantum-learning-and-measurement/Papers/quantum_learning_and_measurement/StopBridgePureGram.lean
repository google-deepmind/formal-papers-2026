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

public import Papers.quantum_learning_and_measurement.StopBridgeAxesLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {d q : Type} [Fintype d] [Fintype q] {p r m : ℕ}

/-- A purification, real-Gram estimator vectors and their sensor overlaps
give a feasible one-input test. -/
theorem pure_feasible (A : Option (Fin p) → Mat d) (B : Matrix d q ℂ)
    (z : Fin r → Ket (d × q)) {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
    (ht : (B * Bᴴ).trace = 1)
    (hz : ∀ a b, ⟪z a, z b⟫_ℂ = (V a b : ℂ))
    (h0 : ∀ a, ⟪z a, pureKet B (A none)⟫_ℂ = 0)
    (hg : ∀ a i, 2 * (m : ℝ) * (⟪z a, pureKet B (A (some i))⟫_ℂ).re = G a i) :
    ∃ L, Feasible m A G V (B * Bᴴ) L := by
  let L := Matrix.of fun a i => ⟪z a,pureKet B (A i)⟫_ℂ
  have hb := Matrix.posSemidef_conjTranspose_mul_self Bᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hb
  refine ⟨L,hb,ht,?_,h0,hg⟩
  let Z := pureColumns (Sum.elim z (fun i => pureKet B (A i)))
  convert Matrix.posSemidef_conjTranspose_mul_self Z using 1
  ext (a|a) (i|i) <;> rw [show Z = _ from rfl,pureColumns_gram]
  · exact (hz a i).symm
  · rfl
  · change conj ⟪z i,pureKet B (A a)⟫_ℂ = ⟪pureKet B (A a),z i⟫_ℂ
    rw [inner_conj_symm]
  · exact (pureKet_inner _ _ _).symm

variable [DecidableEq d] [DecidableEq q]

theorem unit_coordinate (i : d) (j : q) (X : Matrix d q ℂ) :
    ⟪pureVec (Matrix.single i j 1),pureVec X⟫_ℂ = X i j := by
  rw [pureVec_inner]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
