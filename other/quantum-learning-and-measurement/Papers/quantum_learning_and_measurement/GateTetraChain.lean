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

public import Papers.quantum_learning_and_measurement.GateTetraOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A purified circuit is an ordered tester
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {m : Type} [Fintype m]

/-- `chain` is given by `Matrix.of fun p j => if p.1 = j.2.1 then A (j.2.2,p.2) j.1 else 0`. -/
def chain (A : Matrix (D × m) Port ℂ) : Matrix (D × m) Space ℂ :=
  Matrix.of fun p j => if p.1 = j.2.1 then A (j.2.2,p.2) j.1 else 0

/-- `middle` is given by `Matrix.of fun i j => ∑ r, star (A (i.2,r) i.1) * A (j.2,r) j.1`. -/
def middle (A : Matrix (D × m) Port ℂ) : Mat Core :=
  Matrix.of fun i j => ∑ r, star (A (i.2,r) i.1) * A (j.2,r) j.1

lemma chain_order (A : Matrix (D × m) Port ℂ) :
    (chain A)ᴴ * chain A = lift (middle A) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i.2.1 (Finset.mem_univ _)]
  · by_cases ht : i.2.1 = j.2.1
    · simp [lift,chain,middle,ht]
    · simp [lift,chain,ht]
  intro u _ hu
  simp [chain,hu]

lemma middle_fold (A : Matrix (D × m) Port ℂ) (X : Mat Port) :
    (middle A * (X ⊗ₖ (1:Mat D))).trace = (Aᴴ * A * X).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply,conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext x; rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,Fintype.sum_prod_type]
  rfl

lemma chain_normal (A : Matrix (D × m) Port ℂ) (k : ℂ) (hk : 0 ≤ k)
    (ρ : Mat D) (hn : ρ.trace = 1) (ha : k • (Aᴴ * A) = carry D ρ) :
    Ordered (k • ((chain A)ᴴ * chain A)) := by
  refine ⟨(posSemidef_conjTranspose_mul_self _).smul hk,?_,k • middle A,?_⟩
  · intro X Y hx hy
    rw [chain_order,Matrix.smul_mul,trace_smul,lift_trace,hy.2,middle_fold,← trace_smul,
      ← Matrix.smul_mul,ha,trace_carry_mul,hx.2,Matrix.mul_one,hn]
  · rw [chain_order]
    ext i j
    simp only [Matrix.smul_apply,lift,of_apply]
    split <;> simp

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
