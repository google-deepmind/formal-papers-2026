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

public import Papers.quantum_learning_and_measurement.GateTetraReading

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first channel acting on the entangled qutrit pair
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

/-- `bellColumn` is given by `Matrix.of fun x _ => bell x.2 x.1`. -/
def bellColumn : Matrix Port Unit ℂ := Matrix.of fun x _ => bell x.2 x.1

lemma bell_column_unit : bellColumnᴴ * bellColumn = 1 := by
  ext i j
  cases i
  cases j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,bellColumn,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.one_apply_eq]
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] using
      bell_norm

lemma first_action (C : Mat Port) :
    onRegister C (bellColumn * bellColumnᴴ) = prepare bell * C * (prepare bell)ᴴ := by
  ext ⟨r,x⟩ ⟨t,y⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,prepare,kroneckerMap_apply,
    Matrix.one_apply,onRegister,bellColumn,Matrix.of_apply,Fintype.sum_prod_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, RCLike.star_def,
    Finset.sum_singleton, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_ite,
    star_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma channel_scale {L : Type} (c : ℂ) (C : Mat Port) (ρ : Mat (D × L)) :
    onRegister C (c • ρ) = c • onRegister C ρ := by
  ext p q
  simp only [onRegister,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- `firstRun` is given by `step * onRegister C (bellColumn * ρ * bellColumnᴴ) * stepᴴ`. -/
def firstRun (C : Mat Port) (ρ : Mat Unit) :=
  step * onRegister C (bellColumn * ρ * bellColumnᴴ) * stepᴴ

lemma two_steps (C : Mat Port) (ρ : Mat Unit) :
    firstRun C ρ = ρ () () • (wire * C * wireᴴ) := by
  have hr : ρ = ρ () () • (1:Mat Unit) := by ext u v; cases u; cases v; simp
  unfold firstRun
  conv_lhs => rw [hr]
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,channel_scale,first_action,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [wire,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
