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

public import Papers.quantum_learning_and_measurement.ParityGatePlates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coordinates for evaluating the signed measurement
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Abbreviation for `Col Logical`. -/
abbrev LVec := Col Logical

/-- `overlapL` is given by `(uᴴ*v) () ()`. -/
def overlapL (u v : LVec) := (uᴴ*v) () ()

lemma ol_add (u v w : LVec) :
    overlapL (u+v) w = overlapL u w + overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.add_apply]
  rfl
lemma ol_sub (u v w : LVec) :
    overlapL (u-v) w = overlapL u w - overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_apply]
  rfl
lemma ol_scale (a : ℂ) (v w : LVec) :
    overlapL (a • v) w = star a * overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_apply]
  rfl
lemma or_add (u v w : LVec) :
    overlapL u (v+w) = overlapL u v + overlapL u w := by
  rw [overlapL,Matrix.mul_add,Matrix.add_apply]
  rfl
lemma or_sub (u v w : LVec) :
    overlapL u (v-w) = overlapL u v - overlapL u w := by
  rw [overlapL,Matrix.mul_sub,Matrix.sub_apply]
  rfl
lemma or_scale (a : ℂ) (v w : LVec) :
    overlapL v (a • w) = a * overlapL v w := by
  rw [overlapL,Matrix.mul_smul,Matrix.smul_apply]
  rfl
lemma or_neg (v w : LVec) : overlapL v (-w) = -overlapL v w := by
  rw [overlapL,Matrix.mul_neg,Matrix.neg_apply]
  rfl
lemma overlap_basis (a f b g : Flag) :
    overlapL (e a f) (e b g) = if (a,f)=(b,g) then 1 else 0 := by
  rw [overlapL,e,e,column_dot]
  split <;> simp

/-- `expectation` is given by `overlapL v (observable * v)`. -/
def expectation (v : LVec) := overlapL v (observable * v)

lemma on00 : observable * e 0 0 = τ • (e 0 0 - e 3 1) := axis_left
lemma on31 : observable * e 3 1 = -(τ • (e 0 0 + e 3 1)) := axis_right
lemma on10 : observable * e 1 0 = e 1 0 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (1,0) = false := by decide
  simp [h,bitSign]
lemma on21 : observable * e 2 1 = e 2 1 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (2,1) = false := by decide
  simp [h,bitSign]
lemma on12 : observable * e 1 2 = e 1 2 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (1,2) = false := by decide
  simp [h,bitSign]
lemma on20 : observable * e 2 0 = -e 2 0 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (2,0) = true := by decide
  simp [h,bitSign]
lemma on11 : observable * e 1 1 = -e 1 1 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (1,1) = true := by decide
  simp [h,bitSign]
lemma on23 : observable * e 2 3 = -e 2 3 := by
  rw [e,axis_other _ (by decide) (by decide)]
  have h : dark (2,3) = true := by decide
  simp [h,bitSign]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
