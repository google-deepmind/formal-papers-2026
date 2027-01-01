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

public import Papers.quantum_learning_and_measurement.ParityGateFlags

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit isometry between the two calls of one ordered trial
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {A B : Type} [Fintype A] [DecidableEq A]

lemma column_dot (i j : A) : (unitCol i)ᴴ * unitCol j =
    if i=j then (1:Mat Unit) else 0 := by
  ext r s
  cases r; cases s
  rw [mul_unitCol]
  by_cases h : i = j
  · simp [unitCol,h]
  simp [unitCol,h,Ne.symm h]

omit [Fintype A] [DecidableEq A] in
/-- `lay` is given by `Matrix.of fun i j => v j i ()`. -/
def lay (v : A → Col B) : Matrix B A ℂ := Matrix.of fun i j => v j i ()

lemma lay_eval (v : A → Col B) (j : A) : lay v * unitCol j = v j := by
  ext i k
  cases k
  rw [mul_unitCol]
  rfl

omit [Fintype A] in
lemma lay_iso [Fintype B] (v : A → Col B)
    (h : ∀ i j, (v i)ᴴ * v j = if i = j then 1 else 0) :
    (lay v)ᴴ * lay v = 1 := by
  ext i j
  have he := congrArg (fun M : Mat Unit => M () ()) (h i j)
  by_cases hs : i = j
  · subst j
    simpa [lay, Matrix.mul_apply] using he
  simpa [lay,Matrix.mul_apply,Matrix.one_apply,hs] using he

/-- Abbreviation for `unitCol (a,f)`. -/
abbrev e (a f : Flag) := unitCol (a,f)

/-- `mixCol` is given by `![e 0 2, e 0 0, -τ • e 3 0 + τ • e 0 1, e 0 3]`. -/
def mixCol : Flag → Col Logical :=
  ![e 0 2, e 0 0, -τ • e 3 0 + τ • e 0 1, e 0 3]

lemma mix_unit : (lay mixCol)ᴴ * lay mixCol = 1 := by
  apply lay_iso
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixCol,e,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,column_dot,smul_smul,tau_self]
  module

/-- `bridge` is given by `decoder * lay mixCol * bellBasisᴴ`. -/
def bridge := decoder * lay mixCol * bellBasisᴴ

lemma bridge_iso : bridgeᴴ * bridge = 1 := by
  unfold bridge
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc decoderᴴ decoder,decoder_unit,Matrix.one_mul,
    ← Matrix.mul_assoc (lay mixCol)ᴴ (lay mixCol),mix_unit,Matrix.one_mul,bell_complete]

lemma bridge_col (i : Flag) :
    bridge * bell (pauli i) = decoder * mixCol i := by
  rw [bridge,Matrix.mul_assoc,bell_coordinate,Matrix.mul_assoc,lay_eval]
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
