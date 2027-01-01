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

public import Papers.quantum_learning_and_measurement.ParityGateProtocol

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A normalized pure input and its two actual gate calls
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Abbreviation for `Matrix A Unit ℂ`. -/
abbrev Col (A : Type) := Matrix A Unit ℂ
/-- Abbreviation for `Fin 4`. -/
abbrev Flag := Fin 4
/-- Abbreviation for `D × Flag`. -/
abbrev Mem := D × Flag
/-- Abbreviation for `D × Mem`. -/
abbrev Joint := D × Mem
/-- Abbreviation for `Bool × Joint`. -/
abbrev Read := Bool × Joint

variable {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]

/-- `put` is given by `w • (v * vᴴ)`. -/
def put (w : ℂ) (v : Col A) : Mat A := w • (v * vᴴ)

omit [Fintype B] in
lemma after_map (K : Matrix B A ℂ) (w : ℂ) (x : Col A) :
    K * put w x * Kᴴ = put w (K*x) := by
  simp only [put,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]

/-- `applyGate` is given by `(U ⊗ₖ (1:Mat L)) * v`. -/
def applyGate (U : G) (v : Col (D × L)) := (U ⊗ₖ (1:Mat L)) * v

lemma applyGate_val (U : G) (v : Col (D × L)) (d : D) (i : L) (j : Unit) :
    applyGate U v (d,i) j = ∑ a, U d a * v (a,i) j := by
  simp [applyGate,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply]

theorem after_gate (U : G) (w : ℂ) (x : Col (D × L)) :
    onRegister (pureChoi (wire U)) (put w x) = put w (applyGate U x) := by
  ext ⟨r,i⟩ ⟨t,j⟩
  simp only [onRegister,Matrix.of_apply,put,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,pureChoi,
    cross_apply,wire,applyGate_val,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- `beam` is given by `applyGate (pair k).2 (V * applyGate (pair k).1 R)`. -/
def beam (R : Col Port) (V : Matrix Joint Port ℂ) (k : Label) :=
  applyGate (pair k).2 (V * applyGate (pair k).1 R)

/-- `mark` is given by `((K*x)*(K*x)ᴴ) () ()`. -/
def mark (K : Matrix Unit Joint ℂ) (x : Col Joint) :=
  ((K*x)*(K*x)ᴴ) () ()

lemma mark_scalar (K : Matrix Unit Joint ℂ) (x : Col Joint) (w : ℂ) :
    K * put w x * Kᴴ = (w*mark K x) • (1:Mat Unit) := by
  rw [after_map]
  ext i j
  cases i; cases j
  simp [put,mark]

/-- `response` is given by `∑ r, (bitSign r.1:ℂ)*mark (K r) v`. -/
def response (K : Read → Matrix Unit Joint ℂ) (v : Col Joint) :=
  ∑ r, (bitSign r.1:ℂ)*mark (K r) v

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
