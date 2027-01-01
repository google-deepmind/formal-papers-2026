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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledState

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Purified instrument outcomes and arbitrary conditional replacements
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} {M L J : Type} [Fintype M] [Fintype L] [Fintype J]

/-- Right multiplication of rows. The matrices are transposes of
the usual column-vector instrument maps. The output dimensions can
vary with the recorded outcome. -/
def Instrument [DecidableEq M] {U : J → Type} [∀ j, Fintype (U j)]
    (V : ∀ j, Matrix M (U j) ℂ) : Prop :=
  ∑ j, V j * (V j)ᴴ = 1

lemma split_gram [DecidableEq M] {U : J → Type} [∀ j, Fintype (U j)]
    (ψ : State n M) (V : ∀ j, Matrix M (U j) ℂ) (h : Instrument V) :
    ∑ j, gram (ψ * V j) = gram ψ := by
  have he (j : J) : gram (ψ * V j) = ψ * (V j * (V j)ᴴ) * ψᴴ := by
    simp only [gram,conjTranspose_mul,Matrix.mul_assoc]
  unfold Instrument at h
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,h,Matrix.mul_one]
  rfl

/-- `replace` is given by `Matrix.of fun x j => (ψ * W (x i)) x j`. -/
def replace (i : Fin n) (ψ : State n M) (W : Label → Matrix M L ℂ) : State n L :=
  Matrix.of fun x j => (ψ * W (x i)) x j

lemma label_only [DecidableEq M] (i : Fin n) (ψ : State n M) (W : Label → Matrix M L ℂ)
    (hw : ∀ g, W g * (W g)ᴴ = 1) :
    Same i (gram ψ) (gram (replace i ψ W)) := by
  intro x y hxy
  have he : gram (ψ * W (x i)) = gram ψ := by
    rw [gram,gram,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc ψ,hw,Matrix.mul_one]
  rw [← he]
  simp only [gram,Matrix.mul_apply,conjTranspose_apply,replace,of_apply,hxy]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
