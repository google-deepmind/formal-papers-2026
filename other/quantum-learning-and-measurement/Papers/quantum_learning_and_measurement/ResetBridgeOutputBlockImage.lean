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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputUnitGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}

/-- `vectorStack` is given by `Matrix.of fun x y => vectorBlock W U o y.1 x y.2`. -/
def vectorStack (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (o : n) :
    Matrix (b × Fin m) (n × a) ℂ :=
  Matrix.of fun x y => vectorBlock W U o y.1 x y.2

/-- `partialRead` is given by `J.submatrix id (fun u => (o,u))`. -/
def partialRead (J : Matrix (b × Fin m) (n × r) ℂ) (o : n) :
    Matrix (b × Fin m) r ℂ := J.submatrix id (fun u => (o,u))

omit [DecidableEq b] in
theorem partial_isometry (hd : Dilation W U L J) (o : n) :
    (partialRead J o)ᴴ * partialRead J o = 1 := by
  ext i j
  have h := Matrix.ext_iff.mpr hd.readout (o,i) (o,j)
  simpa [partialRead,Matrix.one_apply,Matrix.mul_apply] using h

omit [DecidableEq b] in
theorem vector_factor (hd : Dilation W U L J) (o : n) :
    vectorStack W U o = partialRead J o * environment L := by
  have hv (j : n) : vectorBlock W U o j = J * prepared L (Matrix.single o j 1) :=
    (hd.literal _).symm
  ext i j
  simp [vectorStack,hv,prepared,partialRead,environment,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.single_apply,Matrix.one_apply,ite_and]

omit [DecidableEq b] in
theorem vector_span (hd : Dilation W U L J) (o : n) :
    ∃ Q : Matrix (n × a) r ℂ, vectorStack W U o * Q = partialRead J o := by
  obtain ⟨Q,hq⟩ := hd.minimal
  exact ⟨Q,by rw [vector_factor hd,Matrix.mul_assoc,hq,Matrix.mul_one]⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
