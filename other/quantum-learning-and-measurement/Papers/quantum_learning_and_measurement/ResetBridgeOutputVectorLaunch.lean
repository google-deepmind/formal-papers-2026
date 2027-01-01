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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputBlockImage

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

omit [DecidableEq b] in
theorem vector_rank (hd : Dilation W U L J) (o : n) :
    (vectorStack W U o).rank = Fintype.card r := by
  obtain ⟨Q,hq⟩ := vector_span hd o
  apply le_antisymm
  · rw [vector_factor hd]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  calc
    _ = ((partialRead J o)ᴴ * partialRead J o).rank := by
      rw [partial_isometry hd,Matrix.rank_one]
    _ ≤ (partialRead J o).rank := Matrix.rank_mul_le_right _ _
    _ ≤ _ := by rw [← hq]; exact Matrix.rank_mul_le_left _ _

/-- `direct` is given by `Radius.prepare (vectorStack W U o)`. -/
def direct (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (o : n) :=
  Radius.prepare (vectorStack W U o)

omit [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] in
theorem direct_apply (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (o j : n)
    (y : b × Fin m) (x : a) :
    direct W U o (j,y) x = vectorBlock W U o j y x := rfl

theorem direct_action (hd : Dilation W U L J) (o : n) (Z : Mat n) :
    prepared (direct W U o) Z = CombFactor.carry n (partialRead J o) * prepared L Z := by
  rw [direct,prepared,← Radius.prepare_action,vector_factor hd,← carry_mul,
    Matrix.mul_assoc,Radius.prepare_action]
  rfl

omit [DecidableEq b] in
theorem direct_embed (hd : Dilation W U L J) (o : n) :
    direct W U o = CombFactor.carry n (partialRead J o) * L := by
  classical
  simpa only [prepared,Matrix.one_kronecker_one,Matrix.one_mul] using direct_action hd o 1

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
