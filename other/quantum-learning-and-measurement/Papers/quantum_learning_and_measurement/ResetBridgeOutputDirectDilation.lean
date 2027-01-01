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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputVectorLaunch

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

theorem direct_dilation (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1) (o : n) :
    ∃ (r : ℕ) (L : Matrix (n × Fin r) a ℂ) (J : Matrix (b × Fin m) (n × Fin r) ℂ)
      (S : Matrix (b × Fin m) (Fin r) ℂ)
      (T : Matrix (b × Fin m) (n × b × Fin m) ℂ),
      r = (vectorStack W U o).rank ∧ r ≤ Fintype.card n * Fintype.card a ∧
      Lᴴ * L = 1 ∧ Dilation W U L J ∧ Sᴴ * S = 1 ∧
      direct W U o = CombFactor.carry n S * L ∧
      (direct W U o)ᴴ * direct W U o = 1 ∧
      Tᴴ * T = CombFactor.carry n (S * Sᴴ) ∧
      ∀ Z, T * prepared (direct W U o) Z = coherent W U Z := by
  obtain ⟨r,L,J,hr,hl,hd⟩ := average_dilation hm ht hu
  let S := partialRead J o
  let T := J * (CombFactor.carry n S)ᴴ
  have hs : Sᴴ * S = 1 := partial_isometry hd o
  have hc : (CombFactor.carry n S)ᴴ * CombFactor.carry n S = 1 := by
    rw [carry_adjoint,carry_mul,hs,carry_one]
  refine ⟨r,L,J,S,T,by rw [vector_rank hd,Fintype.card_fin],hr,hl,hd,hs,direct_embed hd o,
    ?_,?_,fun Z => ?_⟩
  · rw [direct_embed hd,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ᴴ _ L,
      hc,Matrix.one_mul,hl]
  · rw [show T = J * (CombFactor.carry n S)ᴴ from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hd.readout,Matrix.one_mul,carry_adjoint,carry_mul]
  · rw [direct_action hd o]
    change J * (CombFactor.carry n S)ᴴ * (CombFactor.carry n S * prepared L Z) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc _ᴴ _ (prepared L Z),hc,Matrix.one_mul]
    exact hd.literal Z

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
