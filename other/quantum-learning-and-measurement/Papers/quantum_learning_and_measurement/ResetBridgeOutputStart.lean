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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRelease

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
variable {F : Mat n → Matrix d a ℂ} {R : Paths n a b ω m}

theorem driven_start (hF : Driven n a m F) {L : Matrix a h ℂ} (hl : Lᴴ * L = 1) :
    Driven n h m (fun V => F V * L) := by
  induction hF with
  | @start B _ _ G hu =>
    exact .start (by rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ,hu,Matrix.one_mul,
        hl])
  | change _ hq ih =>
    simpa only [Matrix.mul_assoc] using ih.change hq
  | query _ ih =>
    simpa only [Matrix.mul_assoc] using ih.query

theorem paired_layout {F : Mat Qubit → Matrix (Qubit × h) Qubit ℂ}
    (hF : Driven Qubit Qubit m F) (hm : 0 < m) :
    ∃ (z w : ℕ) (R : Schedule Qubit Qubit Qubit m) (T : Schedule Qubit Unit Qubit m),
      Flexible Qubit Qubit (fun _ => z) R ∧ Flexible Qubit Qubit (fun _ => w) T ∧
      (∀ V, sameGate R V = Radius.reduced (F V)) ∧
      (∀ V, source (sameGate T V) = echoTwoPlus (sameGate R V)) := by
  obtain ⟨z,R,hr,he⟩ := driven_layout hF hm
  obtain ⟨w,T,ht,hf⟩ := driven_layout (driven_start hF (column_isometry plus_unit)) hm
  refine ⟨z,w,R,T,hr,ht,congrFun he,fun V => ?_⟩
  rw [hf,he]
  dsimp only
  rw [column_act,source_reduced,plus_reduction]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
