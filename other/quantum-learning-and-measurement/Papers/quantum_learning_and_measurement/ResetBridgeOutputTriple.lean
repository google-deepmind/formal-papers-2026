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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputDetector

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
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

/-- `angle` is given by `min δ (1 / (2*(m : ℝ)))`. -/
def angle (m : ℕ) (δ : ℝ) := min δ (1 / (2*(m : ℝ)))

/-- `triple` is given by `t = 0 ∨ t = angle m δ ∨ t = -angle m δ`. -/
def triple (m : ℕ) (δ : ℝ) (t : ℝ) :=
  t = 0 ∨ t = angle m δ ∨ t = -angle m δ

theorem triple_ball (hm : 2 ≤ m) (hd : 0 ≤ δ) (ht : triple m δ t) :
    Around 1 δ (turn echoPauliZ t) := by
  rw [pauli_z]
  refine ⟨echoZ_unitary t,(echoZ_ball t).trans ?_⟩
  have h := echoTwo_cutoff hm hd
  rcases ht with rfl|rfl|rfl
  · simpa only [abs_zero] using hd
  · rw [angle,abs_of_nonneg h.1]
    exact h.2.1
  rw [abs_neg,angle,abs_of_nonneg h.1]
  exact h.2.1

theorem triple_error (hm : 2 ≤ m) (hd : 0 ≤ δ)
    (F : Operation (Qubit × Qubit) Qubit)
    (hf : ∀ V : Mat Qubit, Vᴴ * V = 1 →
      (F (choiOp V)).PosSemidef ∧ (F (choiOp V)).trace = 1) :
    ∃ t, triple m δ t ∧ min 1 (((m:ℝ)*δ)^2) / 972 ≤
      ‖reading m F t - statistic (echoPlusOut (echoTwo m (turn echoPauliZ t)))‖ := by
  obtain ⟨_,_,ht,he⟩ := echoTwo_cutoff hm hd
  obtain ⟨hp,hq⟩ := hf _ echoPauliZ_unitary
  obtain ⟨t,hs,hb⟩ := echoTwoThreePoint hm ht (echoStateTest F) (statistic_disk hp hq)
  refine ⟨t,hs,?_⟩
  rw [reading,pauli_z,echoTwo_pureGate_id hm]
  exact le_trans (by linarith only [he]) hb

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
