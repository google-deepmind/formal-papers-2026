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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputObservable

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

/-- `reading` is given by `statistic (F (choiOp (pureGate m 1 (turn echoPauliZ t))))`. -/
def reading (m : ℕ) (F : Operation (Qubit × Qubit) Qubit) (t : ℝ) :=
  statistic (F (choiOp (pureGate m 1 (turn echoPauliZ t))))

theorem linear_disk (hm : 2 ≤ m) (F : Operation (Qubit × Qubit) Qubit) (t : ℝ) :
    (reading m F t + reading m F (-t)) / 2 =
      (Real.cos ((m:ℝ)*t) : ℂ)^2 * reading m F 0 +
      (Real.sin ((m:ℝ)*t) : ℂ)^2 * statistic (F (choiOp echoPauliZ)) := by
  simp only [reading,pauli_z,echoTwo_pureGate_id hm]
  exact echoDisk (echoStateTest F) m t

omit [Fintype a] in
theorem simulator_disk (hm : 2 ≤ m) (S : Simulator Qubit a Qubit)
    (F : Operation (Qubit × a) Qubit)
    (hf : ∀ X, Valid X → (F X).PosSemidef ∧ (F X).trace = 1) (t : ℝ) :
    let f := fun v => statistic (F (S.install m 1 (turn echoPauliZ v)))
    let z := statistic (F (S.response echoPauliZ))
    ‖z‖ ≤ 1 ∧ (f t + f (-t)) / 2 =
      (Real.cos ((m:ℝ)*t) : ℂ)^2 * f 0 + (Real.sin ((m:ℝ)*t) : ℂ)^2 * z := by
  obtain ⟨hx,ht⟩ := hf _ (S.valid echoPauliZ_unitary)
  refine ⟨statistic_disk hx ht,?_⟩
  have h := linear_disk hm (F.comp S.transform) t
  simp only [reading,LinearMap.comp_apply,S.linear] at h
  exact h

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
