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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputFixedRead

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
variable {M : Matrix (b × h) (Slots m n) ℂ}
  {L : Matrix (n × r) Unit ℂ}
  {J : Matrix ((b × h) × Fin m) (n × r) ℂ}
  {τ : Mat (b × h)}

theorem fixed_error (hd : Dilation (dummy M) U L J) (hm : 0 < m)
    (ht : JointTester (fun _ : Unit => Mᴴ * M))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (k : ℕ) :
    let S := machine hd hm (dummy_test ht) hu (nominal_state ht hu)
    traceNorm (copies k (installed S m U V) - copies k (state M V)) / 2 ≤
      stateDrift m k ‖V-U‖ := by
  have h := reset_loss hd hm (dummy_test ht) hu hv (basisKet_norm ())
  dsimp only at h
  rw [fixed_input,fixed_input] at h
  dsimp only
  rw [norm_swap,fixed_read hd hm ht hu (nominal_state ht hu),state]
  refine (div_le_div_of_nonneg_right (discard_contract _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have ht' := nominal_state ht hv
  have he := trace_repeat ht'.1 h.1 ht'.2 h.2.1 h.2.2.2.2 k
  exact he.trans_eq (by rw [stateDrift]; congr 1; ring)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
