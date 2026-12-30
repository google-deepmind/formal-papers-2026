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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMixedPath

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
variable {τ : Mat (b × h)} {L : Matrix (n × r) a ℂ}
  {J : Matrix ((b × h) × Fin m) (n × r) ℂ}

/-- `machine` in the companion construction. -/
def machine (hd : Dilation K U L J) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (hτ : τ.PosSemidef ∧ τ.trace = 1) : Simulator n a b where
  R := r
  κ := Option ((b × h) × n × r) × h
  prep := L
  post := compose channelOmit (mixedDecoder (selection J) τ)
  isometry := hd.encoder hm ht hu
  complete := compose_complete channelOmit_complete (mixedDecoder_gram (hd.defect hm).1 hτ)

theorem machine_wire (hd : Dilation K U L J) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (hτ : τ.PosSemidef ∧ τ.trace = 1) (V : Mat n) (X : Mat (a × d)) :
    applyWith ((machine hd hm ht hu hτ).install m U V) X =
      channelDiscard (channelAmplify (mixedPath U L J τ V) X) := by
  have hw : (machine hd hm ht hu hτ).branch (pureGate m U V) =
      compose channelOmit (mixedPath U L J τ V) := by
    funext i
    exact Matrix.mul_assoc _ _ _
  rw [Simulator.install,Simulator.response,apply_operator,hw]
  exact amplify_compose channelOmit (mixedPath U L J τ V) X

theorem machine_approximates (hd : Dilation K U L J) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (hτ : τ.PosSemidef ∧ τ.trace = 1) :
    Approximates m U (machine hd hm ht hu hτ) (Radius.output K) := by
  intro V hv R _ _ X
  rw [norm_swap,machine_wire,Radius.output,apply_reduced]
  refine (div_le_div_of_nonneg_right (channelDiscard_bound _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact (mixedPath_error hd hm ht hu hτ hv X).trans
    (mul_le_mul_of_nonneg_right (channelRadius_le _ _) (norm_nonneg' X))

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
