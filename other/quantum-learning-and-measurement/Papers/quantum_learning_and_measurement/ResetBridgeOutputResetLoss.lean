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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPurePath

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
variable {T S A : Ket b} {x : Ket a}

theorem reset_loss (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hx : ‖x‖ = 1) :
    let T := act (channelOutput W V) x
    let S := act (selected U L J V) x
    let A := act (channelOutput W U) x
    let ω := channelMap (mixedPath U L J (outerKet A) V) (outerKet x)
    ω.PosSemidef ∧ ω.trace = 1 ∧
      1 - rp (outerKet T) ω = ‖act (perpendicular T) S‖^2 +
        (1-‖S‖^2)*‖act (perpendicular T) A‖^2 ∧
      ‖act (perpendicular T) A‖ ≤ m * ‖V-U‖ ∧
      1 - rp (outerKet T) ω ≤
        ((m:ℝ)^2 * (m-1)^2 + (m:ℝ)^4) * ‖V-U‖^4 := by
  dsimp only
  have hT := unit_act (ht.output hv) hx
  have hA := unit_act (ht.output hu) hx
  have hdist : ‖act (channelOutput W U) x - act (channelOutput W V) x‖ ≤
      m * ‖V-U‖ := by
    rw [channelOutput_act,channelOutput_act]
    exact echo_displacement (ht x hx) hu hv
  obtain ⟨hs,hp,hb⟩ := selected_input hd hm ht hu hv hx
  rw [pure_path hd hm ht hu hv hx hA]
  refine ⟨reset_positive hs _,reset_normal _ hA,perpendicular_reset hT hA _,?_,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [perpendicular_norm hT]
    exact (orthogonal_deficit hT _).trans (pow_le_pow_left₀ (norm_nonneg _) hdist _)
  · rw [reset_pair]
    exact (echo_overlap hT hA hs hb hdist hp).trans_eq (by ring)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
