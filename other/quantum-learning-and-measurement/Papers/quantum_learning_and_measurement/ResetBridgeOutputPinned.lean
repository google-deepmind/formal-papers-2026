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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputDirectDilation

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

/-- `pinned` is given by `channelPin (superpose (channelBranch W U)) x`. -/
def pinned (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (x : Ket a) :=
  channelPin (superpose (channelBranch W U)) x

omit [DecidableEq b] [Fintype b] in
omit [DecidableEq a] in
theorem pinned_action (W : Matrix b (Slots m n × a) ℂ) (U Z : Mat n) (x : Ket a) :
    act (coherent W U Z) x = WithLp.toLp 2 (pinned W U x *ᵥ choiKet Z) := by
  classical
  rw [pinned,← channelEmbed_act,superpose_mul]
  have h : insertion W U Z = fun i => channelBranch W U i * channelEmbed Z :=
    funext (probes_insertion W U Z)
  rw [coherent,h]

omit [DecidableEq b] in
omit [DecidableEq a] in
theorem pinned_gram (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1)
    (x : Ket a) :
    ∃ G : Mat n, (pinned W U x)ᴴ * pinned W U x = CombFactor.carry n G := by
  classical
  obtain ⟨R,_,he⟩ := ht.gram hm hu
  let G : Mat n := Matrix.of fun i j =>
    star x.ofLp ⬝ᵥ ((R.submatrix (fun t => (i,t)) (fun t => (j,t))) *ᵥ x.ofLp)
  refine ⟨G,?_⟩
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pinned,channelPin_gram,superpose_gram,← channelGram,he]
  by_cases h : i = k <;> simp [CombFactor.carry,h,G,channelFiber,
    Matrix.mulVec,dotProduct]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
