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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMixedReset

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

/-- `feed` in the companion construction. -/
def feed (L : Matrix (n × r) a ℂ) (G : Matrix b (n × r) ℂ) :
    Mat n →ₗ[ℂ] Matrix b a ℂ where
  toFun Z := G * prepared L Z
  map_add' X Y := by rw [prepared,Matrix.add_kronecker,Matrix.add_mul,Matrix.mul_add]; rfl
  map_smul' z X := by rw [prepared,Matrix.smul_kronecker,Matrix.smul_mul,Matrix.mul_smul]; rfl

omit [DecidableEq b] [DecidableEq a] [Fintype a] [Fintype b] [DecidableEq n] in
theorem feed_apply (L : Matrix (n × r) a ℂ) (G : Matrix b (n × r) ℂ) (Z : Mat n) :
    feed L G Z = G * prepared L Z := rfl

omit [DecidableEq b] in
theorem feed_bound (hl : Lᴴ * L = 1) {G : Matrix b (n × r) ℂ}
    (hg : (1 - Gᴴ * G).PosSemidef) (Z : Mat n) :
    ‖feed L G Z‖ ≤ ‖Z‖ := by
  rw [feed_apply,prepared]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (channel_norm_le (echo_contract hg))).trans ?_
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (channel_iso_norm hl)).trans (channelTail_norm r Z)

omit [Fintype a] in
theorem prepared_unit (hl : Lᴴ * L = 1) (hv : Vᴴ * V = 1) :
    (prepared L V)ᴴ * prepared L V = 1 := by
  change (channelTail V * L)ᴴ * (channelTail V * L) = 1
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (channelTail V)ᴴ,
    channelTail_iso hv,Matrix.one_mul,hl]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
