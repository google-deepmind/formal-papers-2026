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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPinned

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

/-- `form` in the companion construction. -/
def form (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (x : Ket a) :
    Mat (n × n) →ₗ[ℂ] ℂ where
  toFun C := (pinned W U x * C * (pinned W U x)ᴴ).trace
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  map_smul' z X := by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]; rfl

omit [DecidableEq a] [DecidableEq b] in
theorem form_positive (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (x : Ket a)
    {C : Mat (n × n)} (hc : C.PosSemidef) : 0 ≤ form W U x C :=
  (hc.mul_mul_conjTranspose_same _).trace_nonneg

omit [DecidableEq b] in
omit [DecidableEq a] in
theorem form_pure (W : Matrix b (Slots m n × a) ℂ) (U : Mat n) (x : Ket a) (Z : Mat n) :
    form W U x (choiOp Z) = ((‖act (coherent W U Z) x‖^2 : ℝ) : ℂ) := by
  classical
  rw [← outer_normal,pinned_action]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,choiOp,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  rfl

omit [DecidableEq b] in
omit [DecidableEq a] in
theorem form_reduction (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1) (x : Ket a) :
    ∃ G : Mat n, ∀ C, form W U x C = (G * traceOut C).trace := by
  classical
  obtain ⟨G,hg⟩ := pinned_gram ht hm hu x
  refine ⟨G,fun C => ?_⟩
  change (pinned W U x * C * (pinned W U x)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle,hg,trace_carry_mul]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
