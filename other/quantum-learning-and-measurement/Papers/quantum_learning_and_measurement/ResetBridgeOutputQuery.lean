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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputApply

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

/-- `query` in the companion construction. -/
def query (L : Matrix (n × r) a ℂ) (P : ι → Matrix b (n × r) ℂ) : Action n a b ι :=
  fun i => {
    toFun V := P i * ((V ⊗ₖ (1:Mat r)) * L)
    map_add' X Y := by rw [add_kronecker,Matrix.add_mul,Matrix.mul_add]
    map_smul' c X := by rw [smul_kronecker,Matrix.smul_mul,Matrix.mul_smul]; rfl }

omit [DecidableEq b] in
omit [Fintype a] in
theorem query_stage [Finite a] {L : Matrix (n × r) a ℂ} {P : ι → Matrix b (n × r) ℂ}
    (hl : Lᴴ * L = 1) (hp : ∑ i, (P i)ᴴ * P i = 1) : Stage (query L P) := by
  let _ := Fintype.ofFinite a
  intro κ _ Z c hz
  let X i := (Z i ⊗ₖ (1:Mat r)) * L
  have ht : ∑ i, (X i)ᴴ * X i = c • (1:Mat a) := by
    rw [← hl]
    exact sum_through L _ (fresh_slot_balance hz)
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (sum_through (X i) P (c := 1) (by rw [one_smul,hp])).trans (one_smul _ _)

omit [DecidableEq n] [DecidableEq a] [DecidableEq b] [Fintype b] in
theorem query_map (L : Matrix (n × r) a ℂ) (P : ι → Matrix b (n × r) ℂ)
    (V : Mat n) (X : Mat a) :
    channelMap (fun i => query L P i V) X =
      channelMap P ((V ⊗ₖ (1:Mat r)) * (L * X * Lᴴ) * (V ⊗ₖ (1:Mat r))ᴴ) := by
  simp only [channelMap,query,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,
    Matrix.mul_assoc]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
