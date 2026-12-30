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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputReferences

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
variable {W : Type} [MeasurableSpace W] {μ : Measure W}
  {δW : W → Type} [∀ y, Fintype (δW y)] [∀ y, DecidableEq (δW y)]
  {O : ∀ y, StopBridge.Operation d (δW y)}
open Testing.Diamond

omit [DecidableEq d] [Fintype d] in
theorem blocks_sum (P X Y Q : ι → Mat d) :
    (∑ i, fromBlocks (P i) (X i) (Y i) (Q i)) =
      fromBlocks (∑ i, P i) (∑ i, X i) (∑ i, Y i) (∑ i, Q i) := by
  ext (i|i) (j|j) <;> simp [Matrix.sum_apply]

omit [DecidableEq d] in
theorem effect_bound (M : StopBridge.Operation d h) {P X Q : Mat d}
    (hs : (fromBlocks P X Xᴴ Q).PosSemidef) :
    traceNorm (M.push X) ≤ ((M.pull 1 * P).trace.re + (M.pull 1 * Q).trace.re) / 2 := by
  classical
  rw [← M.trace_push,← M.trace_push]
  apply off_diagonal
  obtain ⟨A,B,rfl,rfl,rfl⟩ := split_rows hs
  have hp (i : M.aux) := rows_psd (M.op i * A) (M.op i * B)
  have he := Matrix.posSemidef_sum Finset.univ fun i _ => hp i
  simp only [StopBridge.Operation.push,conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]
  simpa only [conjTranspose_mul,Matrix.mul_assoc,blocks_sum] using he

/-- `funds` in the companion construction. -/
def funds (P Q : Mat d) : Mat d →ₗ[ℝ] ℝ where
  toFun K := ((K * P).trace.re + (K * Q).trace.re) / 2
  map_add' K L := by simp only [Matrix.add_mul,trace_add,Complex.add_re]; ring
  map_smul' c K := by
    simp only [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,RingHom.id_apply,smul_eq_mul]
    ring

theorem total (ho : Reuse.Records.Density μ O) (X : Mat d) :
    ∃ g : W → ℝ, Integrable g μ ∧ (∫ y, g y ∂μ) = traceNorm X ∧
      ∀ y, traceNorm ((O y).push X) ≤ g y := by
  obtain ⟨P,Q,hs,hp,hq⟩ := input_block X
  let L := (funds P Q).toContinuousLinearMap
  refine ⟨_,L.integrable_comp ho.integrable,?_,fun y => effect_bound (O y) hs⟩
  rw [L.integral_comp_comm ho.integrable,ho.complete]
  change (((1:Mat d) * P).trace.re + ((1:Mat d) * Q).trace.re) / 2 = _
  rw [Matrix.one_mul,Matrix.one_mul,hp,hq]
  ring

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
