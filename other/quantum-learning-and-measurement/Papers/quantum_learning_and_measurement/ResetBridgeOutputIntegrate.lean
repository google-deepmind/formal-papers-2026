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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTotal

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

theorem average_upper {F : W → Mat h} (hf : AEStronglyMeasurable F μ)
    {g : W → ℝ} (hg : Integrable g μ) (he : ∀ y, traceNorm (F y) ≤ g y) :
    Integrable F μ ∧ traceNorm (∫ y, F y ∂μ) ≤ ∫ y, g y ∂μ := by
  have hi := hg.mono' hf (Eventually.of_forall fun y => (opnorm_le_trace _).trans (he y))
  refine ⟨hi,?_⟩
  obtain ⟨K,hK,h⟩ := trace_dual (∫ y, F y ∂μ)
  rw [← h]
  change pairL K (∫ y, F y ∂μ) ≤ _
  rw [← (pairL K).integral_comp_comm hi]
  exact integral_mono ((pairL K).integrable_comp hi) hg
    (fun y => (trace_dual_bound (F y) hK).trans (he y))

theorem record_upper (ho : Reuse.Records.Density μ O) {X : Mat d}
    {F : W → Mat h} (hf : AEStronglyMeasurable F μ)
    (he : ∀ y, traceNorm (F y) ≤ traceNorm ((O y).push X)) :
    Integrable F μ ∧ traceNorm (∫ y, F y ∂μ) ≤ traceNorm X := by
  obtain ⟨g,hg,hi,hl⟩ := total ho X
  rw [← hi]
  exact average_upper hf hg fun y => (he y).trans (hl y)

omit [DecidableEq d] [DecidableEq h] [Fintype h] in
theorem push_sub (O : StopBridge.Operation d h) (X Y : Mat d) :
    O.push (X - Y) = O.push X - O.push Y := by
  simp only [StopBridge.Operation.push,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
