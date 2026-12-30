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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputIntegrate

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

theorem record_bound (ho : Reuse.Records.Density μ O) {X Y : Mat d} {s : ℝ}
    (hs : 0 ≤ s) {F G : W → Mat h}
    (hf : AEStronglyMeasurable F μ) (hg : AEStronglyMeasurable G μ)
    (he : ∀ y, traceNorm (F y) ≤ traceNorm ((O y).push X) ∧
      traceNorm (G y) ≤ traceNorm ((O y).push Y) ∧
      traceNorm (F y - G y) ≤ traceNorm ((O y).push X - (O y).push Y) +
        s * traceNorm ((O y).push X)) :
    traceNorm (∫ y, F y ∂μ) ≤ traceNorm X ∧
    traceNorm (∫ y, G y ∂μ) ≤ traceNorm Y ∧
    traceNorm ((∫ y, F y ∂μ) - ∫ y, G y ∂μ) ≤ traceNorm (X-Y) + s * traceNorm X := by
  obtain ⟨hi,hx⟩ := record_upper ho hf fun y => (he y).1
  obtain ⟨hj,hy⟩ := record_upper ho hg fun y => (he y).2.1
  refine ⟨hx,hy,?_⟩
  obtain ⟨u,hu,hz,hl⟩ := total ho (X-Y)
  obtain ⟨v,hv,hw,hm⟩ := total ho X
  have hp := hu.add (hv.const_mul s)
  have hle (y : W) : traceNorm ((F-G) y) ≤ (u + fun y => s * v y) y := by
    have ht := hl y
    rw [push_sub] at ht
    exact (he y).2.2.trans (add_le_add ht (mul_le_mul_of_nonneg_left (hm y) hs))
  have hat := (average_upper (hf.sub hg) hp hle).2
  simp only [Pi.sub_apply,Pi.add_apply] at hat
  rw [integral_sub hi hj,integral_add hu (hv.const_mul s),integral_const_mul,hz,hw] at hat
  exact hat

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
