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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputHybrid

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

variable {X Y : Mat d} {P Q : Mat h}

theorem Adaptive.bound (hw : Adaptive C T k X X P Q) (hc : Valid C) (ht : Valid T)
    (he : 0 ≤ ε) (hu : Uniform C T ε) :
    traceNorm (P-Q) / 2 ≤ min 1 (k * ε) * traceNorm X := by
  obtain ⟨hp,hq,hb⟩ := hw.hybrid hc ht he hu
  rw [min_mul_of_nonneg _ _ (norm_nonneg' X),one_mul]
  rw [sub_self,Radius.norm_zero,zero_add] at hb
  exact le_min (by linarith only [hp,hq,channelTraceNorm_sub P Q]) (by linarith only [hb])

theorem Adaptive.diamond [Nonempty a] [Nonempty b] (hw : Adaptive C T k X X P Q)
    (hc : Valid C) (ht : Valid T) :
    traceNorm (P-Q) / 2 ≤ min 1 (k * distance C T) * traceNorm X :=
  hw.bound hc ht (distance_nonneg _ _) (distance_uniform hc ht)

theorem Adaptive.raw [Nonempty d] (M : Reuse.Records.Choi W d e) {F G : W → Mat h}
    (hf : AEStronglyMeasurable F M.law.reference)
    (hg : AEStronglyMeasurable G M.law.reference)
    (hr : ∀ y, Adaptive C T k ((M.record y).push X) ((M.record y).push Y) (F y) (G y)) :
    Adaptive C T k X Y (∫ y, F y ∂M.law.reference) (∫ y, G y ∂M.law.reference) :=
  .record M.density hf hg hr

theorem Adaptive.fixed {F G : Mat d → Mat h} (hr : Network C T k F G) :
    Adaptive C T k X Y (F X) (G Y) :=
  .segment hr (.finish 0)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
