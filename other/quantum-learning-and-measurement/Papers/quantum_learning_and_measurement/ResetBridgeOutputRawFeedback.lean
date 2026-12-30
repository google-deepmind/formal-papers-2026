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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputSplice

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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
open Reuse.Records

namespace Raw
variable [Nonempty n] [Nonempty a] (M : Raw W n a d)
  {F : W → Schedule n d b m}

omit [Fintype b] [DecidableEq b] in
theorem measurable (hf : ∀ Q, AEStronglyMeasurable (fun y => F y Q) M.law.reference)
    (Q : Fin (m + 1) → Mat n) :
    AEStronglyMeasurable (follow M.row F Q) M.law.reference := by
  have hl := (M.terminal_mass (Q 0)).aestronglyMeasurable
  have ht := splice_continuous.comp_aestronglyMeasurable (hl.prodMk (hf (Fin.tail Q)))
  simp only [splice_eq] at ht
  exact ht

/-- `assemble` is given by `fun Q => ∫ y, follow M.row F Q y ∂M.law.reference`. -/
def assemble (F : W → Schedule n d b m) : Schedule n a b (m+1) :=
  fun Q => ∫ y, follow M.row F Q y ∂M.law.reference

theorem step (hd : Fintype.card d ≤ cap 0)
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hm : ∀ Q, AEStronglyMeasurable (fun y => F y Q) M.law.reference) :
    Broad n b cap (M.assemble F) :=
  measured_step hd M.density hf (M.measurable hm)

theorem finite (hd : Fintype.card d ≤ cap 0)
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hm : ∀ Q, AEStronglyMeasurable (fun y => F y Q) M.law.reference) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω (m+1)), Layout n b cap R ∧
      result R = M.assemble F := (M.step hd hf hm).finite

end Raw

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
