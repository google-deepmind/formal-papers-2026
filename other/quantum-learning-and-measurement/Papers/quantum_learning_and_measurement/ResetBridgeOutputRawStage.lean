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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTracePreserving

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
variable [Nonempty n]

/-- `ofMeasure` has type `Raw W n a b` in the companion construction. -/
def ofMeasure (C : VectorMeasure W (Mat (Branch n a b)))
    (hp : ∀ s, MeasurableSet s → (C s).PosSemidef)
    (ht : ∀ {κ : Type} [Fintype κ] (Z : κ → Mat n), ∑ i, (Z i)ᴴ * Z i = 1 →
      ∀ X : Mat a, (∑ i, forward (input (Z i) X) (C Set.univ)).trace = X.trace) :
    Raw W n a b where
  op := C
  positive := hp
  normal := (proper_channel (hp _ MeasurableSet.univ)).mpr ht

variable [Nonempty a] (M : Raw W n a b)

theorem row_output (y : W) (V : Mat n) (X : Mat a) :
    channelMap (fun i => M.row y i V) X = forward (input V X) (M.law.density y) :=
  (action_map (factor (M.law.density y)) V X).trans (factor_forward (M.law.psd y) _)

theorem recover_output {s : Set W} (hs : MeasurableSet s) (Z : κ → Mat n) (X : Mat a) :
    (∫ y in s, ∑ i, channelMap (fun j => M.row y j (Z i)) X ∂M.law.reference) =
      ∑ i, forward (input (Z i) X) (M.op s) := by
  let L (i : κ) := (forward (β := b) (input (Z i) X)).toContinuousLinearMap
  simp only [M.row_output]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have ht := (L i).integral_comp_comm (M.law.integrable.integrableOn (s := s))
    rw [M.law.recover hs] at ht
    exact ht
  exact fun i _ => ((L i).integrable_comp M.law.integrable).integrableOn

end Raw

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
