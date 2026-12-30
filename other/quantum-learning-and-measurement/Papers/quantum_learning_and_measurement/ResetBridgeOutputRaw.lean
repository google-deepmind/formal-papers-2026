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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTrace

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

/-- Fields of `Raw` for the companion construction: `op`, `positive`, `normal`. -/
structure Raw (W n a b : Type) [MeasurableSpace W] [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] [Fintype b] where
  /-- `Raw.op` has type `VectorMeasure W (Mat (Branch n a b))`. -/
  op : VectorMeasure W (Mat (Branch n a b))
  /-- `Raw.positive` has type `∀ s, MeasurableSet s → (op s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  /-- `Raw.normal` has type `Normal (traceOut (op Set.univ))`. -/
  normal : Normal (traceOut (op Set.univ))

namespace Raw
variable (M : Raw W n a b)

omit [DecidableEq b] in
theorem trace_total :
    (M.op Set.univ).trace = (Fintype.card n : ℂ) * Fintype.card a := by
  classical
  rw [← foldTrace]
  exact Normal.trace fun {_} _ Z c h => M.normal Z c h

variable [Nonempty n] [Nonempty a]

/-- `law` in the companion construction. -/
def law : PositiveLaw W (Branch n a b) where
  op := M.op
  positive := M.positive
  nonzero := by
    rw [M.trace_total,Complex.mul_re,Complex.natCast_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero]
    positivity

/-- `row` is given by `action (factor (M.law.density y)).op`. -/
def row (y : W) : Action n a b (Branch n a b) :=
  action (factor (M.law.density y)).op

theorem row_key (y : W) : key (M.row y) = back (1:Mat b) (M.law.density y) := by
  exact (key_action (factor (M.law.density y))).trans (factor_back (M.law.psd y) _)

theorem row_mass : Integrable (fun y => key (M.row y)) M.law.reference := by
  simp only [M.row_key]
  exact (back (α := Entry n a) (1:Mat b)).toContinuousLinearMap.integrable_comp M.law.integrable

theorem recover_key {s : Set W} (hs : MeasurableSet s) :
    (∫ y in s, key (M.row y) ∂M.law.reference) = traceOut (M.op s) := by
  let L := (back (α := Entry n a) (1:Mat b)).toContinuousLinearMap
  simp only [M.row_key,← factor_effect (M.positive _ hs),factor_back (M.positive _ hs)]
  have ht := L.integral_comp_comm (M.law.integrable.integrableOn (s := s))
  rw [M.law.recover hs] at ht
  exact ht

theorem density : Density M.law.reference M.row := by
  refine ⟨M.row_mass,?_⟩
  have ht := M.recover_key MeasurableSet.univ
  rw [setIntegral_univ] at ht
  rw [ht]
  exact fun {_} _ Z c h => M.normal Z c h

end Raw

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
