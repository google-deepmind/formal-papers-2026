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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRecovery

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

/-- Fields of `RawTest` for the companion construction: `op`, `positive`, `total`, `used`,
`measurable`, `count`, `silent`. -/
structure RawTest (V : Submodule ℝ (Mat n)) (k : ℕ) (Y : Type) [MeasurableSpace Y] where
  /-- `RawTest.op` has type `VectorMeasure Y (Mat (Fin k → n))`. -/
  op : VectorMeasure Y (Mat (Fin k → n))
  /-- `RawTest.positive` has type `∀ s, MeasurableSet s → (op s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  /-- `RawTest.total` has type `_root_.Papers.quantum_learning_and_measurement.Phase.normalized
  V (op Set.univ)`. -/
  total : _root_.Papers.quantum_learning_and_measurement.Phase.normalized V (op Set.univ)
  /-- `RawTest.used` has type `Y → ℕ`. -/
  used : Y → ℕ
  /-- `RawTest.measurable` has type `Measurable used`. -/
  measurable : Measurable used
  /-- `RawTest.count` has type `∀ y, used y ≤ k`. -/
  count : ∀ y, used y ≤ k
  /-- `RawTest.silent` in the companion construction. -/
  silent : ∀ T S : Batch n k, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
    ∀ s, MeasurableSet s → (∀ y ∈ s, ∀ i : Fin k, i.val < used y → T i = S i) →
      rp (op s) (tensor T) = rp (op s) (tensor S)

namespace RawTest

variable (M : RawTest V k Y)

/-- `law` in the companion construction. -/
def law : PositiveLaw Y (Fin k → n) where
  op := M.op
  positive := M.positive
  nonzero := by rw [M.total.trace,Complex.one_re]; norm_num

omit [Nonempty n] in
lemma unit_trace : ∀ᵐ y ∂M.law.reference, (M.law.density y).trace.re = 1 := by
  filter_upwards [M.law.trace_ae] with y hy
  rw [hy]
  change (M.op Set.univ).trace.re = 1
  rw [M.total.trace,Complex.one_re]

/-- `delta` is given by `{X | ∃ T S : Batch n k, (∀ i, proc V (T i)) ∧ (∀ i, proc V (S i)) ∧ (∀ i
: Fin k, i.val < r → T i = S i) ∧ tensor T - tensor S = X}`. -/
def delta (V : Submodule ℝ (Mat n)) (k r : ℕ) : Set (Mat (Fin k → n)) :=
  {X | ∃ T S : Batch n k, (∀ i, proc V (T i)) ∧ (∀ i, proc V (S i)) ∧
    (∀ i : Fin k, i.val < r → T i = S i) ∧ tensor T - tensor S = X}

omit [Nonempty n] in
theorem vanish {r : ℕ} {X : Mat (Fin k → n)} (h : X ∈ delta V k r)
    {s : Set Y} (hs : MeasurableSet s) (hr : ∀ y ∈ s, M.used y = r) :
    rp (M.op s) X = 0 := by
  obtain ⟨T,S,hT,hS,he,rfl⟩ := h
  have hh := M.silent T S hT hS s hs (fun y hy i hi => he i ((hr y hy) ▸ hi))
  change pairMap (M.op s) (tensor T - tensor S) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hh

omit [Nonempty n] in
lemma level (r : ℕ) : MeasurableSet {y | M.used y = r} :=
  (measurableSet_singleton r).preimage M.measurable

omit [Nonempty n] in
lemma read_integrable (X : Mat (Fin k → n)) :
    Integrable (fun y => rp (M.law.density y) X) M.law.reference := by
  simp only [rp_comm _ X]
  exact (pairMap X).toContinuousLinearMap.integrable_comp M.law.integrable

end RawTest

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
