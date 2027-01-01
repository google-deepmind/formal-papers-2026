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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictComplete

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open MeasureTheory
variable {T : Type*} [MeasurableSpace T] {μ ν : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : T → ℝ} {a b : ℝ}

open scoped ENNReal

/-- Fields of `Measurement` for the companion construction: `op`, `positive`, `total`. -/
structure Measurement (V : Submodule ℝ (Mat A)) (T : Type*) [MeasurableSpace T] where
  /-- `Measurement.op` has type `VectorMeasure T (Mat A)`. -/
  op : VectorMeasure T (Mat A)
  /-- `Measurement.positive` has type `∀ s, MeasurableSet s → (op s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  /-- `Measurement.total` has type `tester V (op Set.univ)`. -/
  total : tester V (op Set.univ)

namespace Measurement

variable (M : Measurement V T) {s : Set T}

omit [Nonempty A] in
/-- The outcome measure on the response space for a valid process. -/
def outcome (hx : proc V X) : Measure T :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (rp X (M.op s)))
    (by simp [M.op.empty,rp])
    (by
      intro f hm hd
      have h := (M.op.m_iUnion hm hd).mapL (pairMap X).toContinuousLinearMap
      have he : HasSum (fun i => rp X (M.op (f i))) (rp X (M.op (⋃ i, f i))) := h
      rw [← he.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
        (fun i => rp_nonneg hx.1 (M.positive _ (hm i))) he.summable])

omit [Nonempty A] in
open scoped Classical in
/-- `law` is given by `if h : proc V X then M.outcome h else 0`. -/
def law (X : Mat A) : Measure T := if h : proc V X then M.outcome h else 0

omit [Nonempty A] in
theorem result (hx : proc V X) (hs : MeasurableSet s) :
    M.law X s = ENNReal.ofReal (rp X (M.op s)) := by
  rw [law,dite_eq_left hx]
  exact Measure.ofMeasurable_apply _ hs

omit [Nonempty A] in
theorem probability (hx : proc V X) : IsProbabilityMeasure (M.law X) where
  measure_univ := by rw [M.result hx MeasurableSet.univ,M.total.rp_eq hx,ENNReal.ofReal_one]

omit [Nonempty A] in
theorem report (hx : proc V X) (hs : MeasurableSet s) :
    (M.law X).real s = rp (M.op s) X := by
  rw [measureReal_def,M.result hx hs,ENNReal.toReal_ofReal (rp_nonneg hx.1 (M.positive _ hs)),
    rp_comm]

omit [Nonempty A] in
theorem observable : Observable V (single V) M.law := by
  refine ⟨fun _ hx => M.probability hx,fun s hs => ?_⟩
  let H : Bool → Mat A := fun y => if y then M.op s else M.op sᶜ
  have hp (y : Bool) : (H y).PosSemidef := by
    cases y
    · exact M.positive _ hs.compl
    exact M.positive _ hs
  have ht : tester V (∑ y, H y) := by
    simpa [H,VectorMeasure.of_compl hs] using M.total
  refine ⟨_,⟨Bool,_,_,fun i => if i then 1 else 0,⟨H,hp,ht,rfl⟩,
    by rintro (_|_) <;> simp,rfl⟩,fun X hx => ?_⟩
  simp [expect,H,M.report hx hs]

end Measurement

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
