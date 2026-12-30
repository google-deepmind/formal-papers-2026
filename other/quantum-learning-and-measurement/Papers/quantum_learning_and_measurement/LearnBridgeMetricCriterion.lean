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

public import Papers.quantum_learning_and_measurement.LearnBridgeMetricRepresentative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The calibration criterion on the metric quotient for every microscopic section
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

open Calibration
variable (ha : 0 < a) (hT : 0 < T) (M : Z → Device.{u} a)

theorem metric_calibration [Nonempty Z] :
    let g := geometry ha hT M
    UniformCalibration (g.observed (experiments T M)) dist ↔
      TotallyBounded (Set.univ : Set g.Point) :=
  (((geometry ha hT M).calibration (transcripts ha hT M)).symm.trans
    (continuous ha hT M).1).trans (geometry ha hT M).covered

variable {ha hT M} {D : (geometry ha hT M).Point → Device.{u} a}

theorem Represents.criterion [Nonempty Z] (h : Represents ha hT M D) :
    let g := geometry ha hT M
    let e := calibrationError hT (distance T id) D
    (UniformCalibration (g.observed (experiments T M)) dist ↔
      TotallyBounded (Set.univ : Set g.Point)) ∧
    (TotallyBounded (Set.univ : Set g.Point) ↔ CompactMoments ha T D) ∧
    (CompactMoments ha T D ↔ DyadicSmall e) ∧
    (DyadicSmall e ↔ Calibrates (binary T D) dist) ∧
    (DyadicSmall e ↔ UniformSmall e) := by
  let g := geometry ha hT M
  let e := calibrationError hT (distance T id) D
  have ho := operational.{u} ha hT.le
  have hh : Comparison T D dist := by
    have hd : (fun q r => distance T id (D q) (D r)) = dist :=
      funext fun q => funext (h.realizes q)
    rw [← hd]
    exact ho.comparison ha hT.le D
  have hl : LowerAverages hT D e := fun m _ q => ho.lower (D q) ((D q).averaged hT m)
  have hu : UpperAverages hT D e := fun m _ q => ho.truncation ha hT.le (D q) ((D q).averaged hT m)
  obtain ⟨hc,hm,ha',hb⟩ := mesh_equivalences ha hT hh hl hu
  have hn : Covered (dist (α := g.Point)) ↔ TotallyBounded (Set.univ : Set g.Point) := by
    simpa only [Set.range_id,id_eq] using covered_iff_totallyBounded (id (α := g.Point))
  exact ⟨metric_calibration ha hT M,hn.symm.trans hc,hm,hm.symm.trans (hc.symm.trans hb.symm),ha'⟩


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
