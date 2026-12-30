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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredReport

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open Phase.Certification.Integrated.Cuts.Sequential
variable [DecidableEq α] [DecidableEq β]
namespace RawReport
open Phase.Certification.Integrated.Cuts
open Phase.Certification.Integrated.Cuts.Operation
open Sector.Counted
variable [Countable ι] {Λ : ι → Type} [∀ i, MeasurableSpace (Λ i)]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {M : ∀ i, Sector (Λ i) β (A i)} {H : Mat β}
open QuantumLearning.CombFactor (traceOut foldTrace)
open scoped ENNReal
/-- `Weight` is given by `HasSum (fun i => traceOut ((M i).op Set.univ)) H`. -/
def Weight (M : ∀ i, Sector (Λ i) β (A i)) (H : Mat β) :=
  HasSum (fun i => traceOut ((M i).op Set.univ)) H

omit [Countable ι] in
omit [∀ i, DecidableEq (A i)] [DecidableEq β] in
theorem Weight.trace (h : Weight M H) :
    HasSum (fun i => (M i).mass.real Set.univ) H.trace.re := by
  classical
  let L := Complex.reCLM.comp (Matrix.traceLinearMap β ℝ ℂ).toContinuousLinearMap
  refine (h.mapL L).congr_fun fun i => ?_
  rw [measureReal_def,(M i).mass_apply MeasurableSet.univ,
    ENNReal.toReal_ofReal ((M i).size_pos MeasurableSet.univ)]
  change _ = (Matrix.trace (traceOut _)).re
  rw [foldTrace]
  rfl

omit [Countable ι] in
omit [∀ i, DecidableEq (A i)] [DecidableEq β] in
theorem Weight.finite (h : Weight M H) : IsFiniteMeasure (reference M) := by
  classical
  suffices reference M Set.univ = ENNReal.ofReal H.trace.re from
    ⟨this.trans_lt ENNReal.ofReal_lt_top⟩
  rw [reference,Sector.Counted.apply _ MeasurableSet.univ,← h.trace.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) h.trace.summable]
  exact tsum_congr fun i => by
    simp only [Set.preimage_univ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Weight.integrable (h : Weight M H) :
    Integrable (fun y => effect (maps M y)) (reference M) := by
  let _ := h.finite
  exact (integrable_const (1:ℝ)).mono' (effect_measurable M) (norm_one M)

theorem Weight.total (h : Weight M H) :
    (∫ y, effect (maps M y) ∂reference M) = H := by
  rw [reference,Sector.Counted.sum h.integrable]
  refine (tsum_congr fun i => ?_).trans h.tsum_eq
  simpa only [setIntegral_univ,maps] using (M i).effect_event MeasurableSet.univ

end RawReport
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
