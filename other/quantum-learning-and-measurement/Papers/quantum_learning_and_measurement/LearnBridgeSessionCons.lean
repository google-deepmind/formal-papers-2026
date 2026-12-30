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

public import Papers.quantum_learning_and_measurement.LearnBridgeSessionProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product and finite tuple laws generated from independent transcripts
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

variable {ν : Z → Measure Y}

theorem Fresh.prod (h : Fresh T M μ) (k : Fresh T M ν) :
    Fresh T M (fun x => (μ x).prod (ν x)) where
  norm x := by
    have := h.norm x
    have := k.norm x
    infer_instance
  append {W} _ ρ hρ := by
    have : ∀ x, IsProbabilityMeasure (μ x) := h.norm
    have : ∀ x, IsProbabilityMeasure (ν x) := k.norm
    have he (x : Z) := (measurePreserving_prodAssoc (ρ x) (μ x) (ν x)).map_eq
    simp_rw [← he]
    exact (k.append _ (h.append _ hρ)).relabel MeasurableEquiv.prodAssoc.measurable

theorem Fresh.map (h : Fresh T M μ) {f : Ω → Y} (hf : Measurable f) :
    Fresh T M (fun x => (μ x).map f) where
  norm x := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (h.norm x)
  append {W} _ ρ hρ := by
    have : ∀ x, IsProbabilityMeasure (μ x) := h.norm
    have he (x : Z) := Measure.map_prod_map (ρ x) (μ x) measurable_id hf
    simp only [Measure.map_id] at he
    simp_rw [he]
    exact (h.append _ hρ).relabel (by fun_prop)

open Calibration ProductTest
variable [Fintype Ω] [MeasurableSingletonClass Ω]

theorem mass (P : Law Ω) (ω : Ω) :
    record P {ω} = ENNReal.ofReal (P.p ω) := by
  classical
  rw [record_apply _ (measurableSet_singleton _)]
  simp [Law.avg,Set.indicator]

theorem prepend (P : Fin (n + 1) → Law Ω) :
    record (cube P) =
    ((record (P 0)).prod (record (cube (fun i : Fin n => P i.succ)))).map
      (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
  refine Measure.ext_of_singleton fun w => ?_
  have hs : e ⁻¹' {w} = {w 0} ×ˢ {fun i : Fin n => w i.succ} := by
    ext ⟨x,y⟩
    change e (x,y) = w ↔ x = w 0 ∧ y = fun i : Fin n => w i.succ
    rw [← e.eq_symm_apply]
    exact Prod.ext_iff
  rw [mass,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hs,Measure.prod_prod,mass,mass,← ENNReal.ofReal_mul (Law.pos _ _)]
  simp only [cube,Fin.prod_univ_succ]


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
