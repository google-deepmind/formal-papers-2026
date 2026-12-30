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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabSession

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent repetitions and products of physical Gaussian measurements
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Calibration ProductTest
open Control.Spin.Actual (appendKernel appendKernel_comp appendKernel_apply prepend)
variable {ν : X → Measure Y}

/-- Fields of `Fresh` for independent repetitions and products of physical Gaussian measurements:
`norm`, `append`. -/
structure Fresh (G : ℝ) (D : X → Spectrum ι M) (ν : X → Measure Y) : Prop where
  /-- `Fresh.norm` has type `∀ x, IsProbabilityMeasure (ν x)`. -/
  norm : ∀ x, IsProbabilityMeasure (ν x)
  /-- `Fresh.append` in independent repetitions and products of physical Gaussian measurements.
  -/
  append : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : X → Measure Ω), Session G D μ →
    Session G D (fun x => (μ x).prod (ν x))

theorem Observed.fresh (h : Observed G D ν) : Fresh G D ν where
  norm := h.probability
  append {Ω} _ μ hμ := by
    have : ∀ x, IsProbabilityMeasure (ν x) := h.probability
    simp_rw [← appendKernel_comp]
    refine .adaptive hμ (fun x => appendKernel Ω (ν x)) ?_
    intro ω
    simp_rw [appendKernel_apply]
    exact h.relabel (by fun_prop)

theorem Fresh.fixed (P : Measure Y) [IsProbabilityMeasure P] :
    Fresh G D (fun _ => P) where
  norm _ := inferInstance
  append {Ω} _ μ hμ := by
    simp_rw [← appendKernel_comp]
    exact .randomize hμ (appendKernel Ω P)

theorem Fresh.session (h : Fresh G D ν) : Session G D ν := by
  have : ∀ x, IsProbabilityMeasure (ν x) := h.norm
  let Q := Measure.dirac ()
  have hh : Session G D (fun _ => Q) := .start Q
  have he (x : X) : ((Q.prod (ν x)).map Prod.snd) = ν x := Measure.snd_prod
  simpa only [he] using (h.append _ hh).relabel measurable_snd

theorem Fresh.prod (h : Fresh G D μ) (k : Fresh G D ν) :
    Fresh G D (fun x => (μ x).prod (ν x)) where
  norm x := by
    have := h.norm x
    have := k.norm x
    infer_instance
  append {W} _ ρ hρ := by
    have : ∀ x, IsProbabilityMeasure (μ x) := h.norm
    have : ∀ x, IsProbabilityMeasure (ν x) := k.norm
    have he (x : X) := (measurePreserving_prodAssoc (ρ x) (μ x) (ν x)).map_eq
    simp_rw [← he]
    exact (k.append _ (h.append _ hρ)).relabel MeasurableEquiv.prodAssoc.measurable

theorem Fresh.map (h : Fresh G D μ) {f : Ω → Y} (hf : Measurable f) :
    Fresh G D (fun x => (μ x).map f) where
  norm x := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (h.norm x)
  append {W} _ ρ hρ := by
    have : ∀ x, IsProbabilityMeasure (μ x) := h.norm
    have he (x : X) := Measure.map_prod_map (ρ x) (μ x) measurable_id hf
    simp only [Measure.map_id] at he
    simp_rw [he]
    exact (h.append _ hρ).relabel (by fun_prop)

theorem fresh_cube [Fintype Ω] [MeasurableSingletonClass Ω] (P : Fin n → X → Law Ω)
    (h : ∀ i, Fresh G D (fun x => record (P i x))) :
    Fresh G D (fun x => record (cube (fun i => P i x))) := by
  induction n with
  | zero =>
    have he (x : X) : (fun i => P i x) = (Fin.elim0 : Fin 0 → Law Ω) :=
      funext fun i => i.elim0
    simp_rw [he]
    exact .fixed _
  | succ n ih =>
    simp_rw [prepend]
    exact ((h 0).prod (ih (fun i x => P i.succ x) (fun i => h i.succ))).map
      (measurable_of_countable _)


theorem includes (T : Tuning M G) (D : X → Spectrum ι M) :
    Includes (experiments G D) (T.settings D) := by
  intro m n tests
  exact (fresh_cube (G := G) (D := D) (fun i x => iid (coin (T.settings D (tests i) x)) n)
    (fun i => fresh_cube (fun _ : Fin n => fun x => coin (T.settings D (tests i) x))
      (fun _ => (Short.setup D (T.test (tests i).1 (tests i).2) (by simp)).observed.fresh))).session


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
