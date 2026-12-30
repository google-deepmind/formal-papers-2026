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

public import Papers.quantum_learning_and_measurement.LearnBridgeSession

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Appending a fresh independent transcript to any preceding history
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

/-- `appendKernel` is given by `Kernel.id.prod (Kernel.const Ω P)`. -/
def appendKernel (Ω : Type) [MeasurableSpace Ω] (P : Measure Y) :=
  Kernel.id.prod (Kernel.const Ω P)

instance (Ω : Type) [MeasurableSpace Ω] (P : Measure Y) [IsProbabilityMeasure P] :
    IsMarkovKernel (appendKernel Ω P) := by
  unfold appendKernel
  infer_instance

theorem appendKernel_apply (P : Measure Y) [IsProbabilityMeasure P] (ω : Ω) :
    appendKernel Ω P ω = P.map (Prod.mk ω) := by
  simp only [appendKernel,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod]

theorem appendKernel_comp (P : Measure Y) [IsProbabilityMeasure P] (Q : Measure Ω) :
    appendKernel Ω P ∘ₘ Q = Q.prod P := by
  refine Measure.ext fun s hs => ?_
  rw [Feedback.comp_apply _ _ hs,Measure.prod_apply hs]
  refine lintegral_congr fun ω => ?_
  rw [appendKernel_apply,Measure.map_apply (by fun_prop) hs]

/-- Fields of `Fresh` for appending a fresh independent transcript to any preceding history:
`norm`, `append`. -/
structure Fresh (T : ℝ) (M : Z → Device.{u} a) (ν : Z → Measure Y) : Prop where
  /-- `Fresh.norm` has type `∀ x, IsProbabilityMeasure (ν x)`. -/
  norm : ∀ x, IsProbabilityMeasure (ν x)
  /-- `Fresh.append` in appending a fresh independent transcript to any preceding history. -/
  append : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Z → Measure Ω), Session T M μ →
    Session T M (fun x => (μ x).prod (ν x))

theorem Observed.fresh (h : Observed T M ν) : Fresh T M ν where
  norm := h.enlarge.probability
  append {Ω} _ μ hμ := by
    have : ∀ x, IsProbabilityMeasure (ν x) := h.enlarge.probability
    simp_rw [← appendKernel_comp]
    refine .adaptive hμ (fun x => appendKernel Ω (ν x)) ?_
    intro ω
    simp_rw [appendKernel_apply]
    exact h.relabel (by fun_prop)

theorem Fresh.fixed (P : Measure Y) [IsProbabilityMeasure P] :
    Fresh T M (fun _ => P) where
  norm _ := inferInstance
  append {Ω} _ μ hμ := by
    simp_rw [← appendKernel_comp]
    exact .randomize hμ (appendKernel Ω P)

theorem Fresh.session (h : Fresh T M ν) : Session T M ν := by
  have : ∀ x, IsProbabilityMeasure (ν x) := h.norm
  let Q := Measure.dirac ()
  have hh : Session T M (fun _ => Q) := .start Q
  have he (x : Z) : ((Q.prod (ν x)).map Prod.snd) = ν x := Measure.snd_prod
  simpa only [he] using (h.append _ hh).relabel measurable_snd


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
