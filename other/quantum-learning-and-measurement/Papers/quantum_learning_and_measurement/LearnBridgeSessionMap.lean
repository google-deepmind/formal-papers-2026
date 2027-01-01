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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleBit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relabelling within a single exposure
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

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {f : Ω → Y}

/-- `rename` in relabelling within a single exposure. -/
def rename (D : Detector Ω H G) (hf : Measurable f) : Detector Y H G where
  branch s := D.branch (f ⁻¹' s)
  empty := D.empty
  total := D.total
  additive s hs hd := by
    rw [Set.preimage_iUnion]
    refine D.additive _ (fun i => hf (hs i)) ?_
    intro i j hij
    exact Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (hd hij) h h'

omit [FiniteDimensional ℂ H] in
theorem rename_local (D : Detector Ω H G) (hf : Measurable f) (w : Joint E H) :
    (rename D hf).localLaw w = (D.localLaw w).map f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hf hs,Detector.local_apply _ _ hs,Detector.local_apply _ _ (hf hs)]
  rfl

theorem map_mix (K : Kernel Ω Y) (ν : Measure Ω) {F : Type} [MeasurableSpace F]
    {g : Y → F} (hg : Measurable g) : (K ∘ₘ ν).map g = K.map g ∘ₘ ν := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hg hs,Feedback.comp_apply _ _ (hg hs),Feedback.comp_apply _ _ hs]
  simp_rw [Kernel.map_apply' _ hg _ hs]

theorem Measured.relabel (h : Measured M r d n l v μ) (hf : Measurable f) :
    Measured M r d n l v (fun x => (μ x).map f) := by
  induction h with
  | finish hd h v S B =>
    simp_rw [← rename_local B hf]
    exact .finish hd h v S _
  | branch hd hl hr v S B K tail ih =>
    simp_rw [map_mix _ _ hf]
    refine .branch hd hl hr v S B (fun x => (K x).map f) ?_
    intro y
    simp_rw [Kernel.map_apply _ hf]
    exact ih y

theorem Observed.relabel (h : Observed T M μ) (hf : Measurable f) :
    Observed T M (fun x => (μ x).map f) := by
  obtain ⟨H,hH,hI,hC,hF,d,n,u,hu,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,d,n,u,hu,h.relabel hf⟩


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
