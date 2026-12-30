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

public import Papers.quantum_learning_and_measurement.LearnBridgeRecordVanishing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-exposure feedback experiments with arbitrary record spaces
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter ProbabilityTheory Calibration
open scoped Topology
universe u
variable {X : Type*} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {M : X → Device.{u} a} {ν : Measure Y} {μ : X → Measure Ω}
  {l b r : ℝ}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  [CompleteSpace G] [FiniteDimensional ℂ G]
  {v : ∀ x, Joint (M x).E H}

/-- `Observed` is given by `∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_
: CompleteSpace H) (_ : FiniteDimensional ℂ H) (u : H), ‖u‖ = 1 ∧ Tree M T 0 (fun x => atom (M
x).bath.e u) μ`. -/
def Observed (T : ℝ) (M : X → Device.{u} a) (μ : X → Measure Ω) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (u : H), ‖u‖ = 1 ∧ Tree M T 0 (fun x => atom (M x).bath.e u) μ

theorem from_detector (ha : 0 ≤ a) (hT : 0 ≤ T) (h : Policy.Observed T M μ) :
    Observed T M μ := by
  obtain ⟨H,G,nH,iH,cH,fH,nG,iG,cG,S,D,h⟩ := h
  refine ⟨H,nH,iH,cH,fH,S.e,S.unit,?_⟩
  have he : μ = fun x => D.localLaw (outgoing (M x).bath S 0 T (atom (M x).bath.e S.e)) := by
    funext x
    rw [h x,Detector.experiment,S.full.accepted_propagate _ ha hT]
    exact congrArg D.localLaw (send_one _)
  rw [he]
  exact Tree.endAt hT _ S D

theorem Observed.probability (h : Observed T M μ) (x : X) : IsProbabilityMeasure (μ x) where
  measure_univ := by
    obtain ⟨H,nH,iH,cH,fH,u,hu,h⟩ := h
    rw [h.mass,atom_norm,Bath.unit,hu,one_mul,one_pow,ENNReal.ofReal_one]

theorem Observed.vanishing (h : Observed T M μ) : Vanishing μ := by
  obtain ⟨H,nH,iH,cH,fH,u,hu,h⟩ := h
  exact h.vanishing (c := 1) (by intro x; rw [atom_norm,Bath.unit,hu,one_mul,one_pow])

theorem Observed.finite {ι : Type*} [Finite ι] (z : ι → X)
    (h : Observed T M μ) (ha : 0 ≤ a) (hT : 0 ≤ T)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ A ∈ Policy.finite, ∀ i, (μ (z i)).real s = A.read T (M (z i)).bath := by
  let _ := Fintype.ofFinite ι
  obtain ⟨H,nH,iH,cH,fH,u,hu,h⟩ := h
  obtain ⟨D,hD⟩ := h.reduce z hs
  exact ⟨D.trial hu,D.finiteR,fun i => (hD i).symm.trans (D.trial_run _ hu ha hT).symm⟩


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
