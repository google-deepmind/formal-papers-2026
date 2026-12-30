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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent interaction followed by an arbitrary event-valued observation
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

namespace Policy

variable {P : Set Trial}

open ProbabilityTheory ProductTest Readout
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

/-- `Observed` in coherent interaction followed by an arbitrary event-valued observation. -/
def Observed (T : ℝ) (M : X → Device.{u} a) (μ : X → Measure Ω) :=
  ∃ (H G : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (S : Bath H 1) (D : Detector Ω H G),
    ∀ x, μ x = D.experiment S T (M x).bath

theorem Observed.probability (h : Observed T M μ) (ha : 0 < a) (hT : 0 ≤ T) (x : X) :
    IsProbabilityMeasure (μ x) := by
  obtain ⟨H,G,nH,iH,cH,fH,nG,iG,cG,S,D,h⟩ := h
  rw [h x]
  exact D.experiment_prob S ha hT _

theorem Observed.regular (h : Observed T M μ) (ha : 0 < a) (hT : 0 ≤ T) :
    Calibration.Dominated μ := by
  obtain ⟨H,G,nH,iH,cH,fH,nG,iG,cG,S,D,h⟩ := h
  refine ⟨D.traceMeasure,inferInstance,fun x => ?_⟩
  rw [h x]
  exact D.trace_bound S ha hT _

theorem Observed.binary (h : Observed T M μ) (ha : 0 < a) (hT : 0 ≤ T)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ A ∈ finite, ∀ x, (μ x).real s = A.read T (M x).bath := by
  obtain ⟨H,G,nH,iH,cH,fH,nG,iG,cG,S,D,h⟩ := h
  refine ⟨{ H := H, G := G, setting := D.event S hs },fH,fun x => ?_⟩
  rw [Measure.real,h x,D.experiment_apply S ha.le hT _ hs,
    ENNReal.toReal_ofReal ((D.event S hs).born_nonneg _ _)]
  rfl

theorem Observed.distance (h : Observed T M μ) (ha : 0 < a) (hT : 0 ≤ T)
    {s : Set Ω} (hs : MeasurableSet s) (x y : X) :
    |(μ x).real s - (μ y).real s| ≤ metric T (M x) (M y) := by
  obtain ⟨A,hA,h⟩ := h.binary ha hT hs
  rw [h x,h y]
  exact read_le ha hT hA _ _


end Policy
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
