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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pairwise exact operational distance with intermediate Borel observations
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

namespace Feedback
open Policy

variable {P : Set Trial}

open ProbabilityTheory ProductTest Readout
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

/-- `eventDifferences` is given by `insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : X →
Measure Ω) (s : Set Ω), Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}`. -/
def eventDifferences (T : ℝ) (M : X → Device.{u} a) (x y : X) : Set ℝ :=
  insert 0 {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : X → Measure Ω) (s : Set Ω),
    Observed T M μ ∧ MeasurableSet s ∧ |(μ x).real s - (μ y).real s| = d}

theorem event_exact (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    eventDifferences T M x y = deviations T finite (M x) (M y) := by
  ext d
  constructor
  · rintro (rfl | ⟨Y,m,ν,s,ho,hs,rfl⟩)
    · exact Set.mem_insert _ _
    obtain ⟨A,hA,h⟩ := ho.finite (fun b : Bool => if b then x else y) ha.le hT hs
    exact Or.inr ⟨A,hA,by
      have hx : (ν x).real s = A.read T (M x).bath := h true
      have hy : (ν y).real s = A.read T (M y).bath := h false
      rw [hx,hy]⟩
  rintro (rfl | ⟨A,hA,rfl⟩)
  · exact Set.mem_insert _ _
  obtain ⟨ν,ho,h⟩ := observe_trial ha hT M hA
  exact Or.inr ⟨Bool,inferInstance,ν,{true},from_detector ha.le hT ho,measurableSet_singleton _,
    by rw [h x,h y]⟩

theorem event_metric (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    sSup (eventDifferences T M x y) = metric T (M x) (M y) := by
  rw [event_exact ha hT M]
  rfl


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
