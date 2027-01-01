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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorEffect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality with the supremum over all final measurable observations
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

theorem observe_trial (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a)
    {S : Trial} (hs : S ∈ finite) :
    ∃ μ : X → Measure Bool, Observed T M μ ∧
      ∀ x, (μ x).real {true} = S.read T (M x).bath := by
  have hf : FiniteDimensional ℂ S.H := hs
  have hc : CompleteSpace S.H := FiniteDimensional.completeSpace ℂ _
  let A := S.setting
  let D := binaryPOVM A
  let μ := fun x => D.experiment A.system T (M x).bath
  refine ⟨μ,⟨S.H,S.H,inferInstance,inferInstance,hc,hf,
    inferInstance,inferInstance,hc,A.system,D,fun _ => rfl⟩,?_⟩
  intro x
  rw [Measure.real]
  change (D.experiment _ _ _ _).toReal = A.born T (M x).bath
  rw [D.experiment_apply A.system ha.le hT _ (measurableSet_singleton true),
    ENNReal.toReal_ofReal ((D.event A.system _).born_nonneg _ _)]
  exact yes_born A _ ha hT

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
    obtain ⟨A,hA,h⟩ := ho.binary ha hT hs
    exact Or.inr ⟨A,hA,by rw [h x,h y]⟩
  rintro (rfl | ⟨A,hA,rfl⟩)
  · exact Set.mem_insert _ _
  obtain ⟨ν,ho,h⟩ := observe_trial ha hT M hA
  exact Or.inr ⟨Bool,inferInstance,ν,{true},ho,measurableSet_singleton _,
    by rw [h x,h y]⟩

theorem event_metric (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) (x y : X) :
    sSup (eventDifferences T M x y) = metric T (M x) (M y) := by
  rw [event_exact ha hT M]
  rfl


end Policy
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
