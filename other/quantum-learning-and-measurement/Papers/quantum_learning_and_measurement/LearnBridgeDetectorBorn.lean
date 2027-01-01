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

public import Papers.quantum_learning_and_measurement.LearnBridgeEffectMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# POVM probabilities after the joint propagator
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
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
namespace Readout
variable {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace H] [CompleteSpace G]

namespace Detector
variable (D : Detector Ω H G) {s : Set Ω}

/-- `direct` is given by `D.law (state x) fun A => (state_effect x A).symm ▸ sq_nonneg _`. -/
def direct (x : H) := D.law (state x) fun A => (state_effect x A).symm ▸ sq_nonneg _

/-- `localLaw` is given by `D.law (reduced v) fun A => (reduced_effect v A).symm ▸ sq_nonneg _`.
-/
def localLaw (v : Joint E H) :=
  D.law (reduced v) fun A => (reduced_effect v A).symm ▸ sq_nonneg _

theorem direct_apply (x : H) (hs : MeasurableSet s) :
    D.direct x s = ENNReal.ofReal (‖D.branch s x‖^2) := by
  rw [direct,law_apply _ _ _ hs,state_effect]

theorem direct_univ (x : H) : D.direct x Set.univ = ENNReal.ofReal (‖x‖^2) := by
  rw [direct,law_univ,state_one]

theorem local_apply (v : Joint E H) (hs : MeasurableSet s) :
    D.localLaw v s = ENNReal.ofReal (‖send (D.branch s) v‖^2) := by
  rw [localLaw,law_apply _ _ _ hs,reduced_effect]

theorem local_univ (v : Joint E H) : D.localLaw v Set.univ = ENNReal.ofReal (‖v‖^2) := by
  rw [localLaw,law_univ,reduced_one]

theorem small (hs : MeasurableSet s) : ‖D.branch s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  have h := measure_mono (μ := D.direct x) (Set.subset_univ s)
  rw [D.direct_apply x hs,D.direct_univ,ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
  rw [one_mul]
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- `event` is given by `⟨S,D.branch s,D.small hs⟩`. -/
def event (S : Bath H 1) (hs : MeasurableSet s) : Setting H G :=
  ⟨S,D.branch s,D.small hs⟩

/-- `experiment` is given by `D.localLaw (S.full.accepted T M)`. -/
def experiment (S : Bath H 1) (T : ℝ) (M : Bath E a) :=
  D.localLaw (S.full.accepted T M)

theorem experiment_prob (S : Bath H 1) (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) :
    IsProbabilityMeasure (D.experiment S T M) where
  measure_univ := by
    rw [experiment,local_univ]
    change ENNReal.ofReal (S.full.born T M) = 1
    rw [full_born S M ha hT,ENNReal.ofReal_one]

theorem experiment_apply (S : Bath H 1) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (M : Bath E a) (hs : MeasurableSet s) :
    D.experiment S T M s = ENNReal.ofReal ((D.event S hs).born T M) := by
  let A := D.event S hs
  have h := (S.full.accepted_sum ha hT M).mapL (send A.accept)
  change HasSum (fun n => send A.accept (A.system.full.vectorLayer T M n)) _ at h
  simp_rw [A.send_layer M ha] at h
  have he := (A.accepted_sum ha hT M).unique h
  rw [experiment,local_apply _ _ hs,born,he]
  rfl


end Detector
end Readout
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
