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

public import Papers.quantum_learning_and_measurement.LearnBridgeEventAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The full two-event law for the physical diagonal detector
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout
namespace Setup
open Calibration Control.Readout InnerProductSpace


variable {G : ℝ} {α : Type} [Fintype α] [DecidableEq α]
    (S : Setup ι α G) (P : Spectrum ι M)

open scoped Classical in
theorem effect_self : effect S.receiver.observe = S.receiver.observe := by
  let x := vector S.detect
  have hx : ‖x‖ = 1 := vector_norm S.detected
  change effect (rankOne ℂ x x) = rankOne ℂ x x
  simp only [effect,adjoint_rankOne,rankOne_comp,rankOne_apply,inner_self_eq_norm_sq_to_K,
    hx,RCLike.ofReal_one,one_pow,one_smul]

open scoped Classical in
theorem effect_le : S.receiver.observe ≤ 1 := by
  have hh : effect S.receiver.observe ≤ 1 := by
    apply (ContinuousLinearMap.norm_map_le_norm_iff_le _).mp
    intro x
    exact (S.receiver.observe.le_of_opNorm_le S.receiver.contraction _).trans_eq (one_mul _)
  exact S.effect_self ▸ hh

open scoped Classical in
/-- `detector` is given by `two S.positive.nonneg S.effect_le`. -/
def detector : Detector Bool (Levels α) (Levels α) :=
  two S.positive.nonneg S.effect_le

open scoped Classical in
/-- `reports` is given by `record (coin ⟨S.probability P,S.nonneg_probability P,S.probability_le
P⟩)`. -/
def reports := record (coin ⟨S.probability P,S.nonneg_probability P,S.probability_le P⟩)

open scoped Classical in
instance reports_prob : IsProbabilityMeasure (S.reports P) := by unfold reports; infer_instance

open scoped Classical in
theorem reports_set (s : Set Bool) :
    (S.reports P).real s =
      (if true ∈ s then S.probability P else 0) +
      (if false ∈ s then 1-S.probability P else 0) := by
  rw [Measure.real,reports,record_apply _ (Set.to_countable _).measurableSet,
    ENNReal.toReal_ofReal]
  · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [ProductTest.Law.avg,coin,ht,hf]
  exact ProductTest.Law.nonneg _ (fun j => by by_cases hj : j ∈ s <;> simp [hj])

open scoped Classical in
theorem reports_yes : (S.reports P).real {true} = S.probability P := by simp [reports_set]

open scoped Classical in
theorem reports_event (s : Set Bool) (hs : MeasurableSet s) :
    (S.reports P).real s =
      ((S.receiver.observeEvent (S.detector.branch s) (S.detector.small hs)).response P).re := by
  have he : effect (S.detector.branch s) = chosen S.receiver.observe s :=
    sqrt_effect (chosen_pos S.positive.nonneg S.effect_le s)
  rw [← expectation_event,he,chosen,map_add,reports_set]
  split_ifs <;> simp only [map_sub,map_zero,expectation_one,expectation_test,
    Complex.add_re,Complex.sub_re,Complex.one_re,Complex.zero_re,probability]

open scoped Classical in
theorem observed {X : Type} (D : X → Spectrum ι M) :
    Observed G D (fun x => S.reports (D x)) :=
  ⟨fun _ => inferInstance,_,_,_,_,_,inferInstance,_,_,_,S.receiver,S.detector,
    vector_norm S.prepared,fun x => S.reports_event (D x)⟩

open scoped Classical in
theorem recorded {X : Type} (D : X → Spectrum ι M) :
    During.Recorded G D (fun x => S.reports (D x)) :=
  During.final_record (S.observed D)


end Setup
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
