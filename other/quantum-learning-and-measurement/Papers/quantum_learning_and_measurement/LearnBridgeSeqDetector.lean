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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqVariation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform convergence over the events of any final detector
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open QuantumLearning.Control
open Probe Setting Joint Readout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : ℝ}

omit [CompleteSpace H] in
open scoped Classical in
theorem reduced_lip (v : Joint E H) (hv : ‖v‖ ^ 2 ≤ c) (A B : Op H) :
    |reduced v A - reduced v B| ≤ c * dist A B := by
  rw [← map_sub,dist_eq_norm]
  change |(inner ℂ v (send (A-B) v)).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc
    _ ≤ ‖v‖ * (‖A-B‖ * ‖v‖) := mul_le_mul_of_nonneg_left
      ((send (A-B)).le_of_opNorm_le (send_le _) v) (norm_nonneg _)
    _ = ‖v‖^2 * ‖A-B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)

open scoped Classical in
theorem local_event [FiniteDimensional ℂ H] {U : X → Type*}
    [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℂ (U x)]
    (v : ∀ x, Joint (U x) H) (D : Detector Ω H F)
    (hv : ∀ x, ‖v x‖ ^ 2 ≤ c)
    (hf : ∀ W : H →L[ℂ] F, CauchySeq (fun n => ‖send W (v (z n))‖^2)) :
    Variation z (fun x => D.localLaw (v x)) := by
  let s := {A : Op H | ∃ t : Set Ω, MeasurableSet t ∧ A = effect (D.branch t)}
  have : ProperSpace (Op H) := FiniteDimensional.proper ℂ _
  have hs : TotallyBounded s := by
    refine (isCompact_closedBall (0 : Op H) 1).totallyBounded.subset ?_
    rintro A ⟨t,ht,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Feedback.small_comp (by rw [ContinuousLinearMap.adjoint.norm_map]; exact D.small ht)
      (D.small ht)
  let f := fun n A => reduced (v (z n)) A
  have hh : ∀ A ∈ s, CauchySeq (fun n => f n A) := by
    rintro A ⟨t,ht,rfl⟩
    simp only [f,reduced_effect]
    exact hf _
  intro ε he
  obtain ⟨N,hN⟩ := compactTests hs f ((sq_nonneg _).trans (hv (z 0)))
    (fun n => reduced_lip _ (hv (z n))) hh ε he
  refine ⟨N,fun n hn m hm t ht => ?_⟩
  have hh' := hN n hn m hm _ ⟨t,ht,rfl⟩
  simpa only [Measure.real,Detector.local_apply _ _ ht,ENNReal.toReal_ofReal (sq_nonneg _),
    f,reduced_effect] using hh'


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
