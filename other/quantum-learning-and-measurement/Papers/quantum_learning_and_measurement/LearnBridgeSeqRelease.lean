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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqQuantum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniformity in every final test after any fixed quantum decoding
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Cq
namespace Subsequence
open Calibration.Subsequence
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {X : Type*} {z : ℕ → X} {Q : X → State Ω I} {ν : Measure Y}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Readout (effect reduced_effect)

open scoped Classical in
theorem terminal {U : X → Type*}
    [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℂ (U x)]
    (v : ∀ x, Joint (U x) H) (L : Post H I) (ω : Ω)
    {c : ℝ} (hv : ∀ x, ‖v x‖ ^ 2 ≤ c)
    (hf : ∀ W : Op H, CauchySeq (fun n => ‖send W (v (z n))‖^2)) :
    Uniform z (fun x => release L ω (v x)) := by
  let s := {A : Op H | ∃ W : Op H, ‖W‖ ≤ 1 ∧ A = effect W}
  have : ProperSpace (Op H) := FiniteDimensional.proper ℂ _
  have hs : TotallyBounded s := by
    refine (isCompact_closedBall (0 : Op H) 1).totallyBounded.subset ?_
    rintro A ⟨W,hW,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Feedback.small_comp (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hW) hW
  let f := fun n A => reduced (v (z n)) A
  have hh : ∀ A ∈ s, CauchySeq (fun n => f n A) := by
    rintro A ⟨W,_,rfl⟩
    simp only [f,reduced_effect]
    exact hf W
  intro ε he
  obtain ⟨N,hN⟩ := compactTests hs f ((sq_nonneg _).trans (hv (z 0)))
    (fun n => reduced_lip _ (hv (z n))) hh ε he
  refine ⟨N,fun n hn m hm D => ?_⟩
  rw [Test.value_release,Test.value_release]
  refine hN n hn m hm _ ⟨(D.ask.detector L ω).branch {true},
    Detector.small _ (measurableSet_singleton _),?_⟩
  rw [Test.detector,Readout.two,Readout.sqrt_effect
    (Readout.chosen_pos (D.ask.read_pos L ω) (D.ask.read_le L ω) _)]
  simp [Readout.chosen]


end Subsequence
end QuantumLearning.Control.Cq
end

end Papers.quantum_learning_and_measurement
