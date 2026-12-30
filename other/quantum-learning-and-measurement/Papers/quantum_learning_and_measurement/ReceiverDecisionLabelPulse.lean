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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionLabels

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pulse of arbitrary duration in the configuration basis
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

theorem label_symmetric (μ b hbar : ℝ) (u E : ℂ) :
    (labelEnergy μ b hbar u E).IsSymmetric := by
  intro v w
  obtain ⟨v,rfl⟩ := splitter.surjective v
  obtain ⟨w,rfl⟩ := splitter.surjective w
  rw [label_change,label_change,splitter.inner_map_map,splitter.inner_map_map]
  exact gen_symm _ v w

theorem label_distance (μ b hbar : ℝ) (u E F : ℂ) (v : Qubit) :
    ‖labelEnergy μ b hbar u E v - labelEnergy μ b hbar u F v‖ =
      |frequency μ b hbar u E - frequency μ b hbar u F| * ‖v‖ := by
  obtain ⟨w,rfl⟩ := splitter.surjective v
  rw [label_change,label_change,← map_sub,splitter.norm_map,splitter.norm_map,gen_diff]

variable {A : Type*}

/-- `labPulse` in A pulse of arbitrary duration in the configuration basis. -/
def labPulse (μ b hbar : ℝ) (u : ℂ) (E : A → ℂ)
    {T : ℝ} (ht : 0 ≤ T) (a : A → ℝ) : Segment A Qubit where
  time := T
  duration := ht
  energy x _ := labelEnergy μ b hbar u (E x)
  symmetry x _ _ := label_symmetric _ _ _ _ _
  state x t := splitter (rotated (a x + frequency μ b hbar u (E x) * t))
  solution x t _ := label_solution _ _ _ _ _ _ _
  rate x y _ := |frequency μ b hbar u (E x) - frequency μ b hbar u (E y)|
  smooth _ _ := continuous_const
  bound x y _ _ v hv := by rw [label_distance,hv,mul_one]

theorem one_label {a : A → ℝ} {c : A → A → ℝ}
    (h : Run A Qubit (fun x => splitter (rotated (a x))) c)
    (μ b hbar : ℝ) (u : ℂ) (E : A → ℂ) {T : ℝ} (ht : 0 ≤ T) :
    let r := fun x => frequency μ b hbar u (E x)
    Run A Qubit (fun x => splitter (rotated (a x + r x*T)))
      (fun x y => c x y + |r x*T-r y*T|) := by
  dsimp only
  let P := labPulse μ b hbar u E ht a
  have h0 : Run A Qubit (fun x => P.state x 0) c := by simpa [P,labPulse] using h
  have hx (x y : A) : cost P x y =
      |frequency μ b hbar u (E x)*T - frequency μ b hbar u (E y)*T| := by
    rw [← sub_mul,abs_mul,abs_of_nonneg ht,mul_comm]
    simp [cost,P,labPulse,intervalIntegral.integral_const]
  have hr := Run.expose P h0
  simp only [hx] at hr
  exact hr

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
