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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionLabelPulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Running the two configurations for every occurrence of a field sample
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

variable {ι : Type*} [Fintype ι]

/-- `actionScale` is given by `μ*b^2/(2*hbar)*T`. -/
def actionScale (μ b hbar T : ℝ) := μ*b^2/(2*hbar)*T
/-- `fieldAt` is given by `(actionScale μ b hbar (T i))⁻¹ • x i`. -/
def fieldAt (μ b hbar : ℝ) (T : ι → ℝ) (i : ι) (x : Tape ι) :=
  (actionScale μ b hbar (T i))⁻¹ • x i

lemma project_scale (r : ℝ) (u E : ℂ) :
    quadrupole u (r • E) = r * quadrupole u E := by
  rw [quadrupole,quadrupole,projection_cartesian,projection_cartesian,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

omit [Fintype ι] in
theorem pulse_phase {μ b hbar : ℝ} {T : ι → ℝ} (i : ι) (u : ℂ)
    (h : 0 < actionScale μ b hbar (T i)) (x : Tape ι) :
    frequency μ b hbar u (fieldAt μ b hbar T i x) * T i = quadrupole u (x i) := by
  rw [frequency,fieldAt,project_scale]
  calc
    _ = actionScale μ b hbar (T i) * ((actionScale μ b hbar (T i))⁻¹ * quadrupole u (x i)) := by
      unfold actionScale
      ring
    _ = _ := mul_inv_cancel_left₀ h.ne' _

omit [Fintype ι] in
theorem labelled_train {μ b hbar : ℝ} {T : ι → ℝ} (ht : ∀ i, 0 ≤ T i)
    (h : ∀ i, 0 < actionScale μ b hbar (T i)) (u : ι → ℂ) (s : Finset ι) :
    Run (Tape ι) Qubit (fun x => splitter (rotated (∑ i ∈ s, quadrupole (u i) (x i))))
      (fun x y => ∑ i ∈ s, |quadrupole (u i) (x i) - quadrupole (u i) (y i)|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Run.control splitter.toLinearIsometry initial_rotation
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,add_comm (quadrupole (u j) _),
      add_comm |quadrupole (u j) _-quadrupole (u j) _|]
    simpa only [pulse_phase j _ (h j)] using
      one_label ih μ b hbar (u j) (fieldAt μ b hbar T j) (ht j)

theorem physical_train {μ b hbar : ℝ} {T : ι → ℝ} (ht : ∀ i, 0 ≤ T i)
    (h : ∀ i, 0 < actionScale μ b hbar (T i)) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Run (Tape ι) Qubit (fun x => rotated (phaseSum u x)) (fun x y => ‖x-y‖) := by
  have hp := Run.control splitter.symm.toLinearIsometry (labelled_train ht h u Finset.univ)
  change Run (Tape ι) Qubit (fun x => splitter.symm (splitter (rotated (phaseSum u x)))) _ at hp
  simp only [LinearIsometryEquiv.symm_apply_apply] at hp
  refine Run.relax (fun x y => ?_) hp
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum fun i _ => size_limit (hu i) (x i) (y i)

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
