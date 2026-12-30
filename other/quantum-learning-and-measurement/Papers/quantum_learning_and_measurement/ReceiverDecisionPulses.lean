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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionQuadrupole

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing the optimizing phase with a sequence of bounded pair separations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {ι : Type*} [Fintype ι]

/-- Abbreviation for `PiLp 1 (fun _ : ι => ℂ)`. -/
abbrev Tape (ι : Type*) := PiLp 1 (fun _ : ι => ℂ)

/-- `slot` in realizing the optimizing phase with a sequence of bounded pair separations. -/
def slot [DecidableEq ι] (i : ι) : ℂ →ₗ[ℝ] Tape ι where
  toFun z := PiLp.single 1 i z
  map_add' _ _ := PiLp.single_add 1 _
  map_smul' r z := by
    apply PiLp.ext
    intro j
    rw [PiLp.smul_apply,PiLp.single_apply,PiLp.single_apply,RingHom.id_apply]
    split <;> simp

theorem unpack [DecidableEq ι] (x : Tape ι) : ∑ i, slot i (x i) = x := by
  apply PiLp.ext
  intro j
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  change (∑ i, (PiLp.single 1 i (x i) : Tape ι) j) = x j
  simp [PiLp.single_apply]

/-- `phaseSum` is given by `∑ i, quadrupole (u i) (x i)`. -/
def phaseSum (u : ι → ℂ) (x : Tape ι) := ∑ i, quadrupole (u i) (x i)

theorem decompose_phase (L : Phase (Tape ι)) :
    ∃ u : ι → ℂ, (∀ i, ‖u i‖ ≤ 1) ∧ ∀ x, L.eval x = phaseSum u x := by
  classical
  have h (i : ι) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ t, L.eval (slot i t) = quadrupole z t := by
    apply finite_control (L.eval.comp (slot i))
    intro z
    exact (L.bound (slot i z)).trans_eq (PiLp.norm_single 1 (fun _ : ι => ℂ) i z)
  choose u hu he using h
  refine ⟨u,hu,fun x => ?_⟩
  conv_lhs => rw [← unpack x,map_sum]
  simp only [he,phaseSum]

theorem quadrupole_train {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Run (Tape ι) Qubit (fun x => rotated (phaseSum u x)) (fun x y => ‖x-y‖) := by
  refine Run.relax (fun x y => ?_)
    (train (fun i (x : Tape ι) => quadrupole (u i) (x i)) Finset.univ)
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun i _ => size_limit (hu i) (x i) (y i))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
