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

public import Papers.quantum_learning_and_measurement.ReceiverSkySaturated

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every allowed pulse train defines a bounded real linear phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

variable {ι : Type*} [Fintype ι] {u : ι → ℂ}

/-- `pulseForm` in every allowed pulse train defines a bounded real linear phase. -/
def pulseForm (u : ι → ℂ) : Tape ι →ₗ[ℝ] ℝ where
  toFun := phaseSum u
  map_add' x y := by
    simp only [phaseSum,PiLp.add_apply,quadrupole,projection,mul_add,Complex.add_re,
      Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [phaseSum,PiLp.smul_apply,quadrupole,projection,mul_smul_comm,
      RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.reLm.map_smul r _

/-- `trainPhase` has type `Phase (Tape ι)` in every allowed pulse train defines a bounded real
linear phase. -/
def trainPhase (hu : ∀ i, ‖u i‖ ≤ 1) : Phase (Tape ι) where
  eval := pulseForm u
  bound x := by
    rw [PiLp.norm_eq_of_L1]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simpa only [quadrupole,projection,mul_zero,Complex.zero_re,sub_zero]
      using size_limit (hu i) (x i) 0

theorem identical_law (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) (x : Tape ι) :
    (tideReading hu M).law x = (coherent (trainPhase hu) M).law x := by
  rw [Family.at_phase]
  rfl

theorem identical_tests (A B : Set (Tape ι)) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    (∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
       familyGuarantee A B N (tideReading hu M) p) ↔
     ∃ (L : Phase (Tape ι)) (M : Readout Bool), familyGuarantee A B N (coherent L M) p := by
  constructor
  · rintro ⟨u,hu,M,h⟩
    exact ⟨trainPhase hu,M,by simpa only [familyGuarantee,identical_law] using h⟩
  · rintro ⟨L,M,h⟩
    obtain ⟨u,hu,he⟩ := decompose_phase L
    exact ⟨u,hu,M,by simpa only [familyGuarantee,Family.at_phase,coherent_law,he] using h⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
