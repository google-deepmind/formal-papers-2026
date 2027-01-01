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

public import Papers.quantum_learning_and_measurement.ReceiverSkyArcRecipe

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact optimum over three identical phase uses with fixed linear controls
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `zeroArm` is given by `two 1 0 0 0`. -/
def zeroArm := two 1 0 0 0
/-- `oneArm` is given by `two 0 0 0 1`. -/
def oneArm := two 0 0 0 1
/-- `plusEvent` in exact optimum over three identical phase uses with fixed linear controls. -/
def plusEvent : Qubit →ₗ[ℂ] ℂ where
  toFun x := (plusMinus x) 0
  map_add' x y := by rw [map_add,PiLp.add_apply]
  map_smul' r x := by rw [map_smul,PiLp.smul_apply];rfl

theorem shifted_arm (z : ℂ) (x : Qubit) : phaseUse zeroArm oneArm z x = shift z x := by
  rw [shift_action]
  apply qubit_ext <;> simp [phaseUse,zeroArm,oneArm,two_apply,ket_one,ket_zero]

theorem combined_arm (U : Qubit →ₗ[ℂ] Qubit) (z : ℂ) (x : Qubit) :
    phaseUse (plusEvent.comp (zeroArm.comp U)) (plusEvent.comp (oneArm.comp U)) z x =
      plusEvent (shift z (U x)) := by
  rw [← shifted_arm,phaseUse,phaseUse,map_add,map_smul]
  rfl

/-- `hasThreeUses` is given by `∃ (x : Qubit) (A B C D : Qubit →ₗ[ℂ] Qubit) (U V : Qubit →ₗ[ℂ] ℂ),
P = queryProbability x A B C D U V`. -/
def hasThreeUses (P : ℂ → ℝ) :=
  ∃ (x : Qubit) (A B C D : Qubit →ₗ[ℂ] Qubit) (U V : Qubit →ₗ[ℂ] ℂ),
    P = queryProbability x A B C D U V

theorem arc_three (a : ℝ) : hasThreeUses (arcP a) := by
  let b := beta (crest a)
  let R := mixGate (Real.sin (2*b)) (Real.cos (2*b))
  refine ⟨rotated b,zeroArm,oneArm,zeroArm,oneArm,plusEvent.comp (zeroArm.comp R),
     plusEvent.comp (oneArm.comp R),?_⟩
  funext z
  rw [queryProbability,combined_arm,shifted_arm,shifted_arm,shift_twice]
  rfl

theorem third_phase_optimum {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (p : ℝ) :
    (∃ P, hasThreeUses P ∧ unitProbability P ∧ separatesArcs a P p) ↔ p ≤ arcValue a := by
  constructor
  · rintro ⟨_,⟨x,A,B,C,D,U,V,rfl⟩,hb,hp⟩
    exact three_query_bound x A B C D U V ha hu hb hp
  · intro h
    refine ⟨arcP a,arc_three a,arc_bounded a,?_⟩
    intro z w hz hw h₁ h₂
    exact h.trans (arcs_attained ha hu z w hz hw h₁ h₂)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
