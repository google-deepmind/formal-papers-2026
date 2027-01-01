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

public import Papers.quantum_learning_and_measurement.ReceiverSkySpinEvolution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Hamiltonian exposure on any incoming state with its exact charge
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

theorem branches_zero (v : Qubit) : branches 0 v = v := by
  apply qubit_ext <;> simp [branches,ket_zero,ket_one,tone_zero]

theorem branches_global (x : ℝ) (v : Qubit) :
    branches x v = tone (-x) • shift (tone (2*x)) v := by
  apply qubit_ext
  · rw [branches,ket_zero,PiLp.smul_apply,smul_eq_mul,shift_action,ket_zero]
  · rw [branches,ket_one,PiLp.smul_apply,smul_eq_mul,shift_action,ket_one,
      ← mul_assoc,← tone_add,show -x+2*x=x by ring]

variable {E : Type*}

/-- `branchSegment` in the Hamiltonian exposure on any incoming state with its exact charge. -/
def branchSegment (f : E → Qubit) (r : E → ℝ) : Segment E Qubit where
  time := 1
  duration := zero_le_one
  energy x _ := branchEnergy (r x)
  symmetry x _ _ := branch_symm _
  state x t := branches (r x*t) (f x)
  solution _ _ _ := branch_derivative _ _ _
  rate x y _ := |r x-r y|
  smooth _ _ := continuous_const
  bound x y _ _ v hv := by rw [branch_distance,hv,mul_one]

theorem charge_branch {f : E → Qubit} {c : E → E → ℝ} (h : Run E Qubit f c)
    (r : E → ℝ) :
    Run E Qubit (fun x => branches (r x) (f x)) (fun x y => c x y + |r x-r y|) := by
  have h₀ : Run E Qubit (fun x => (branchSegment f r).state x 0) c := by
    simpa only [branchSegment,mul_zero,branches_zero] using h
  simpa [branchSegment,cost,intervalIntegral.integral_const] using
    Run.expose (branchSegment f r) h₀

/-- `spinState` is given by `plusMinus (branches t (mixGate (Real.sin (2*beta w)) (Real.cos
(2*beta w)) (branches (2*t) (rotated (beta w)))))`. -/
def spinState (w t : ℝ) :=
  plusMinus (branches t (mixGate (Real.sin (2*beta w)) (Real.cos (2*beta w))
    (branches (2*t) (rotated (beta w)))))

theorem spin_phase (w t : ℝ) :
    spinState w t = (tone (-t)*tone (-(2*t))) • plusMinus (interleaved w (tone (2*t))) := by
  have h : tone (2*(2*t)) = (tone (2*t))^2 := by
    rw [two_mul (2*t),tone_add,pow_two]
  simp only [spinState,branches_global,h,map_smul,smul_smul,interleaved,twoWindows,rotated]

theorem spin_output (a t : ℝ) :
    ‖(spinState (crest a) t) 0‖^2 = arcP a (tone (2*t)) := by
  rw [spin_phase,PiLp.smul_apply,smul_eq_mul,norm_mul,norm_mul,tone_unit,tone_unit,
    one_mul,one_mul]
  rfl

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
