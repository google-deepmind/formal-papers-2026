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

public import Papers.quantum_learning_and_measurement.ReceiverSkyArcNumbers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Opposite real energies accumulate a relative phase of twice the action
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `branchEnergy` is given by `two r 0 0 (-r)`. -/
def branchEnergy (r : ℝ) := two r 0 0 (-r)
/-- `tone` is given by `Complex.exp (t*Complex.I)`. -/
def tone (t : ℝ) := Complex.exp (t*Complex.I)
/-- `branches` is given by `ket (tone (-a)*x 0) (tone a*x 1)`. -/
def branches (a : ℝ) (x : Qubit) := ket (tone (-a)*x 0) (tone a*x 1)

theorem tone_add (a b : ℝ) : tone (a+b) = tone a * tone b := by
  simp only [tone,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem tone_unit (a : ℝ) : ‖tone a‖ = 1 := by
  simp [tone,Complex.norm_exp]

theorem tone_zero : tone 0 = 1 := by simp [tone]

theorem tone_real (a : ℝ) : (tone a).re = Real.cos a := by
  simp [tone,Complex.exp_re]

theorem branch_action (r : ℝ) (v : Qubit) :
    branchEnergy r v = ket (r*v 0) (-(r:ℂ)*v 1) := by
  simp only [branchEnergy,two_apply,zero_mul,zero_add,add_zero]

theorem branch_symm (r : ℝ) : (branchEnergy r).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,branch_action,
    ket_zero,ket_one,map_mul,map_neg,Complex.conj_ofReal]
  ring

theorem branch_distance (r s : ℝ) (v : Qubit) :
    ‖branchEnergy r v - branchEnergy s v‖ = |r-s| * ‖v‖ := by
  have h : branchEnergy r v - branchEnergy s v = (↑(r-s:ℝ) : ℂ) • branchEnergy 1 v := by
    apply qubit_ext <;>
      simp only [branch_action,PiLp.sub_apply,PiLp.smul_apply,ket_zero,ket_one,smul_eq_mul,
        Complex.ofReal_sub,Complex.ofReal_one] <;> ring
  rw [h,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [qubit_norm,branch_action,ket_zero,ket_one]

theorem tone_derivative (a t : ℝ) :
    HasDerivAt (fun s => tone (a*s)) (tone (a*t)*(a*Complex.I)) t := by
  have h : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a)
  exact (h.ofReal_comp.mul_const Complex.I).cexp

theorem branch_derivative (x : Qubit) (a t : ℝ) :
    HasDerivAt (fun s => branches (a*s) x)
      (velocity (branchEnergy a) (branches (a*t) x)) t := by
  have hf (s : ℝ) : branches (a*s) x =
      tone (-a*s) • ket (x 0) 0 + tone (a*s) • ket 0 (x 1) := by
    apply qubit_ext <;>
      simp only [branches,neg_mul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ket_zero,ket_one,
        mul_zero,add_zero,zero_add]
  have hd := ((tone_derivative (-a) t).smul_const (ket (x 0) 0)).add
    ((tone_derivative a t).smul_const (ket 0 (x 1)))
  simp only [hf]
  apply hd.congr_deriv
  apply qubit_ext <;>
    simp only [velocity,branch_action,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      ket_zero,ket_one,Complex.ofReal_neg] <;> ring

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
