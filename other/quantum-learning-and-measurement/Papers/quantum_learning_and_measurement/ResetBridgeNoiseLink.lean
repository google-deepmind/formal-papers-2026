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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relating the unscaled qubit circuit to a physical process tester
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


/-- `block` is given by `arms (ground b/√2) (excited b/√2) (2*ground b*excited b*c) s`. -/
def block (b c s : ℝ) :=
  arms (ground b/√2) (excited b/√2) (2*ground b*excited b*c) s

theorem block_cross (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : v ^ 2 + t ^ 2 = 1)
    (hs : v * s = b * c) (hc : c ^ 2 + (s * t) ^ 2 = 1) :
    cross channelSpace (block b c s) := by
  refine arms_cross ?_ (rotation hb h hs hc)
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),ground_sq hb,excited_sq hb]
  ring

theorem qubit_overlap (h : v ^ 2 + t ^ 2 = 1) (b c s : ℝ) :
    star (passed v t (left b)) ⬝ᵥ (transform b c s *ᵥ passed v t (right b)) =
      phasor (4*(ground b*excited b)^2*c + v*s*(ground b^2-excited b^2))
        (t*s*(ground b^2+excited b^2)) := by
  apply Complex.ext <;>
    simp [passed,transform,rotate,left,right,gate,phasor,mulVec,dotProduct,Fin.sum_univ_two,sq]
  · linear_combination 2*(ground b*excited b)^2*c * h
  · ring

theorem link (h : v ^ 2 + t ^ 2 = 1) (b c s : ℝ) :
    (output v t * block b c s).trace =
      star (passed v t (left b)) ⬝ᵥ (transform b c s *ᵥ passed v t (right b)) := by
  rw [qubit_overlap h,output_eq h,block,Matrix.add_mul,Matrix.smul_mul,trace_add,
    trace_smul,nominal_trace,derivative_trace,Complex.real_smul,phasor]
  have h₁ : ground b / √2 * (excited b / √2) = ground b * excited b / 2 := by
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_assoc 4 (ground b/√2),h₁,div_pow,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
