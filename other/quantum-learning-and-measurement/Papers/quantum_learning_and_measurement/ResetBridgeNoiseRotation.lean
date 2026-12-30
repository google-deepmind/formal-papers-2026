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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseGamma

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed real rotation matches both possible output vectors
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


/-- `transform` is given by `rotate (2*ground b*excited b*c) s`. -/
def transform (b c s : ℝ) := rotate (2*ground b*excited b*c) s
/-- `phasor` is given by `(x:ℂ)+Complex.I*y`. -/
def phasor (x y : ℝ) : ℂ := (x:ℂ)+Complex.I*y
/-- `passed` is given by `gate (phasor v t) *ᵥ x`. -/
def passed (v t : ℝ) (x : Q → ℂ) := gate (phasor v t) *ᵥ x

theorem rotation (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : v ^ 2 + t ^ 2 = 1)
    (hs : v * s = b * c) (hc : c ^ 2 + (s * t) ^ 2 = 1) :
    (2*ground b*excited b*c)^2 + s^2 = 1 := by
  rw [mul_pow,mul_pow,mul_pow,ground_sq hb,excited_sq hb]
  linear_combination hc - s^2 * h + congrArg (· ^ 2) hs

theorem fixed (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : v ^ 2 + t ^ 2 = 1)
    (hs : v * s = b * c) (hc : c ^ 2 + (s * t) ^ 2 = 1) :
    (transform b c s)ᴴ * transform b c s = 1 :=
  rotate_unitary (rotation hb h hs hc)

theorem matching (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : v ^ 2 + t ^ 2 = 1) (hs : v * s = b * c) :
    transform b c s *ᵥ passed v t (right b) =
      phasor c (s*t) • passed v t (left b) := by
  have ha := ground_sq hb
  have he := excited_sq hb
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [transform,passed,gate,phasor,mulVec,dotProduct,Fin.sum_univ_two,left,right,rotate]
  · linear_combination 2*ground b*c * he + ground b * hs
  · ring
  · linear_combination 2*excited b*v*c * ha - excited b*v * hs + excited b*s * h
  · linear_combination 2*excited b*t*c * ha - excited b*t * hs

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
