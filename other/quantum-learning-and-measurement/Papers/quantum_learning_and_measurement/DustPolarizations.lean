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

public import Papers.quantum_learning_and_measurement.DustOrbit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two polarization components at a retarded phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

/-- `strength` is given by `4 * o.weight * o.radius^2 * o.omega^4`. -/
def strength : ℝ := 4 * o.weight * o.radius^2 * o.omega^4

/-- `harmonic` is given by `⟨(1+c^2)*Real.cos (2*t), 2*c*Real.sin (2*t)⟩`. -/
def harmonic (c t : ℝ) : ℂ :=
  ⟨(1+c^2)*Real.cos (2*t), 2*c*Real.sin (2*t)⟩

theorem polar (c t : ℝ) :
    ((Real.cos t:ℂ) + Complex.I*c*(Real.sin t:ℂ))^2 -
    (-(Real.sin t:ℂ) + Complex.I*c*(Real.cos t:ℂ))^2 = harmonic c t := by
  have H := Real.sin_sq_add_cos_sq t
  apply Complex.ext <;>
    simp only [harmonic, sq, Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Real.cos_two_mul,Real.sin_two_mul]
  · linear_combination -(1+c^2)*H
  · ring

theorem retarded (t : ℝ) : o.incident t = (o.strength:ℂ) * harmonic o.aspect (o.angle t) := by
  rw [incident,binary,sky,speed,strength,← polar]
  push_cast
  ring

theorem polar_norm (c t : ℝ) :
    ‖harmonic c t‖^2 = (2*c)^2 + ((1-c^2)*Real.cos (2*t))^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,harmonic]
  dsimp
  linear_combination 4*c^2 * Real.sin_sq_add_cos_sq (2*t)

theorem minimum_amplitude (t : ℝ) :
    |o.strength| * |2*o.aspect| ≤ ‖o.incident t‖ := by
  rw [retarded,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,polar_norm]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
