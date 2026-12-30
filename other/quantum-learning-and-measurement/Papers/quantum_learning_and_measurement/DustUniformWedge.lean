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

public import Papers.quantum_learning_and_measurement.DustUniformStretch
public import Papers.quantum_learning_and_measurement.DustUniformDet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The determinant can be computed in any orthonormal pair of axes
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

theorem decompose (z : ℂ) : p.endpoint z =
    z.re • p.endpoint 1 + z.im • p.endpoint Complex.I := by
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  have e := congrArg p.transport h
  rw [map_add,map_smul,map_smul] at e
  exact e.symm

theorem wedge_transform (z w : ℂ) :
    wedge (p.endpoint z) (p.endpoint w) = p.detJ * wedge z w := by
  rw [p.decompose z,p.decompose w,p.jacobian]
  simp only [wedge,Complex.real_smul,Complex.mul_im,Complex.mul_re,Complex.conj_im,
    Complex.conj_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem wedge_axes {z : ℂ} (hz : ‖z‖ = 1) (a b : ℝ) :
    wedge (a • z) (b • (Complex.I*z)) = a*b := by
  have h : conj z*z = 1 := by rw [Complex.conj_mul',hz,Complex.ofReal_one,one_pow]
  have e : conj (a • z)*(b • (Complex.I*z)) = (a:ℂ)*b*Complex.I := by
    simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
    calc
      _ = (a:ℂ)*b*Complex.I*(conj z*z) := by ring
      _ = _ := by rw [h,mul_one]
  rw [wedge,e]
  simp

end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
