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

public import Papers.quantum_learning_and_measurement.DustDisplacement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A decrease in distance and an increase along the perpendicular axis
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set
open scoped ComplexConjugate

/-- `leading` is given by `z + pull (shear earth finish) z`. -/
def leading (z : ℂ) := z + pull (shear earth finish) z
/-- `errorFraction` is given by `2*(finish^2*amplitude)^2`. -/
def errorFraction : ℝ := 2*(finish^2*amplitude)^2

theorem fraction_value : errorFraction = 2/10^64 := by
  norm_num [errorFraction,finish,amplitude]

theorem final_error {x v : ℝ → ℂ} {z : ℂ}
    (h : Trajectory vacuum earth finish x v) (hx : x 0 = z) (hv : v 0 = 0) :
    |‖x finish‖ - ‖leading z‖| ≤ errorFraction*‖z‖ := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [leading,← sub_sub]
  exact earth_small.first_error earth_half h hx hv (right_mem_Icc.mpr duration_pos.le)

theorem leading_axes (b : ℝ) (hb : 0 ≤ b) :
    ‖leading (b:ℂ)‖ = ‖1+shear earth finish‖*b ∧
    ‖leading (Complex.I*b)‖ = ‖1-shear earth finish‖*b := by
  have h1 : leading (b:ℂ) = (1+shear earth finish)*b := by
    simp [leading,pull,add_mul]
  have h2 : leading (Complex.I*b) = (1-shear earth finish)*(Complex.I*b) := by
    simp only [leading,pull,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  rw [h1,h2,norm_mul,norm_mul (1-shear earth finish),norm_mul Complex.I,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  exact ⟨rfl,rfl⟩

theorem along_plus (z : ℂ) : ‖1+z‖^2 = (1+z.re)^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq]

theorem along_minus (z : ℂ) : ‖1-z‖^2 = (1-z.re)^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq,sub_eq_add_neg]

theorem contraction_axis :
    ‖1+shear earth finish‖ < 1 - 13410868/10^41 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [along_plus,earth_shear]
  norm_num [Complex.real_smul,pair,numerator,tick]

theorem extension_axis :
    1 + 13410868/10^41 < ‖1-shear earth finish‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [along_minus,earth_shear]
  norm_num [Complex.real_smul,pair,numerator,tick]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
