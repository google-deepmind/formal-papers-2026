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

public import Papers.quantum_learning_and_measurement.DustContact
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Four orientations of a separation in the impact plane
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `turn` in four orientations of a separation in the impact plane. -/
def turn : Circle :=
  ⟨⟨Real.sqrt (1/2), Real.sqrt (1/2)⟩, by
    change (⟨Real.sqrt (1/2), Real.sqrt (1/2)⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
    have h2 : ‖(⟨Real.sqrt (1/2), Real.sqrt (1/2)⟩ : ℂ)‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp
      nlinarith only [h]
    nlinarith only [norm_nonneg (⟨Real.sqrt (1/2), Real.sqrt (1/2)⟩ : ℂ),h2]⟩

theorem turn_square : (turn : ℂ)^2 = Complex.I := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  apply Complex.ext <;> rw [sq] <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im] <;>
    dsimp [turn] <;> nlinarith only [h]

/-- `alignment` is given by `shear earth finish * (conj z)^2`. -/
def alignment (z : ℂ) := shear earth finish * (conj z)^2

theorem rotation_step (z : ℂ) :
    alignment (rotation turn z) = alignment z * (-Complex.I) := by
  rw [alignment,rotation_apply,map_mul,mul_pow,← map_pow,turn_square,Complex.conj_I,alignment]
  ring

/-- `cut` is given by `951/10^37`. -/
def cut : ℝ := 951/10^37
/-- `threshold` is given by `cut * ‖z‖^2`. -/
def threshold (z : ℂ) : ℝ := cut * ‖z‖^2

theorem rotate_threshold (z : ℂ) : threshold (rotation turn z) = threshold z := by
  rw [threshold,threshold,LinearIsometryEquiv.norm_map]

theorem radial_bound (z : ℂ) : 2 * threshold z ^ 2 ≤ ‖alignment z‖^2 := by
  rw [threshold,alignment,norm_mul,norm_pow,Complex.norm_conj,mul_pow,mul_pow]
  have hs : 2*cut^2 ≤ ‖shear earth finish‖^2 := by
    rw [earth_shear_squared]
    norm_num [tick,numerator,cut]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
