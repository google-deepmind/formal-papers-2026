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

public import Papers.quantum_learning_and_measurement.DustEllipse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The elliptic second moment increases under the tabulated tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

theorem north_interval :
    1+13410868402484641/10^50 < ‖endpoint Complex.I‖ ∧
    ‖endpoint Complex.I‖ < 1+13410868402484642/10^50 := by
  have hp := motion Complex.I
  have he := final_error hp.1 hp.2.1 hp.2.2
  have h₁ := (leading_axes 1 zero_le_one).2
  rw [Complex.ofReal_one,mul_one,mul_one] at h₁
  rw [h₁,Complex.norm_I,mul_one,fraction_value] at he
  have hl : 1+134108684024846416/10^51 < ‖1-shear earth finish‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [along_minus,earth_shear]
    norm_num [Complex.real_smul,pair,numerator,tick]
  have hu : ‖1-shear earth finish‖ < 1+134108684024846417/10^51 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [along_minus,earth_shear]
    norm_num [Complex.real_smul,pair,numerator,tick]
  unfold endpoint
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hl,hu]

theorem determinant_range : 1-1/10^67 < detPlane ∧ detPlane < 1 := by
  have h := abs_le.mp focusing_error
  rw [physical_energy] at h
  norm_num [tick,energyInteger] at h
  constructor <;> linarith only [h.1,h.2]

theorem stretch_bounds :
    stretch - 1 ∈ Ioo (2682173680496928/10^49) (2682173680496929/10^49) := by
  have hd := area_positive
  have lo := pow_lt_pow_left₀ north_interval.1 (by norm_num) (by decide : 2 ≠ 0)
  have up := pow_lt_pow_left₀ north_interval.2 (norm_nonneg _) (by decide : 2 ≠ 0)
  have ld := pow_lt_pow_left₀ determinant_range.1 (by norm_num) (by decide : 3 ≠ 0)
  have ud := pow_lt_pow_left₀ determinant_range.2 hd.le (by decide : 3 ≠ 0)
  unfold stretch
  rw [mem_Ioo,lt_sub_iff_add_lt,lt_div_iff₀ (by positivity),sub_lt_iff_lt_add,
    div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [lo,up,ld,ud]

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
