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

public import Papers.quantum_learning_and_measurement.LearnBridgeVectorBessel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuous-time orthogonal frequencies for arbitrary periods
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}

open Bessel

variable {P : ℝ}

/-- `harmonic` is given by `wave (2 * Real.pi * n / P)`. -/
def harmonic (P : ℝ) (n : ℤ) := wave (2 * Real.pi * n / P)

theorem harmonic_ortho (hp : 0 < P) (hn : n ≠ 0) :
    (∫ t in Set.Ico 0 P, harmonic P n t) = 0 := by
  have hz : ((2 * Real.pi * n / P:ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn)) hp.ne')) Complex.I_ne_zero
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hp.le]
  simp only [harmonic,wave,integral_exp_mul_complex hz,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero]
  have he : ((2 * Real.pi * n / P:ℝ) : ℂ) * Complex.I * P =
      n * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    have : (P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
  rw [he,Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]

theorem harmonic_system (hp : 0 < P) :
    System (volume.restrict (Set.Ico 0 P)) (harmonic P) P := by
  refine ⟨hp,fun i => (wave_continuous _).aestronglyMeasurable,
    fun i y => (wave_norm _ _).le,fun i => ?_,fun i j hij => ?_⟩
  · have he (t : ℝ) : conj (harmonic P i t) * harmonic P i t = 1 := by
      rw [harmonic,mul_comm,← wave_sub,sub_self,wave_zero]
    simp [he,Measure.real,Real.volume_Ico,hp.le]
  have he (t : ℝ) : conj (harmonic P i t) * harmonic P j t = harmonic P (j-i) t := by
    rw [harmonic,harmonic,mul_comm,← wave_sub,harmonic,Int.cast_sub,mul_sub,sub_div]
  simp_rw [he]
  exact harmonic_ortho hp (sub_ne_zero.mpr hij.symm)

theorem tone_system :
    System (volume.restrict (Set.Ico (0:ℝ) 2)) tone 2 := by
  have he : harmonic 2 = tone := by
    funext i
    rw [harmonic,tone]
    congr 1
    ring
  exact he ▸ harmonic_system (by norm_num : (0:ℝ) < 2)


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
