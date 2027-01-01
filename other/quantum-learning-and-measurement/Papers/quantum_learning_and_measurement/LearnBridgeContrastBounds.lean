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

public import Papers.quantum_learning_and_measurement.LearnBridgePrincipalDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform size bounds for the numerator, denominator and the exact ratio
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Inverse

variable {a b c z y E O U V : ℂ}

theorem cosh_small (h : ‖z‖ ≤ 1) : ‖Complex.cosh z - 1‖ ≤ ‖z‖^2 := by
  rw [show Complex.cosh z - 1 = ((Complex.exp z - 1 - z) +
    (Complex.exp (-z) - 1 - -z)) / 2 by rw [Complex.cosh]; ring,
    norm_div,Complex.norm_ofNat]
  have hh := Complex.norm_exp_sub_one_sub_id_le (by simpa using h : ‖-z‖ ≤ 1)
  rw [norm_neg] at hh
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((norm_add_le _ _).trans ((add_le_add (Complex.norm_exp_sub_one_sub_id_le h) hh).trans_eq
      (by ring)))

theorem sinh_small (h : ‖z‖ ≤ 1) : ‖Complex.sinh z - z‖ ≤ ‖z‖^2 := by
  rw [show Complex.sinh z - z = ((Complex.exp z - 1 - z) -
    (Complex.exp (-z) - 1 - -z)) / 2 by rw [Complex.sinh]; ring,
    norm_div,Complex.norm_ofNat]
  have hh := Complex.norm_exp_sub_one_sub_id_le (by simpa using h : ‖-z‖ ≤ 1)
  rw [norm_neg] at hh
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((norm_sub_le _ _).trans ((add_le_add (Complex.norm_exp_sub_one_sub_id_le h) hh).trans_eq
      (by ring)))

/-- Fields of `Small` for uniform size bounds for the numerator, denominator and the exact ratio:
`low`, `high`, `radius`. -/
structure Small (a c : ℂ) : Prop where
  /-- `Small.low` has type `15/16 ≤ ‖a‖`. -/
  low : 15/16 ≤ ‖a‖
  /-- `Small.high` has type `‖a‖ ≤ 1`. -/
  high : ‖a‖ ≤ 1
  /-- `Small.radius` has type `‖c‖ ≤ 1/16`. -/
  radius : ‖c‖ ≤ 1/16

/-- `even` is given by `a * Complex.cosh c`. -/
def even (a c : ℂ) := a * Complex.cosh c
/-- `odd` is given by `a * Complex.sinh c`. -/
def odd (a c : ℂ) := a * Complex.sinh c

theorem Small.even_low (h : Small a c) : 4/5 ≤ ‖even a c‖ := by
  have hs := cosh_small (show ‖c‖ ≤ 1 by linarith [h.radius])
  have hl := norm_sub_norm_le (1:ℂ) (Complex.cosh c)
  rw [norm_one,norm_sub_rev] at hl
  rw [even,norm_mul]
  exact (by norm_num : (4:ℝ)/5 ≤ 15/16 * (15/16)).trans
    (mul_le_mul h.low (by nlinarith [h.radius,norm_nonneg c]) (by norm_num) (norm_nonneg _))

theorem Small.even_high (h : Small a c) : ‖even a c‖ ≤ 2 := by
  have hs := cosh_small (show ‖c‖ ≤ 1 by linarith [h.radius])
  have hl := norm_sub_norm_le (Complex.cosh c) (1:ℂ)
  rw [norm_one] at hl
  rw [even,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.high).trans
    (by nlinarith [h.radius,norm_nonneg c])

theorem Small.odd_high (h : Small a c) : ‖odd a c‖ ≤ 17/16 * ‖c‖ := by
  have hs := sinh_small (show ‖c‖ ≤ 1 by linarith [h.radius])
  have hl := norm_sub_norm_le (Complex.sinh c) c
  rw [odd,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.high).trans
    (by nlinarith [h.radius,norm_nonneg c])

theorem Small.odd_low (h : Small a c) : ‖c‖ ≤ 2 * ‖odd a c‖ := by
  have hs := sinh_small (show ‖c‖ ≤ 1 by linarith [h.radius])
  have hl := norm_sub_norm_le c (Complex.sinh c)
  rw [norm_sub_rev] at hl
  have hx : 15/16 * ‖c‖ ≤ ‖Complex.sinh c‖ := by nlinarith [h.radius,norm_nonneg c]
  rw [odd,norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right h.low (norm_nonneg (Complex.sinh c)),norm_nonneg c]

theorem Small.odd_bound (h : Small a c) : ‖odd a c‖ ≤ 1/10 := by
  linarith [h.odd_high,h.radius]

theorem Small.even_ne (h : Small a c) : even a c ≠ 0 :=
  norm_pos_iff.mp (by linarith [h.even_low])

theorem Small.ratio (h : Small a c) : ‖odd a c / even a c‖ ≤ 1/2 := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr h.even_ne)]
  linarith [h.odd_bound,h.even_low]


end Inverse
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
