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

public import Papers.quantum_learning_and_measurement.DustImpulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A band of orbital parameters at the stated distance
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
namespace Orbit
variable (o : Orbit)

/-- A parameter box for the circular model, with time in seconds. -/
structure Band : Prop where
  /-- `Band.strengthLo` has type `25/10^45 ≤ |o.strength|`. -/
  strengthLo : 25/10^45 ≤ |o.strength|
  /-- `Band.strengthHi` has type `|o.strength| ≤ 30/10^45`. -/
  strengthHi : |o.strength| ≤ 30/10^45
  /-- `Band.aspectLo` has type `9/100 ≤ |o.aspect|`. -/
  aspectLo : 9/100 ≤ |o.aspect|
  /-- `Band.aspectHi` has type `|o.aspect| ≤ 11/100`. -/
  aspectHi : |o.aspect| ≤ 11/100
  /-- `Band.frequency` has type `|o.omega| ≤ 21/10^8`. -/
  frequency : |o.omega| ≤ 21/10^8

theorem ceiling (h : o.Band) : o.limit ≤ 3037/10^47 := by
  have hq := pow_le_pow_left₀ (abs_nonneg _) h.aspectHi 2
  rw [sq_abs] at hq
  apply le_trans (mul_le_mul h.strengthHi (add_le_add_right hq 1)
    (by positivity) (by positivity))
  norm_num

theorem minor (h : o.Band) : 225/10^47 ≤ |o.strength| * |o.aspect| := by
  apply le_trans _ (mul_le_mul h.strengthLo h.aspectLo (by norm_num) (abs_nonneg _))
  norm_num

theorem duration {t : ℝ} (h : o.Band) (ht : t ∈ Icc 0 finish) : t^2*o.limit ≤ 1/2 := by
  apply le_trans (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) (o.ceiling h)
    o.limit_nonneg (sq_nonneg _))
  norm_num [finish]

theorem arc_bound {t : ℝ} (h : o.Band) (ht : t ∈ Icc 0 finish) :
    o.limit * |o.omega| * t ≤ 6384 / 10^49 := by
  have hm := mul_le_mul (o.ceiling h) h.frequency (abs_nonneg _) (by norm_num)
  apply le_trans (mul_le_mul hm ht.2 ht.1 (by norm_num))
  norm_num [finish]

theorem bound_error {t : ℝ} (h : o.Band) (ht : t ∈ Icc 0 finish) :
    2*(t^2*o.limit)^2 ≤ t^2/10^75 := by
  have hu : t^2*o.limit^2 ≤ 1/(2*10^75) := by
    apply le_trans (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2)
      (pow_le_pow_left₀ o.limit_nonneg (o.ceiling h) 2) (sq_nonneg _) (sq_nonneg _))
    norm_num [finish]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
