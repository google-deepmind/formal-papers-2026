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

public import Papers.quantum_learning_and_measurement.LearnBridgeFourthSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Probability and overlap bounds in terms of the same two-sided power
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout

variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}

open scoped Classical in
/-- `band` is given by `T.amp^2 * P.both n`. -/
def band := T.amp^2 * P.both n

open scoped Classical in
theorem band_nonneg : 0 ≤ T.band P n :=
  mul_nonneg (sq_nonneg _) (P.both_nonneg _)

open scoped Classical in
theorem band_le : T.band P n ≤ 1 := by
  rw [band]
  refine (mul_le_mul_of_nonneg_left (P.both_bound n) (sq_nonneg _)).trans ?_
  have hp := T.positive
  have h := pow_le_pow_left₀ (by positivity) T.small 2
  rw [mul_pow,Real.sq_sqrt P.nonneg] at h
  linarith

open scoped Classical in
theorem shift_sq {g : ι → ℝ} (h : g a.1 = T.amp) :
    ‖(modulation n a).shift P g‖^2 ≤ T.band P n / 2 := by
  rw [T.shift_norm P n a h,mul_pow,band,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (P.component_le n a) (sq_nonneg _)

open scoped Classical in
theorem parity_rare : ‖T.parity P n a b true‖ ≤ T.band P n := by
  exact ((modulation n a).odd_bound (modulation n b) P _
    (T.shift_small P n a (T.left a b)) (T.shift_small P n b (T.right a b))).trans
      ((add_le_add (T.shift_sq P n a (T.left a b))
        (T.shift_sq P n b (T.right a b))).trans_eq (add_halves _))

open scoped Classical in
theorem probability_rare (q : Spoke) :
    T.chances P n (a,b,true,q) ≤ T.band P n := by
  let A := T.pair a b
  let u := modulation n a
  let v := modulation n b
  change (A.four u v (phaseAt q) true).probability P ≤ _
  refine (le_add_of_nonneg_right
    ((A.four u v (phaseAt q).opposite true).nonneg_probability P)).trans ?_
  rw [A.odd_sum]
  have hu := (u.mass_high P A.strength).trans (T.shift_sq P n a (T.left a b))
  have hv := (v.mass_high P A.strength).trans (T.shift_sq P n b (T.right a b))
  linarith [T.band_nonneg P n]

open scoped Classical in
theorem fourth_scale (m : ℕ) :
    fourth (T.band P n) m ≤ (1+T.amp^2)^2 * fourth (P.both n) m := by
  have hq := P.both_nonneg n
  let c := 1 + T.amp^2
  have hc : 1 ≤ c := le_add_of_nonneg_right (sq_nonneg _)
  have h : T.band P n ≤ c * P.both n :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hq
  refine (fourth_mono (T.band_nonneg P n) h (Nat.cast_nonneg m)).trans ?_
  change fourth (c * _) _ ≤ c^2 * fourth _ _
  unfold fourth
  rw [mul_pow,mul_add,← mul_div_assoc,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith : c ≤ c^2) hq) (by positivity))

open scoped Classical in
theorem even_suppressed (m : ℕ) :
    ‖T.parity P n a b true‖^4 * fourth 1 m ≤ fourth (T.band P n) m := by
  have hp := T.band_nonneg P n
  have hq := T.band_le P n
  have h₂ : ‖T.parity P n a b true‖^4 ≤ T.band P n ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (T.parity_rare P n a b) _).trans
      (pow_le_pow_of_le_one hp hq (by decide))
  unfold fourth
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,one_pow,mul_one]
  exact add_le_add (div_le_div_of_nonneg_right h₂ (by positivity))
    (div_le_div_of_nonneg_right (h₂.trans (by nlinarith)) (by positivity))


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
