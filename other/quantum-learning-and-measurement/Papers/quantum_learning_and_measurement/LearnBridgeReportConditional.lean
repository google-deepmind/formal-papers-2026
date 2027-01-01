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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportPilot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dependence on the observed pilot count without a multiplier on the sample size
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Reporting
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}

variable [Nonempty ι]

open scoped Classical in
theorem response_high (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (ht : 0 < t) (w : Outcomes (initialShots B t))
    (h : initialShots B t * (pilot B T P n).val / 4 ≤ count w) :
    (B.ρ + P.both n) / response t w ≤ liftFactor T ι * t^2 := by
  have ha := liftFactor_pos T ι
  rw [div_le_iff₀ (response_pos ht w)]
  refine (pilot_control B T P n ht (pilot_adequate B ht)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.trans (count_le ht w)) ha.le) ht.le).trans_eq ?_
  ring

open scoped Classical in
theorem response_all (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (ht : 0 < t) (w : Outcomes (initialShots B t)) :
    (B.ρ + P.both n) / response t w ≤
      extraScale T ι (pilot B T P n) (initialShots B t) * t^2 := by
  have ha := liftFactor_pos T ι
  have he := zero_lt_one.trans_le (extraScale_ge T ι (pilot B T P n) (initialShots B t))
  rw [div_le_iff₀ (response_pos ht w)]
  refine (pilot_control B T P n ht (pilot_adequate B ht)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha.le) ht.le).trans ?_
  have hh := (div_le_iff₀' ht).mp (response_ge ht w)
  refine (le_mul_of_one_le_right (mul_nonneg he.le ht.le) hh).trans_eq ?_
  rw [extraScale]
  ring

open scoped Classical in
theorem conditional (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (ht : 0 < t) (w : Outcomes (initialShots B t)) (j : ℕ) :
    ((B.ρ + P.both n) / response t w)^j ≤
      (liftFactor T ι ^ j + envelope (pilot B T P n) w *
        extraScale T ι (pilot B T P n) (initialShots B t) ^ j) * t^(2*j) := by
  have hn := div_nonneg (add_nonneg B.rho_nonneg (P.both_nonneg n)) (response_pos ht w).le
  have ha := liftFactor_pos T ι
  have he := zero_lt_one.trans_le (extraScale_ge T ι (pilot B T P n) (initialShots B t))
  have hp := envelope_pos (pilot B T P n) w
  rw [pow_mul]
  rcases le_total (initialShots B t * (pilot B T P n).val / 4) (count w) with h | h
  · refine (pow_le_pow_left₀ hn (response_high B T P n ht w h) j).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ hn (response_all B T P n ht w) j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (pow_nonneg he.le _) (envelope_low w h)).trans
      (le_add_of_nonneg_left (by positivity))) (by positivity)


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
