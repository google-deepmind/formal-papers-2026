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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjTotal
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkAdaptive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact pilot and response sizes in effective preparation units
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

open scoped Classical in
/-- `initial` is given by `(⌈1/t⌉₊ : ℝ)`. -/
def initial (t : ℝ) := (⌈1/t⌉₊ : ℝ)
open scoped Classical in
/-- `initialShots` is given by `Original.repetitions B (initial t)`. -/
def initialShots (B : BinaryDevice) (t : ℝ) := Original.repetitions B (initial t)

open scoped Classical in
theorem initial_bound (t : ℝ) : 1/t ≤ initial t := Nat.le_ceil _

open scoped Classical in
theorem initial_ge (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ initial t :=
  ((one_le_div ht).mpr ht').trans (initial_bound t)

open scoped Classical in
theorem initial_le (ht : 0 < t) (ht' : t ≤ 1) : initial t ≤ 2/t := by
  have hu : initial t < 1/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [show 2/t = 1/t + 1/t by ring]
  linarith [(one_le_div ht).mpr ht']

open scoped Classical in
theorem pilot_adequate (B : BinaryDevice) (ht : 0 < t) :
    1 ≤ initialShots B t * B.κ * t :=
  (div_le_iff₀ ht).mp ((initial_bound t).trans (Original.effective B _))

open scoped Classical in
/-- `response` is given by `initial t * (1+count w)`. -/
def response (t : ℝ) (w : Outcomes k) := initial t * (1+count w)
open scoped Classical in
/-- `responseShots` is given by `Original.repetitions B (response t w)`. -/
def responseShots (B : BinaryDevice) (t : ℝ) (w : Outcomes k) :=
  Original.repetitions B (response t w)

open scoped Classical in
theorem response_ge (ht : 0 < t) (w : Outcomes k) :
    1/t ≤ response t w := by
  have he := initial_bound t
  have hp := (by positivity : 0 < 1/t).trans_le he
  exact he.trans (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (count_nonneg _)))

open scoped Classical in
theorem response_pos (ht : 0 < t) (w : Outcomes k) :
    0 < response t w := lt_of_lt_of_le (by positivity) (response_ge ht _)

open scoped Classical in
theorem response_inverse (ht : 0 < t) (w : Outcomes k) :
    1/response t w ≤ t :=
  (div_le_iff₀ (response_pos ht w)).mpr ((div_le_iff₀' ht).mp (response_ge ht _))

open scoped Classical in
theorem count_le (ht : 0 < t) (w : Outcomes k) :
    count w ≤ t * response t w := by
  have h := (div_le_iff₀' ht).mp (initial_bound t)
  rw [response,← mul_assoc]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (count_nonneg w)) h)

open scoped Classical in
/-- Abbreviation for `Σ w : Outcomes (initialShots B t), Data ι (responseShots B t w)`. -/
abbrev Record (B : BinaryDevice) (ι : Type) (t : ℝ) :=
  Σ w : Outcomes (initialShots B t), Data ι (responseShots B t w)

variable [Nonempty ι]

open scoped Classical in
/-- `twoBatch` is given by `joint (iid (coin (pilot B T P n)) (initialShots B t)) fun w => observe
B T P n (responseShots B t w)`. -/
def twoBatch (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (t : ℝ) : Law (Record B ι t) :=
  joint (iid (coin (pilot B T P n)) (initialShots B t))
    fun w => observe B T P n (responseShots B t w)

open scoped Classical in
/-- `estimate` is given by `Original.read B T r.2`. -/
def estimate (T : Tuning M G) (r : Record B ι t) := Original.read B T r.2


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
