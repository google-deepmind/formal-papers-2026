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

public import Papers.quantum_learning_and_measurement.LearnBridgeScaledPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint sample law of all second-batch settings at one frequency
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
/-- Abbreviation for `Station ι → Fin m → Bool`. -/
abbrev Batch (ι : Type) (m : ℕ) := Station ι → Fin m → Bool

open scoped Classical in
/-- `batch` is given by `independent (fun z => iid (coin (T.event P n z)) m)`. -/
def batch (m : ℕ) : Law (Batch ι m) :=
  independent (fun z => iid (coin (T.event P n z)) m)

open scoped Classical in
/-- `empirical` is given by `frequency (w z)`. -/
def empirical (w : Batch ι m) (z : Station ι) := frequency (w z)

open scoped Classical in
/-- `parityError` is given by `parityValue (empirical w) a b odd - T.parity P n a b odd`. -/
def parityError (odd : Bool) (w : Batch ι m) :=
  parityValue (empirical w) a b odd - T.parity P n a b odd

open scoped Classical in
theorem event_four (hm : 0 < m) (z : Station ι) :
    (T.batch P n m).avg (fun w => |empirical w z - T.chances P n z|^4) ≤
      3 * fourth (T.chances P n z) m := by
  rw [batch]
  exact (independent_one (Y := fun _ : Station ι => Fin m → Bool)
      (fun q => iid (coin (T.event P n q)) m) z (fun w => |frequency w - T.chances P n
          z|^4)).trans_le
    (frequency_four (T.event P n z) hm)

open scoped Classical in
theorem parity_four (hm : 0 < m) (odd : Bool)
    (h : ∀ q, T.chances P n (a, b, odd, q) ≤ d) :
    (T.batch P n m).avg (fun w => ‖T.parityError P n a b odd w‖^4) ≤ 768 * fourth d m := by
  let F (q : Spoke) (w : Batch ι m) : ℂ :=
    (empirical w (a,b,odd,q) - T.chances P n (a,b,odd,q) : ℝ)
  refine (norm_average_four (T.batch P n m) (F := F) (c := 3*fourth d m) ?_ ?_).trans_eq ?_
  · intro w
    rw [parityError,← T.parity_exact,parityValue,parityValue,read_sub]
    simp only [F,Complex.norm_real,Real.norm_eq_abs]
    exact read_bound _
  · intro q
    simp only [F,Complex.norm_real,Real.norm_eq_abs]
    exact (T.event_four P n hm _).trans
      (mul_le_mul_of_nonneg_left (fourth_mono (T.event P n (a,b,odd,q)).property.1
        (h q) (Nat.cast_nonneg m)) (by norm_num))
  norm_num [Spoke]
  ring

open scoped Classical in
theorem odd_four (hm : 0 < m) :
    (T.batch P n m).avg (fun w => ‖T.parityError P n a b true w‖^4) ≤
      768 * fourth (T.band P n) m :=
  T.parity_four P n a b hm true (T.probability_rare P n a b)

open scoped Classical in
theorem weighted_four (hm : 0 < m) :
    (T.batch P n m).avg (fun w =>
      (‖T.parity P n a b true‖ * ‖T.parityError P n a b false w‖)^4) ≤
      768 * fourth (T.band P n) m := by
  simp only [mul_pow,Law.left]
  have hh := T.parity_four P n a b hm false (d := 1)
    (fun q => (T.event P n (a,b,false,q)).property.2)
  refine (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ ‖T.parity P n a b true‖^4)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (T.even_suppressed P n a b _) (by norm_num)


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
