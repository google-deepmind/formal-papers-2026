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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds on the smooth polynomial, both globally and outside the band
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

namespace Leak

open scoped Classical in
/-- `cap` is given by `4 * (⌊s⌋₊ + 1 : ℝ)^2`. -/
def cap (s : ℝ) := 4 * (⌊s⌋₊ + 1 : ℝ)^2

open scoped Classical in
theorem cap_pos (s : ℝ) : 0 < cap s := by unfold cap; positivity

open scoped Classical in
theorem inverse_bound (h : 0 < b) (hn : b ≤ |(n : ℝ)|) :
    |inverse n| ≤ 1/b :=
  (inverse_small h hn).trans (one_div_le_one_div_of_le h (by linarith))

open scoped Classical in
theorem partialSum_bound (hx : ∀ k < ⌊s⌋₊, |x| ^ k ≤ y) (hy : 0 ≤ y) :
    |partialSum ⌊s⌋₊ x| ≤ (⌊s⌋₊ + 1 : ℝ)^2 * y := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (⌊s⌋₊+1:ℝ)*y) ?_).trans ?_
  · intro k hk
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k+1:ℝ)),abs_pow]
    exact mul_le_mul (by gcongr; exact (mem_range.mp hk).le) (hx k (mem_range.mp hk))
      (by positivity) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

open scoped Classical in
theorem smooth_bound (h : 0 < b) (hn : b ≤ |(n : ℝ)|) (hy : 0 ≤ y)
    (hx : ∀ k < ⌊s⌋₊, |w * inverse n| ^ k ≤ y) :
    |smooth s n w| ≤ cap s / b^2 * y := by
  rw [smooth,abs_mul,abs_mul,abs_pow]
  refine (mul_le_mul (mul_le_mul (numerator_bound n w)
    (pow_le_pow_left₀ (abs_nonneg _) (inverse_bound h hn) 2) (by positivity) (by norm_num))
    (partialSum_bound hx hy) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold cap
  ring

open scoped Classical in
theorem smooth_high (hs : 0 < s) (h : 0 < b) (hn : b ≤ |(n : ℝ)|) (hw : b ≤ |w|) :
    |smooth s n w| ≤ cap s / b^2 * (profile s w / b^s) := by
  have hp := zero_le_one.trans (profile_one s w)
  refine smooth_bound h hn (by positivity) fun k hk => ?_
  have hl : (k:ℝ) ≤ s := (Nat.cast_le.mpr hk.le).trans (Nat.floor_le hs.le)
  rw [abs_mul]
  have hu : |w| * |inverse n| ≤ |w|/b := by
    simpa only [← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (inverse_bound h hn) (abs_nonneg w)
  refine (pow_le_pow_left₀ (by positivity) hu k).trans ?_
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le ((one_le_div h).mpr hw) hl).trans
    ?_
  rw [Real.div_rpow (abs_nonneg w) h.le]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

open scoped Classical in
theorem smooth_all (hs : 0 < s) (h : 1 ≤ b) (hn : b ≤ |(n : ℝ)|) (w : ℝ) :
    |smooth s n w| ≤ cap s / b^2 * profile s w := by
  have hb := zero_lt_one.trans_le h
  have hp := profile_one s w
  rcases le_total |w| b with hw | hw
  · refine smooth_bound hb hn (zero_le_one.trans hp) fun k _ => ?_
    exact (pow_le_one₀ (abs_nonneg _) ((normalized hb hn hw).trans (by norm_num))).trans hp
  have := cap_pos s
  exact (smooth_high hs hb hn hw).trans (mul_le_mul_of_nonneg_left
    (div_le_self (zero_le_one.trans hp) (Real.one_le_rpow h hs.le)) (by positivity))


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
