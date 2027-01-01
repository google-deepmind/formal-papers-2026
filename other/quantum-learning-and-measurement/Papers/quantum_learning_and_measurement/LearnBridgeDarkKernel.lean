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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The square-denominator Taylor polynomial for the translated taper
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
/-- `partialSum` is given by `∑ k ∈ range l, (k+1 : ℝ) * x^k`. -/
def partialSum (l : ℕ) (x : ℝ) := ∑ k ∈ range l, (k+1 : ℝ) * x^k

open scoped Classical in
theorem remainder (l : ℕ) (x : ℝ) :
    (1-x)^2 * partialSum l x = 1 - (1+l*(1-x))*x^l := by
  induction l with
  | zero => simp [partialSum]
  | succ l ih =>
    rw [partialSum,sum_range_succ,mul_add,← partialSum,ih,pow_succ]
    push_cast
    ring

open scoped Classical in
/-- `inverse` is given by `1/(Real.pi*n)`. -/
def inverse (n : ℤ) := 1/(Real.pi*n)

open scoped Classical in
/-- `numerator` is given by `2 * (1-(-1:ℝ)^n * Real.cos w)`. -/
def numerator (n : ℤ) (w : ℝ) := 2 * (1-(-1:ℝ)^n * Real.cos w)

open scoped Classical in
/-- `smooth` is given by `numerator n w * (inverse n)^2 * partialSum ⌊s⌋₊ (w*inverse n)`. -/
def smooth (s : ℝ) (n : ℤ) (w : ℝ) :=
  numerator n w * (inverse n)^2 * partialSum ⌊s⌋₊ (w*inverse n)

open scoped Classical in
theorem numerator_bound (n : ℤ) (w : ℝ) : |numerator n w| ≤ 4 := by
  rw [numerator,← Real.cos_sub_int_mul_pi]
  exact abs_le.mpr (by constructor <;> linarith [Real.cos_le_one (w - n*Real.pi),
    Real.neg_one_le_cos (w - n*Real.pi)])

open scoped Classical in
theorem weight_eq (hw : w - Real.pi * n ≠ 0) :
    weight n w = numerator n w / (w-Real.pi*n)^2 := by
  unfold weight numerator
  rw [taper_formula hw,← Real.cos_sub_int_mul_pi,mul_comm (n:ℝ)]

open scoped Classical in
theorem inverse_small (h : 0 < b) (hn : b ≤ |(n : ℝ)|) :
    |inverse n| ≤ 1/(2*b) := by
  rw [inverse,abs_div,abs_one,abs_mul,abs_of_pos Real.pi_pos]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul
    (by linarith [Real.pi_gt_three]) hn h.le Real.pi_pos.le)

open scoped Classical in
theorem normalized (h : 0 < b) (hn : b ≤ |(n : ℝ)|) (hw : |w| ≤ b) :
    |w*inverse n| ≤ 1/2 := by
  rw [abs_mul]
  refine (mul_le_mul hw (inverse_small h hn) (abs_nonneg _) h.le).trans_eq ?_
  field_simp

open scoped Classical in
theorem low_denominator (h : 0 < b) (hn : b ≤ |(n : ℝ)|) (hw : |w| ≤ b) :
    weight n w * (1-w*inverse n)^2 = numerator n w * (inverse n)^2 := by
  have hn' := abs_pos.mp (h.trans_le hn)
  have hu : w-Real.pi*n ≠ 0 := by
    intro he
    have ht := normalized h hn hw
    rw [sub_eq_zero.mp he,inverse,mul_one_div,div_self (by positivity : Real.pi*n ≠ 0),
        abs_one] at ht
    norm_num at ht
  rw [weight_eq hu,inverse]
  have := Real.pi_pos
  field_simp
  ring


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
