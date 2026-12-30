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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkExpansion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The denominator remainder gains an extra reciprocal band width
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
theorem local_remainder (h : 0 < b) (hn : b ≤ |(n : ℝ)|) (hw : |w| ≤ b) :
    weight n w - smooth s n w =
      weight n w * ((1+(⌊s⌋₊:ℝ)*(1-w*inverse n))*(w*inverse n)^⌊s⌋₊) := by
  rw [smooth,← low_denominator h hn hw,mul_assoc (weight _ _),remainder]
  ring

open scoped Classical in
theorem floor_weight (hs : 0 < s) (w : ℝ) : |w|^⌊s⌋₊ ≤ profile s w := by
  rcases le_total |w| 1 with hw | hw
  · exact (pow_le_one₀ (abs_nonneg w) hw).trans (profile_one _ _)
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le hw (Nat.floor_le hs.le)).trans
    (le_add_of_nonneg_left zero_le_one)

open scoped Classical in
theorem floor_ratio (hs : 0 < s) (h : 1 ≤ b) (hn : b ≤ |(n : ℝ)|) (w : ℝ) :
    |w*inverse n|^⌊s⌋₊ ≤ profile s w * (b/b^s) := by
  have hb := zero_lt_one.trans_le h
  rw [abs_mul,mul_pow]
  refine mul_le_mul (floor_weight hs w) ?_ (by positivity) (zero_le_one.trans (profile_one _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) (inverse_bound hb hn) _).trans ?_
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh := Real.rpow_le_rpow_of_exponent_le h (Nat.lt_floor_add_one s).le
  rwa [Real.rpow_add_one hb.ne',Real.rpow_natCast,mul_comm] at hh

open scoped Classical in
theorem scalar_remainder (s : ℝ) (hx : |x| ≤ 1 / 2) :
    4 * |1+(⌊s⌋₊:ℝ)*(1-x)| ≤ cap s := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have : 0 ≤ 1-x := by linarith
  rw [abs_of_nonneg (by positivity :
    0 ≤ 1+(⌊s⌋₊:ℝ)*(1-x)),cap]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg ⌊s⌋₊)]

open scoped Classical in
theorem low_error (hs : 0 < s) (hℓ : ℓ ≠ 0) (hn : n ∈ shell ℓ)
    (hw : |w| ≤ size ℓ) :
    |weight n w - smooth s n w| ≤ cap s / size ℓ * profile s w / dyad ℓ s := by
  have hf := shell_frequency hℓ hn
  have hb := size_pos ℓ
  have hc := cap_pos s
  have hn' := scalar_remainder s (normalized hb hf hw)
  rw [local_remainder hb hf hw,← mul_assoc,abs_mul,abs_mul,abs_of_nonneg (weight_pos _ _),abs_pow]
  have h : weight n w * |1+(⌊s⌋₊:ℝ)*(1-w*inverse n)| ≤ cap s / (size ℓ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have ht := (le_div_iff₀ (by positivity : 0 < size ℓ ^ 2)).mp (low_weight hℓ hn hw)
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (1+(⌊s⌋₊:ℝ)*(1-w*inverse n)))]
  refine (mul_le_mul h (floor_ratio hs (size_one ℓ) hf w) (by positivity) (by positivity)).trans_eq
      ?_
  unfold dyad
  field_simp


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
