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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSteps

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rounded physical counts and the zero-background convention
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

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open scoped Classical in
/-- `taps` is given by `⌈x/B.κ⌉₊`. -/
def taps (B : BinaryDevice) (x : ℝ) := ⌈x/B.κ⌉₊

open scoped Classical in
theorem taps_ge (B : BinaryDevice) (x : ℝ) : x ≤ taps B x * B.κ :=
  (div_le_iff₀ B.contrast).mp (Nat.le_ceil _)

open scoped Classical in
theorem taps_le (B : BinaryDevice) (hx : 1 ≤ x) : taps B x * B.κ ≤ 2*x := by
  have hκ := B.contrast
  have he := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hx) hκ.le)
  have hh := mul_le_mul_of_nonneg_right he.le hκ.le
  rw [add_mul,div_mul_cancel₀ _ hκ.ne'] at hh
  unfold taps
  linarith [B.valid]

open scoped Classical in
/-- `fog` is given by `1 / rateLog t ρ`. -/
def fog (t ρ : ℝ) := 1 / rateLog t ρ

open scoped Classical in
theorem fog_zero (t : ℝ) : fog t 0 = 0 := by simp [fog,rateLog]

open scoped Classical in
theorem fog_nonneg (ht : 0 < t) (hρ : 0 ≤ q) : 0 ≤ fog t q :=
  one_div_nonneg.mpr (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ht.le hρ)))

open scoped Classical in
theorem fog_ge (ht : 0 < t) (hρ : 0 ≤ q) : q/t ≤ fog t q := by
  rcases hρ.eq_or_lt with hρ | hρ
  · rw [← hρ,fog_zero,zero_div]
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+t/q)
  rw [add_sub_cancel_left] at he
  refine le_trans (b := 1/(t/q)) ?_ (one_div_le_one_div_of_le (rateLog_pos ht hρ) he)
  rw [one_div,inv_div]

open scoped Classical in
/-- `surcharge` is given by `if h = 0 then 0 else (t+h)/t^2`. -/
def surcharge (t h : ℝ) := if h = 0 then 0 else (t+h)/t^2

open scoped Classical in
theorem surcharge_nonneg (ht : 0 < t) (hh : 0 ≤ h) : 0 ≤ surcharge t h := by
  unfold surcharge
  split <;> positivity

open scoped Classical in
/-- `request` is given by `D/t + R*(fog t B.ρ / t + surcharge t h)`. -/
def request (B : BinaryDevice) (t h R D : ℝ) :=
  D/t + R*(fog t B.ρ / t + surcharge t h)

open scoped Classical in
theorem request_ge (B : BinaryDevice) (ht : 0 < t) (hh : 0 ≤ h) (hD : 1 ≤ D)
    (hR : D ≤ R) : 1/t ≤ request B t h R D := by
  have := fog_nonneg ht B.rho_nonneg
  have := surcharge_nonneg ht hh
  have := zero_lt_one.trans_le (hD.trans hR)
  exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right hD ht.le) (by positivity)

open scoped Classical in
theorem request_one (B : BinaryDevice) (ht : 0 < t) (ht' : t ≤ 1) (hh : 0 ≤ h)
    (hD : 1 ≤ D) (hR : D ≤ R) : 1 ≤ request B t h R D :=
  ((one_le_div ht).mpr ht').trans (request_ge B ht hh hD hR)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
