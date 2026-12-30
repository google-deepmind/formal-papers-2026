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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkAdjustmentCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The uniform price in the original detector parameters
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

open Lines.Visible (darkPrice fixedBonus overhead overhead_nonneg)

open scoped Classical in
/-- `markup` is given by `scanMarkup s A + fixedMarkup s A`. -/
def markup (s A : ℝ) := scanMarkup s A + fixedMarkup s A

open scoped Classical in
theorem markup_pos (hs : 0 < s) (hA : 1 ≤ A) : 0 < markup s A :=
  add_pos (scanMarkup_pos hs hA) (fixedMarkup_pos hs hA)

open scoped Classical in
theorem bonus_pos (r : ℕ) (hs : 0 < s) (hε : 0 < ε) (he : ε ≤ 1) :
    0 ≤ fixedBonus s (extent s ε) r := by
  unfold fixedBonus
  split
  · exact Real.log_nonneg (Lines.extent_one hs hε he)
  exact le_rfl

open scoped Classical in
theorem price_one (B : BinaryDevice) (r : ℕ) (hs : 0 < s)
    (hε : 0 < ε) (he : ε ≤ 1) : 1 ≤ darkPrice s ε B.ρ r := by
  have hh := Lines.extent_one hs hε he
  have hw := zero_lt_one.trans_le hh
  have hx := overhead_nonneg B.rho_nonneg hε.le hh r
  rw [darkPrice]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact (one_le_div (by positivity)).mpr ((pow_le_one₀ hε.le he).trans
    (le_add_of_nonneg_right (bonus_pos r hs hε he)))

open scoped Classical in
theorem adjusted (B : BinaryDevice) (r : ℕ) (hd : Cover s δ J)
    (hA : 1 ≤ A) (he : ε = A * δ) (he' : ε ≤ 1) :
    gross B s δ J r ≤ markup s A * darkPrice s ε B.ρ (r+1) := by
  have hs := hd.positive
  have hε : 0 < ε := by rw [he]; exact mul_pos (zero_lt_one.trans_le hA) hd.accuracy
  have hh := Lines.extent_one hs hε he'
  have hw := zero_lt_one.trans_le hh
  have hx := overhead_nonneg B.rho_nonneg hε.le hh (r+1)
  have hy := bonus_pos (r+1) hs hε he'
  have hk := scanMarkup_pos hs hA
  have hl := fixedMarkup_pos hs hA
  rw [gross,basicFee,add_assoc,markup,add_mul,darkPrice]
  refine add_le_add ((adjusted_scan B r hd hA he he').trans ?_)
    ((adjusted_fixed r hd hA he he').trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hk.le
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hl.le


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
