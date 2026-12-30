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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkDemandTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Mean number of physical bit preparations spent on screening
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

variable {steps : Fin (m₀ + 1) → ℕ} {U : Feature ι}

variable {e : ℝ}

open scoped Classical in
/-- `sweepFactor` is given by `(width ι:ℝ) * (2 * (16 * keepFactor ι))`. -/
def sweepFactor (ι : Type) [Fintype ι] := (width ι:ℝ) * (2 * (16 * keepFactor ι))

open scoped Classical in
/-- `sweepFee` is given by `startup B t x r * (1 + ceiling x ^ 2 * fraction t v) + ceiling x ^ 2 *
surcharge t h`. -/
def sweepFee (B : BinaryDevice) (t x h v : ℝ) (r : ℕ) :=
  startup B t x r * (1 + ceiling x ^ 2 * fraction t v) + ceiling x ^ 2 * surcharge t h

open scoped Classical in
theorem sweepFee_nonneg (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (r : ℕ) : 0 ≤ sweepFee B t x h v r := by
  have := startup_pos B ht hx r
  have := fraction_nonneg ht hv
  have := surcharge_nonneg ht hh
  unfold sweepFee
  positivity

open scoped Classical in
theorem sweepFactor_pos (ι : Type) [Fintype ι] [Nonempty ι] : 0 < sweepFactor ι := by
  have := zero_lt_one.trans_le (keepFactor_one ι)
  have := width_pos ι
  unfold sweepFactor
  positivity

open scoped Classical in
theorem sweep_mean [Nonempty ι] (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hl : Ladder x r m₀) :
    (screen B T P n steps).avg (fun w => B.κ * (sweepCost B T u U w:ℝ)) ≤
      sweepFactor ι * sweepFee B t x h v r := by
  have hk := keepFactor_one ι
  have hu := zero_lt_one.trans_le hk
  have hh := (hc 0).1.baseline
  have hf' := fraction_nonneg hf.low hf.trueNonneg
  have hs := startup_pos B hf.low hl.large.le r
  have hh' := surcharge_nonneg hf.low hh
  rw [sweep_expected,sweepFactor,sweepFee,mul_assoc (width ι:ℝ)]
  refine mul_le_mul_of_nonneg_left ((sweep_load T hc hf hl).trans ?_) (Nat.cast_nonneg _)
  rw [mul_assoc (2:ℝ) (16*_),mul_add (16*keepFactor ι)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
  · rw [mul_left_comm (16*keepFactor ι) (startup _ _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    linarith [show 0 ≤ keepFactor ι * ceiling x ^ 2 * fraction t v by positivity]
  exact le_mul_of_one_le_left (by positivity) (by linarith)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
