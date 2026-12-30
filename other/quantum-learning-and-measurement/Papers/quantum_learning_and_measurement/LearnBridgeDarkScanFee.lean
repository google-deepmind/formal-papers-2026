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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSurchargeFee

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Aggregate screening fee over all bands and all active settings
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
/-- `watchFee` in aggregate screening fee over all bands and all active settings. -/
def watchFee (B : BinaryDevice) (P : Spectrum ι M) (s δ : ℝ) (K J r : ℕ) (n : ℤ) :=
  let ℓ := Bands.level n
  if Active s K ℓ then
    sweepFactor ι * sweepFee B (pitch s δ J ℓ) (2*size J)
      (allowance ι M s ℓ) (residual P s n) r
  else 0

open scoped Classical in
/-- `watchFactor` is given by `sweepFactor ι * (2*scanFactor ι M s + surchargeFactor ι M s)`. -/
def watchFactor (ι : Type) [Fintype ι] (M s : ℝ) :=
  sweepFactor ι * (2*scanFactor ι M s + surchargeFactor ι M s)

variable [Nonempty ι]

open scoped Classical in
theorem watchFee_nonneg (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ) (hδ : 0 < δ)
    (K J r : ℕ) (n : ℤ) : 0 ≤ watchFee B P s δ K J r n := by
  unfold watchFee
  dsimp only
  split
  · exact mul_nonneg (sweepFactor_pos ι).le (sweepFee_nonneg _ (pitch_pos s hδ J _)
      (search_size J).le (allowance_nonneg ι P.nonneg s _) (residual_nonneg _ _ _) _)
  exact le_rfl

open scoped Classical in
theorem watchFactor_pos (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M)
    (hs : 0 < s) : 0 < watchFactor ι M s :=
  mul_pos (sweepFactor_pos ι) (add_pos_of_pos_of_nonneg
    (mul_pos zero_lt_two (scanFactor_pos ι hm hs)) (surchargeFactor_nonneg ι hm s))

open scoped Classical in
theorem watch_band (B : BinaryDevice) (r : ℕ) (hp : Moment P s) (hd : Layout s δ K J)
    (hl : ℓ ≤ J) :
    ∑ n ∈ shell ℓ, watchFee B P s δ K J r n ≤
      watchFactor ι M s * tariff B s δ K J r ℓ := by
  have hδ := hd.frame.accuracy
  have hs := hd.frame.positive
  by_cases ha : Active s K ℓ
  swap
  · rw [sum_eq_zero (fun n hn => by simp [watchFee,shell_level hn,ha])]
    exact mul_nonneg (watchFactor_pos _ P.nonneg hs).le (tariff_pos B _ hδ _ _ _ _).le
  have hh (n : ℤ) (hn : n ∈ shell ℓ) : watchFee B P s δ K J r n =
      sweepFactor ι * sweepFee B (pitch s δ J ℓ) (2*size J)
        (allowance ι M s ℓ) (residual P s n) r := by simp [watchFee,shell_level hn,ha]
  rw [sum_congr rfl hh,← mul_sum,watchFactor,mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sweepFactor_pos ι).le
  simp only [sweepFee,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_left_comm _ ((shell ℓ).card:ℝ)]
  refine add_le_add ?_ (surcharge_sum ι B r P.nonneg hd ha hl)
  exact (startup_count B r hp hd.frame ha hl).trans (mul_le_mul_of_nonneg_left
    (tariff_parts B s hδ K J r ℓ).1 (mul_pos zero_lt_two (scanFactor_pos _ P.nonneg hs)).le)

open scoped Classical in
theorem watch_total (B : BinaryDevice) (r : ℕ) (hp : Moment P s) (hd : Layout s δ K J) :
    ∑ n ∈ frame J, watchFee B P s δ K J r n ≤
      watchFactor ι M s * (basicFee B δ J r * shareSum s) := by
  rw [frame_sum]
  refine (sum_le_sum fun ℓ hl => watch_band B r hp hd
    (Nat.le_of_lt_succ (mem_range.mp hl))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (tariff_sum B hd.frame.positive hd.frame.accuracy _ _ _)
    (watchFactor_pos _ P.nonneg hd.frame.positive).le


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
