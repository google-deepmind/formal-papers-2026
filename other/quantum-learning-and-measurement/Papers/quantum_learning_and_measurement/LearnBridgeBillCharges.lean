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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateStages

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A shared preparation envelope for projection, pilots and reporting
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

open scoped Classical in
/-- `tariff` is given by `(1/t + B.ρ/t^2) + (Project.height s ℓ + P.both n)/t^2 + extra s δ N ℓ`.
-/
def tariff (B : BinaryDevice) (P : Spectrum ι M) (s t δ : ℝ) (N ℓ : ℕ) (n : ℤ) :=
  (1/t + B.ρ/t^2) + (Project.height s ℓ + P.both n)/t^2 + extra s δ N ℓ

open scoped Classical in
theorem tariff_nn (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ)
    (ht : 0 < t) (δ : ℝ) (N ℓ : ℕ) (n : ℤ) :
    0 ≤ tariff B P s t δ N ℓ n := by
  have := B.rho_nonneg
  have := P.both_nonneg n
  have := Project.height_nn s ℓ
  have := extra_nonneg s δ N ℓ
  unfold tariff
  positivity

open scoped Classical in
theorem batch_charge (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (δ : ℝ) (N ℓ : ℕ) (n : ℤ) :
    Project.trials B s t ℓ * B.κ ≤ 4 * tariff B P s t δ N ℓ n := by
  by_cases hs : 1 < s
  · have hu := Project.sufficient B ht hs ℓ
    have hh := taps_le B (((one_le_div ht).mpr ht').trans hu.inv)
    have hf := P.both_nonneg n
    have hv := extra_nonneg s δ N ℓ
    have he : 1 ≤ 1/t + (B.ρ + Project.height s ℓ)/t^2 :=
      ((one_le_div ht).mpr ht').trans (le_add_of_nonneg_right
        (div_nonneg (add_nonneg B.rho_nonneg (Project.height_nn s ℓ)) (sq_nonneg _)))
    refine hh.trans ?_
    have hm := Project.batch_le B ht s ℓ
    unfold tariff
    rw [add_div] at he hm ⊢
    linarith [div_nonneg hf (sq_nonneg t)]
  rw [Project.no_trials B (not_lt.mp hs),Nat.cast_zero,zero_mul]
  exact mul_nonneg (by norm_num) (tariff_nn _ _ _ ht _ _ _ _)

open scoped Classical in
theorem fixed_charge (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (δ : ℝ) (ℓ : ℕ) (n : ℤ) :
    Original.repetitions B (Reporting.planned B s t δ ℓ) * B.κ ≤
      4 * tariff B P s t δ 0 ℓ n := by
  refine (Reporting.planned_fee B s ht ht' δ ℓ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have he : extra s δ 0 ℓ = 1/dyad ℓ s /δ^2 := by simp [extra]
  rw [tariff,he,add_div B.ρ,add_div (Project.height s ℓ)]
  linarith [div_nonneg (P.both_nonneg n) (sq_nonneg t)]

open scoped Classical in
theorem variable_charge (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ)
    (t δ : ℝ) (N ℓ : ℕ) (n : ℤ) :
    1/t + Project.intensity B P n / t^2 ≤ tariff B P s t δ N ℓ n := by
  rw [tariff,Project.intensity,add_div,add_div (Project.height s ℓ)]
  linarith [extra_nonneg s δ N ℓ,div_nonneg (Project.height_nn s ℓ) (sq_nonneg t)]


end Billing
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
