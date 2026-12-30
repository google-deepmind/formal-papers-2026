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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportExpected
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-batch reporting with an inverse-square leakage allowance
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
/-- `planned` is given by `⌈1/t + (B.ρ + Project.height s ℓ)/t^2 + (1/dyad ℓ s)/δ^2⌉₊`. -/
def planned (B : BinaryDevice) (s t δ : ℝ) (ℓ : ℕ) : ℝ :=
  ⌈1/t + (B.ρ + Project.height s ℓ)/t^2 + (1/dyad ℓ s)/δ^2⌉₊

open scoped Classical in
/-- `fixedIssue` is given by `Issue.fixed (Original.repetitions B (planned B s t δ ℓ))`. -/
def fixedIssue (B : BinaryDevice) (s t δ : ℝ) (ℓ : ℕ) :=
  Issue.fixed (Original.repetitions B (planned B s t δ ℓ))

open scoped Classical in
theorem planned_pos (B : BinaryDevice) (s : ℝ) (ht : 0 < t) (δ : ℝ) (ℓ : ℕ) :
    0 < planned B s t δ ℓ := by
  have := dyad_pos ℓ s
  have := B.rho_nonneg
  have := Project.height_nn s ℓ
  exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)

open scoped Classical in
theorem planned_enough (B : BinaryDevice) (s : ℝ) (ht : 0 < t) (δ : ℝ) (ℓ : ℕ) :
    Project.Enough B s t (planned B s t δ ℓ) ℓ ∧
      (1/dyad ℓ s)/δ^2 ≤ planned B s t δ ℓ := by
  have := dyad_pos ℓ s
  have := B.rho_nonneg
  have := Project.height_nn s ℓ
  have he : 1/t + (B.ρ + Project.height s ℓ)/t^2 + (1/dyad ℓ s)/δ^2 ≤
      planned B s t δ ℓ := Nat.le_ceil _
  have hh := (le_add_of_nonneg_right (by positivity)).trans he
  exact ⟨⟨planned_pos B s ht δ ℓ,(le_add_of_nonneg_right (by positivity)).trans hh,
    (le_add_of_nonneg_left (by positivity)).trans hh⟩,
    (le_add_of_nonneg_left (by positivity)).trans he⟩

open scoped Classical in
theorem planned_fee (B : BinaryDevice) (s : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (δ : ℝ) (ℓ : ℕ) :
    Original.repetitions B (planned B s t δ ℓ) * B.κ ≤
      4 * (1/t + (B.ρ + Project.height s ℓ)/t^2 + (1/dyad ℓ s)/δ^2) := by
  have := dyad_pos ℓ s
  have := B.rho_nonneg
  have := Project.height_nn s ℓ
  have hh : 1 ≤ 1/t + (B.ρ + Project.height s ℓ)/t^2 + (1/dyad ℓ s)/δ^2 :=
    ((one_le_div ht).mpr ht').trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  refine (taps_le B (hh.trans (Nat.le_ceil _))).trans ?_
  have hx := Nat.ceil_lt_add_one (zero_le_one.trans hh)
  linarith

open scoped Classical in
/-- `reserveCost` is given by `1 + 8*M`. -/
def reserveCost (M : ℝ) := 1 + 8*M

open scoped Classical in
theorem reserveCost_nn (hm : 0 ≤ M) : 0 ≤ reserveCost M := by unfold reserveCost; positivity

open scoped Classical in
theorem fixed_haze (hm : 0 ≤ M) (s : ℝ) (ℓ : ℕ) :
    haze M ℓ ≤ 8*M * (Project.height s ℓ + (1/size ℓ) / dyad ℓ s) := by
  have hb := size_pos ℓ
  have ht := dyad_pos ℓ s
  unfold haze Project.height
  rw [div_eq_mul_one_div (8*M)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · exact le_add_of_nonneg_right (by positivity)
  rename_i h
  rw [zero_add]
  have he := dyad_exp ℓ (not_lt.mp h)
  rw [dyad_one] at he
  field_simp
  exact he


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
