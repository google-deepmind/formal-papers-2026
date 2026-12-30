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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportAdaptive
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkIssue
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkPrices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected pilot and follow-up preparation counts before summing bands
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
/-- `adaptiveIssue` is given by `⟨initialShots B t,responseShots B t⟩`. -/
def adaptiveIssue (B : BinaryDevice) (t : ℝ) : Issue :=
  ⟨initialShots B t,responseShots B t⟩

open scoped Classical in
theorem pilot_fee (B : BinaryDevice) (ht : 0 < t) (ht' : t ≤ 1) :
    initialShots B t * B.κ ≤ 4/t :=
  (taps_le B (initial_ge ht ht')).trans ((mul_le_mul_of_nonneg_left
    (initial_le ht ht') zero_le_two).trans_eq (by ring))

open scoped Classical in
theorem response_fee (B : BinaryDevice) (ht : 0 < t) (ht' : t ≤ 1) (w : Outcomes k) :
    responseShots B t w * B.κ ≤ 4/t * (1 + count w) := by
  have hm := (one_le_div ht).mpr ht'
  have hn := count_nonneg w
  have hh : 1 ≤ response t w := hm.trans (response_ge ht w)
  refine (taps_le B hh).trans ?_
  rw [response,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (initial_le ht ht') zero_le_two).trans_eq (by ring)) (by positivity)

variable [Nonempty ι]

open scoped Classical in
theorem expected_responses (B : BinaryDevice) (T : Tuning M G)
    (P : Spectrum ι M) (n : ℤ) (ht : 0 < t) (ht' : t ≤ 1) :
    (iid (coin (pilot B T P n)) (initialShots B t)).avg
      (fun w => responseShots B t w * B.κ) ≤
      4/t * (1 + 4/t * (Dark.level T * Project.intensity B P n)) := by
  have hn := P.both_nonneg n
  have hρ := B.rho_nonneg
  refine (Law.mono _ (fun w => response_fee B ht ht' w)).trans ?_
  rw [Law.left,Law.add,Law.const,count_mean]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pilot_upper B T P n)
    (Nat.cast_nonneg (initialShots B t))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul (pilot_fee B ht ht') ?_ (by positivity) (by positivity)
  rw [Dark.level,Project.intensity]
  linarith [mul_nonneg (sq_nonneg T.amp) hρ]

open scoped Classical in
/-- `feeFactor` is given by `4 + width ι * (4 + 16 * Dark.level T)`. -/
def feeFactor (T : Tuning M G) (ι : Type) [Fintype ι] :=
  4 + width ι * (4 + 16 * Dark.level T)

open scoped Classical in
theorem feeFactor_nn (T : Tuning M G) (ι : Type) [Fintype ι] :
    0 ≤ feeFactor T ι := by
  have := level_pos T
  unfold feeFactor
  positivity

open scoped Classical in
theorem expected_fee (B : BinaryDevice) (T : Tuning M G)
    (P : Spectrum ι M) (n : ℤ) (ht : 0 < t) (ht' : t ≤ 1) :
    (twoBatch B T P n t).avg
      (fun w => ((adaptiveIssue B t).price (ι := ι) w:ℝ) * B.κ) ≤
      feeFactor T ι * (1/t + Project.intensity B P n / t^2) := by
  rw [twoBatch,joint_avg]
  simp only [adaptiveIssue,Issue.price,Nat.cast_add,Nat.cast_mul,Law.const,
    add_mul,mul_assoc,Law.add,Law.left]
  refine (add_le_add (pilot_fee B ht ht')
    (mul_le_mul_of_nonneg_left (expected_responses B T P n ht ht') (Nat.cast_nonneg _))).trans ?_
  have hv := Project.intensity_nn B P n
  have hA := level_pos T
  have hd := Nat.cast_nonneg (α := ℝ) (width ι)
  have hw := mul_nonneg hd hv
  unfold feeFactor
  field_simp
  linarith [mul_nonneg hd (mul_nonneg hA.le ht.le)]


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
