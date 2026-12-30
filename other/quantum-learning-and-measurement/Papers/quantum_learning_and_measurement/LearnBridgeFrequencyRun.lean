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

public import Papers.quantum_learning_and_measurement.LearnBridgePilotFourth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-batch record and exact preparation count at a single frequency
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout

variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}
variable [Nonempty ι] {A : ℝ}

open scoped Classical in
instance batchFinite (ι : Type) [Fintype ι] (m : ℕ) : Fintype (Batch ι m) := by
  unfold Batch
  infer_instance

open scoped Classical in
/-- Abbreviation for `Σ w : Outcomes k, Batch ι (repeats A w)`. -/
abbrev Record (ι : Type) (k : ℕ) (A : ℝ) :=
  Σ w : Outcomes k, Batch ι (repeats A w)

open scoped Classical in
/-- `run` is given by `joint (iid (coin (T.rate P n)) k) (fun w => T.batch P n (repeats A w))`. -/
def run (k : ℕ) (A : ℝ) : Law (Record ι k A) :=
  joint (iid (coin (T.rate P n)) k) (fun w => T.batch P n (repeats A w))

open scoped Classical in
/-- `tickets` is given by `k + Fintype.card (Station ι) * repeats A w`. -/
def tickets (ι : Type) [Fintype ι] (A : ℝ) (w : Outcomes k) :=
  k + Fintype.card (Station ι) * repeats A w

open scoped Classical in
/-- `cost` is given by `tickets ι A w.1`. -/
def cost (w : Record ι k A) := tickets ι A w.1

open scoped Classical in
/-- `report` is given by `T.estimate (empirical w.2)`. -/
def report (w : Record ι k A) := T.estimate (empirical w.2)

open scoped Classical in
/-- `loss` is given by `T.error P n w.2`. -/
def loss (w : Record ι k A) := T.error P n w.2

omit [Nonempty ι] in
open scoped Classical in
theorem loss_nonneg (w : Record ι k A) : 0 ≤ T.loss P n w :=
  T.error_nonneg P n w.2

omit [Nonempty ι] in
open scoped Classical in
theorem report_loss (w : Record ι k A) :
    T.loss P n w = ∑ i, ∑ j, ‖T.report w i j - P.mode i j n‖^4 := rfl

open scoped Classical in
theorem run_mean_cost (hk : 0 < k) (hA : 0 ≤ A) :
    (T.run P n k A).avg (fun w => (cost w : ℝ)) ≤
      k * (1 + Fintype.card (Station ι) * (2 + A * (T.amp^2 * P.both n))) := by
  rw [run,joint_avg]
  simp only [cost,tickets,Nat.cast_add,Nat.cast_mul,Law.const,Law.add,Law.left]
  have h := (repeats_mean (T.rate P n) hA hk).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.rate_upper P n) hA)) (Nat.cast_nonneg _))
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (Fintype.card (Station ι))))).trans_eq (by ring)

open scoped Classical in
/-- `varianceFactor` is given by `T.errorFactor ι * penalty (T.sensitivity ι)`. -/
def varianceFactor (ι : Type) [Fintype ι] :=
  T.errorFactor ι * penalty (T.sensitivity ι)

open scoped Classical in
theorem varianceFactor_nonneg (ι : Type) [Fintype ι] [Nonempty ι] :
    0 ≤ T.varianceFactor ι :=
  mul_nonneg (T.errorFactor_nonneg _) (penalty_pos (T.sensitivity_pos _)).le

open scoped Classical in
theorem run_mean_loss (hk : 0 < k) (hA : 0 < A) :
    (T.run P n k A).avg (T.loss P n) ≤
      T.varianceFactor ι * (1/(A*k^2) + 1/(k:ℝ)^3) * P.both n := by
  rw [run,joint_avg]
  refine ((iid (coin (T.rate P n)) k).mono
    (fun w => T.expected_error P n (repeats_pos hk A w))).trans ?_
  rw [Law.left,varianceFactor]
  exact (mul_le_mul_of_nonneg_left
    (expected_fourth hk hA (T.sensitivity_pos ι) (P.both_nonneg n) (T.rate_lower P n))
    (T.errorFactor_nonneg _)).trans_eq (by ring)


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
