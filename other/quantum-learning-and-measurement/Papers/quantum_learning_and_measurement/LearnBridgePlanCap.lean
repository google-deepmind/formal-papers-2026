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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanGlobal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two Markov bounds for the uncapped plan
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

variable {β ε : ℝ}

open scoped Classical in
/-- `multiple` is given by `Board.inflate β (max 1 (Gate.fullCost T ι s j))`. -/
def multiple (T : Tuning M G) (ι : Type) [Fintype ι] (s β : ℝ) (j : ℕ) :=
  Board.inflate β (max 1 (Gate.fullCost T ι s j))

open scoped Classical in
/-- `chargeFactor` is given by `Board.inflate β (max 1 (Billing.constant T ι s j))`. -/
def chargeFactor (T : Tuning M G) (ι : Type) [Fintype ι] (s β : ℝ) (j : ℕ) :=
  Board.inflate β (max 1 (Billing.constant T ι s j))

open scoped Classical in
theorem multiple_pos (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ)
    (hb : 0 < β) (j : ℕ) : 0 < multiple T ι s β j :=
  Board.inflate_pos hb (zero_lt_one.trans_le (le_max_left _ _))

open scoped Classical in
theorem chargeFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ)
    (hb : 0 < β) (j : ℕ) : 0 < chargeFactor T ι s β j :=
  Board.inflate_pos hb (zero_lt_one.trans_le (le_max_left _ _))

open scoped Classical in
/-- `limit` is given by `taps R.B (chargeFactor R.T ι R.s β j * gross R.B R.s R.δ R.J R.N)`. -/
def limit (β : ℝ) (j : ℕ) :=
  taps R.B (chargeFactor R.T ι R.s β j * gross R.B R.s R.δ R.J R.N)

variable [Nonempty ι]

open scoped Classical in
theorem limit_event (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2 * j)) (hb : 0 < β) :
    (R.law P).avg (fun w => mark (R.limit β j < R.total w)) ≤ β/3 := by
  have ht := gross_pos R.B R.s hd.accuracy R.J R.N
  have hz : 0 < max 1 (Billing.constant R.T ι R.s j) := zero_lt_one.trans_le (le_max_left _ _)
  refine Board.estimate_event _ hb hz ht (fun w => mul_nonneg R.B.contrast.le (Nat.cast_nonneg
      (R.total w)))
    ?_ ((R.allocation hp hd hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le))
  intro w hw
  rw [mul_comm R.B.κ]
  exact (taps_ge _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt hw)) R.B.contrast.le)

open scoped Classical in
theorem loss_event (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2 * j)) (hb : 0 < β) :
    (R.law P).avg (fun w => mark (multiple R.T ι R.s β j * R.δ^(2*j) <
      R.score P (2*j) (R.read w))) ≤ β/3 := by
  have ht := pow_pos hd.accuracy (2*j)
  have hz : 0 < max 1 (Gate.fullCost R.T ι R.s j) := zero_lt_one.trans_le (le_max_left _ _)
  exact Board.estimate_event _ hb hz ht (fun w => R.score_nn P (2*j) (R.read w))
    (fun _ h => h.le) ((R.risk hp hd hj).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le))


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
