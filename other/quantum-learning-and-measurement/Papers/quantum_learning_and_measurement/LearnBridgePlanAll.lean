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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Global record with actual scheduling, summed risk and billed run count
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

open scoped Classical in
/-- Abbreviation for `∀ i : Fin (R.J+1), R.Draw i.val`. -/
abbrev Scenario := ∀ i : Fin (R.J+1), R.Draw i.val

open scoped Classical in
/-- Abbreviation for `∀ i : Fin (R.J+1), R.Transcript i.val`. -/
abbrev Record := ∀ i : Fin (R.J+1), R.Transcript i.val

open scoped Classical in
/-- `read` is given by `fun i => R.recorded (w i)`. -/
def read (w : R.Scenario) : R.Record := fun i => R.recorded (w i)

open scoped Classical in
/-- `total` is given by `∑ i : Fin (R.J+1), R.charge (w i)`. -/
def total (w : R.Scenario) := ∑ i : Fin (R.J+1), R.charge (w i)

variable [Nonempty ι]

open scoped Classical in
/-- `score` is given by `∑ i : Fin (R.J+1), R.residual P p (v i)`. -/
def score (P : Spectrum ι M) (p : ℕ) (v : R.Record) :=
  ∑ i : Fin (R.J+1), R.residual P p (v i)

open scoped Classical in
/-- `law` in global record with actual scheduling, summed risk and billed run count. -/
def law (P : Spectrum ι M) : Law R.Scenario :=
  independent (Y := fun i : Fin (R.J+1) => R.Draw i.val) (fun i => R.prob P i.val)

open scoped Classical in
/-- `algorithm` is given by `fun P f => (R.law P).avg fun w => f (R.read w) (R.total w)`. -/
def algorithm : Eval (Spectrum ι M) R.Record :=
  fun P f => (R.law P).avg fun w => f (R.read w) (R.total w)

open scoped Classical in
theorem routine :
    Routine (Hardware ι M G R.B) (R.N+1) R.algorithm :=
  (Shared.family (S := Hardware ι M G R.B) (r := R.N) (A := Unit)
    (U := fun i : Fin (R.J+1) => R.Draw i.val)
    (V := fun i : Fin (R.J+1) => R.Transcript i.val) (fun i => R.vacant i.val)
    (fun i P => R.prob P i.val) (fun _ _ w => R.recorded w) (fun _ _ w => R.charge w)
    (fun i => Shared.fixed (R.executed i.val))).run ()

open scoped Classical in
theorem allocation (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2 * j)) :
    (R.law P).avg (fun w => R.B.κ * (R.total w:ℝ)) ≤
      Billing.constant R.T ι R.s j * gross R.B R.s R.δ R.J R.N := by
  refine le_trans (le_of_eq ?_) (Billing.all_charges R.B R.T hp hd hj R.N)
  simp only [total,Nat.cast_sum,mul_sum]
  refine (independent_sum (Y := fun i : Fin (R.J+1) => R.Draw i.val)
    (fun i => R.prob P i.val) (fun _ w => R.B.κ * (R.charge w:ℝ))).trans ?_
  simp only [row_charge]
  rw [Fin.sum_univ_eq_sum_range (fun l => R.invoice P l)]
  simp only [invoice,sum_add_distrib]
  rfl

open scoped Classical in
theorem risk (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2 * j)) :
    (R.law P).avg (fun w => R.score P (2*j) (R.read w)) ≤
      Gate.fullCost R.T ι R.s j * R.δ^(2*j) := by
  refine le_trans (le_of_eq ?_) (Gate.combined R.B R.T hp hd R.N hj)
  refine (independent_sum (Y := fun i : Fin (R.J+1) => R.Draw i.val)
    (fun i => R.prob P i.val) (fun _ w => R.residual P (2*j) (R.recorded w))).trans ?_
  simp only [row_loss]
  exact Fin.sum_univ_eq_sum_range (fun l => ∑ a : Project.Index l,
    Gate.riskMode R.B R.T P R.s R.δ R.N R.J j a) _


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
