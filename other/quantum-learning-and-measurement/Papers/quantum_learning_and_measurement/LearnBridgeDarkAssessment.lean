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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkIntegration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Total estimation risk and preparation count on the anchor event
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

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]

open scoped Classical in
/-- `countBill` is given by `d₀.device.κ * (d₀.total w.1 w.2.1 w.2.2 : ℝ)`. -/
def countBill (w : d₀.Draw) := d₀.device.κ * (d₀.total w.1 w.2.1 w.2.2 : ℝ)

open scoped Classical in
/-- `countLoss` is given by `loss P (2*d₀.j) d₀.J (d₀.table w.1 w.2.1 w.2.2)`. -/
def countLoss (P : Spectrum ι M) (w : d₀.Draw) :=
  loss P (2*d₀.j) d₀.J (d₀.table w.1 w.2.1 w.2.2)

open scoped Classical in
theorem fee_nonneg (P : Spectrum ι M) (n : ℤ) : 0 ≤ d₀.fee P n :=
  add_nonneg (mul_nonneg (ticket_pos _ _).le
    (reportFee_pos _ P _ d₀.layout.frame.accuracy _ _ _ _).le)
    (watchFee_nonneg _ P _ d₀.layout.frame.accuracy _ _ _ _)

open scoped Classical in
theorem early_fee (P : Spectrum ι M) (n : d₀.lo) :
    (d₀.survey P).avg (fun x => d₀.device.κ * ((d₀.slot n).price (x n):ℝ)) ≤ d₀.fee P n := by
  refine (independent_one (Y := fun i : d₀.lo => (d₀.slot i).Record ι)
    (fun i => (d₀.slot i).law d₀.device d₀.tune P i) n
    (fun y => d₀.device.κ * ((d₀.slot n).price y:ℝ))).le.trans ?_
  exact (order_price d₀.device d₀.tune P d₀.r d₀.layout (in_frame (d₀.lo_mem n).1)
    (at_shell n)).trans (le_add_of_nonneg_right
      (watchFee_nonneg _ P _ d₀.layout.frame.accuracy _ _ _ _))

open scoped Classical in
theorem late_fee (hp : Moment P s) {x : d₀.Early} (hx : d₀.Good P x) (n : d₀.hi) :
    (screen d₀.device d₀.tune P n (d₀.stages n)).avg (fun w =>
      ((d₀.slot n).law d₀.device d₀.tune P n).avg (fun y =>
        d₀.device.κ * ((d₀.slot n).price y:ℝ) + d₀.device.κ *
          (sweepCost d₀.device d₀.tune (d₀.thresholdAt n) (d₀.reference x n) w:ℝ))) ≤
      d₀.fee P n := by
  simp only [Law.add,Law.const,fee,watchFee,ite_eq_left (d₀.hi_mem n).2]
  exact add_le_add (order_price d₀.device d₀.tune P d₀.r d₀.layout
    (in_frame (d₀.hi_mem n).1) (at_shell n)) (sweep_mean d₀.tune
      (d₀.permitted (d₀.hi_mem n).1) (d₀.future_forecast hp hx n) d₀.ladder)

open scoped Classical in
theorem bill_bound (hp : Moment P s) :
    (d₀.prob P).avg (fun w => mark (d₀.Good P w.1) * d₀.countBill w) ≤
      expense d₀.tune ι s * gross d₀.device s d₀.δ d₀.J d₀.r := by
  refine (d₀.aggregate P d₀.countBill
    (fun x n => d₀.device.κ * ((d₀.slot n).price (x n):ℝ))
    (fun x n w y => d₀.device.κ * ((d₀.slot n).price y:ℝ) + d₀.device.κ *
      (sweepCost d₀.device d₀.tune (d₀.thresholdAt n) (d₀.reference x n) w:ℝ))
    (d₀.fee P) ?_ (fun _ _ => mul_nonneg d₀.device.contrast.le (Nat.cast_nonneg _))
    (d₀.fee_nonneg P) (d₀.early_fee P) (fun _ hx n => d₀.late_fee hp hx n)).trans
    (d₀.fee_total hp)
  intro x y z
  simp only [countBill,total,billEarly,billTests,billLate,Nat.cast_add,Nat.cast_sum,
    mul_add,mul_sum,sum_add_distrib]
  ring

open scoped Classical in
theorem loss_bound (hp : Moment P s) :
    (d₀.prob P).avg (fun w => mark (d₀.Good P w.1) * d₀.countLoss P w) ≤
      risk d₀.tune ι s d₀.A d₀.j * d₀.δ^(2*d₀.j) := by
  refine (d₀.aggregate P (d₀.countLoss P)
    (fun x n => near (d₀.earlyTable x n) (target P n) ^ (2*d₀.j))
    (fun x n w y => near (d₀.selected x n w y) (target P n) ^ (2*d₀.j))
    (d₀.share P) ?_ (fun _ _ => pow_nonneg (near_pos _ _) _)
    (d₀.share_nonneg P) (d₀.early_share hp) (fun _ hx n => d₀.late_share hp hx n)).trans
    (d₀.share_total hp)
  intro x y z
  simp only [countLoss,loss,d₀.split_frame,table_lo,table_hi]


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
