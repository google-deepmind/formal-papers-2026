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

public import Papers.quantum_learning_and_measurement.LearnBridgePilotMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first batch moment, exponential transform and lower-tail control
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k m : ℕ}

variable {A L q : ℝ}
/-- Abbreviation for `Fin k → Bool`. -/
abbrev Outcomes (k : ℕ) := Fin k → Bool

/-- `count` is given by `total digit w`. -/
def count (w : Outcomes k) := total digit w

theorem count_nonneg (w : Outcomes k) : 0 ≤ count w := by
  unfold count total
  exact sum_nonneg fun _ _ => by unfold digit; split <;> norm_num

theorem count_mean (p : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (iid (coin p) k).avg count = k * p.val := by
  have h := total_mean (coin_mean p) k
  unfold total at h
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Law.sub,Law.const] at h
  exact sub_eq_zero.mp h

theorem exp_digit (p : Set.Icc (0 : ℝ) 1) :
    (coin p).avg (fun y => Real.exp (-digit y)) ≤ Real.exp (-p.val/2) := by
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  simp [Law.avg,coin,digit]
  linarith [Real.add_one_le_exp (-p.val/2),mul_le_mul_of_nonneg_left h p.property.1]

theorem count_exp (p : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (iid (coin p) k).avg (fun w => Real.exp (-count w)) ≤ Real.exp (-(k:ℝ)*p.val/2) := by
  have he (w : Outcomes k) : Real.exp (-count w) = ∏ i, Real.exp (-digit (w i)) := by
    rw [count,total,← sum_neg_distrib,Real.exp_sum]
  simp_rw [he]
  have hm := independent_mul (Y := fun _ : Fin k => Bool) (fun _ => coin p)
    (fun _ y => Real.exp (-digit y))
  refine le_trans hm.le ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  refine (pow_le_pow_left₀ ((coin p).nonneg (fun y => (Real.exp_pos (-digit y)).le))
    (exp_digit p) k).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- `envelope` is given by `Real.exp (k*p.val/4) * Real.exp (-count w)`. -/
def envelope (p : Set.Icc (0 : ℝ) 1) (w : Outcomes k) :=
  Real.exp (k*p.val/4) * Real.exp (-count w)

theorem envelope_pos (p : Set.Icc (0 : ℝ) 1) (w : Outcomes k) : 0 < envelope p w :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem envelope_low (w : Outcomes k) (h : count w ≤ k * p.val / 4) : 1 ≤ envelope p w := by
  rw [envelope,← Real.exp_add,Real.one_le_exp_iff]
  linarith

theorem envelope_mean (p : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (iid (coin p) k).avg (envelope p) ≤ Real.exp (-(k:ℝ)*p.val/4) := by
  unfold envelope
  rw [Law.left]
  refine (mul_le_mul_of_nonneg_left (count_exp p k) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring


end Samples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
