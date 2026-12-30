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

public import Papers.quantum_learning_and_measurement.LearnBridgeRepeatedLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous approximation of all listed Bernoulli probabilities
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration

open ProductTest

variable {X : Type*} [Fintype X] {n m : ℕ} {P : Law X} {f : X → ℝ}
variable {p : ℝ} {γ : ℝ}

/-- `coin` in simultaneous approximation of all listed Bernoulli probabilities. -/
def coin (p : Set.Icc (0 : ℝ) 1) : Law Bool where
  p y := if y then p.val else 1-p.val
  pos y := by
    cases y
    · exact sub_nonneg.mpr p.property.2
    · exact p.property.1
  total := by simp

/-- `digit` is given by `if x then 1 else 0`. -/
def digit (x : Bool) : ℝ := if x then 1 else 0

/-- `frequency` is given by `total digit w / n`. -/
def frequency (w : Fin n → Bool) := total digit w / n

theorem coin_mean (p : Set.Icc (0 : ℝ) 1) :
    (coin p).avg (fun y => digit y - p.val) = 0 := by
  simp [Law.avg, coin, digit]
  ring

theorem coin_variance (p : Set.Icc (0 : ℝ) 1) :
    (coin p).avg (fun y => (digit y - p.val)^2) ≤ 1 := by
  apply Law.upper
  intro y
  have hp := p.property
  cases y <;> norm_num [digit, sq_le_one_iff_abs_le_one, abs_le] <;>
    constructor <;> linarith [hp.1, hp.2]

theorem frequency_error (p : Set.Icc (0 : ℝ) 1) (hn : 0 < n) :
    (iid (coin p) n).avg (fun w => (frequency w - p.val)^2) ≤ 1/n := by
  have hh : (0:ℝ) < n := by positivity
  have he (w : Fin n → Bool) :
      (frequency w - p.val)^2 = (total (fun y => digit y - p.val) w)^2 * (n:ℝ)⁻¹^2 := by
    simp only [frequency, total, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    field_simp
  simp_rw [he, Law.right]
  exact (mul_le_mul_of_nonneg_right (total_square (coin_mean p) (coin_variance p) n)
    (sq_nonneg _)).trans_eq (by field_simp)

/-- Abbreviation for `Fin m → Fin n → Bool`. -/
abbrev Data (m n : ℕ) := Fin m → Fin n → Bool

/-- `sample` is given by `cube (fun i => iid (coin (p i)) n)`. -/
def sample (p : Fin m → Set.Icc (0 : ℝ) 1) (n : ℕ) : Law (Data m n) :=
  cube (fun i => iid (coin (p i)) n)

/-- `error` is given by `∑ i, (frequency (w i) - (p i).val)^2`. -/
def error (p : Fin m → Set.Icc (0 : ℝ) 1) (w : Data m n) :=
  ∑ i, (frequency (w i) - (p i).val)^2

theorem error_bound (p : Fin m → Set.Icc (0 : ℝ) 1) (hn : 0 < n) :
    (sample p n).avg (error p) ≤ (m:ℝ)/n := by
  unfold sample error
  rw [Law.sum_avg]
  calc
    _ ≤ ∑ _ : Fin m, (1:ℝ)/n := by
      refine sum_le_sum fun i _ => ?_
      rw [marginal _ i (fun w => (frequency w - (p i).val)^2)]
      exact frequency_error _ hn
    _ = _ := by simp [div_eq_mul_inv]


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
