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

public import Papers.quantum_learning_and_measurement.LearnBridgeBarrierSteps

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform logarithmic correction to the quadratic barrier
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Crossing
open ProductTest Samples Real

variable {X I : Type} [Fintype X] [Fintype I] {P Q : Law X}
    {A c p q s δ w : ℝ} {j r k N : ℕ}
    {Z O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

variable {B : ℝ} {W : I → ℝ} {R : I → Law X}

open scoped Classical in
/-- `factor` is given by `(1+B) * (1+A) * ((j:ℝ)+1)^4 / p`. -/
def factor (A B p : ℝ) (j : ℕ) := (1+B) * (1+A) * ((j:ℝ)+1)^4 / p

open scoped Classical in
/-- `correction` is given by `log (64 * factor A B p j)`. -/
def correction (A B p : ℝ) (j : ℕ) := log (64 * factor A B p j)

open scoped Classical in
/-- `raised` is given by `level A B j + correction A B p j`. -/
def raised (A B p : ℝ) (j : ℕ) := level A B j + correction A B p j

open scoped Classical in
theorem factor_one (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (hu : p ≤ 1) (j : ℕ) :
    1 ≤ factor A B p j := by
  rw [factor,le_div_iff₀ hp,one_mul]
  refine hu.trans (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ?_ ?_) (one_le_pow₀ ?_))
  all_goals linarith [Nat.cast_nonneg (α := ℝ) j]

open scoped Classical in
theorem factor_dominates (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (hu : p ≤ 1) (j : ℕ) :
    size B j * (1+A) ≤ factor A B p j := by
  have hj : (1:ℝ) ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [size,factor,div_eq_mul_one_div]
  refine le_trans (b := (1+B)*(1+A)*((j:ℝ)+1)^4) ?_
    (le_mul_of_one_le_right (by positivity) ((one_le_div hp).mpr hu))
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (by positivity)) (pow_le_pow_right₀ hj (by decide)) (by positivity) (by positivity)

open scoped Classical in
theorem factor_next (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (j : ℕ) :
    factor A B p (j+1) ≤ 16 * factor A B p j := by
  have hj : (j:ℝ)+1+1 ≤ 2*((j:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold factor
  push_cast
  refine le_trans (b := (1+B)*(1+A)*(2*((j:ℝ)+1))^4 / p) ?_ ?_
  · gcongr
  exact le_of_eq (by ring)

open scoped Classical in
theorem correction_next (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (hu : p ≤ 1) (j : ℕ) :
    correction A B p (j+1) ≤ 21 * factor A B p j := by
  have ht := factor_one ha hb hp hu j
  have ht' := factor_one ha hb hp hu (j+1)
  have he : log (1024:ℝ) ≤ 20 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
    norm_num
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  refine (log_le_log (by linarith : 0 < 64 * factor A B p (j+1))
    (show _ ≤ 1024 * factor A B p j by linarith [factor_next ha hb hp j])).trans ?_
  rw [log_mul (by norm_num) (by linarith)]
  linarith [log_le_self (show 0 ≤ factor A B p j by linarith)]


end Crossing
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
