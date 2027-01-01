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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.quantum_learning_and_measurement.LearnBridgeBarrierRaise

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exponential comparison for the corrected quadratic barrier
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
theorem raised_one (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (hu : p ≤ 1) (j : ℕ) :
    1 ≤ raised A B p j := by
  have ht := factor_one ha hb hp hu j
  refine le_trans ?_ (le_add_of_nonneg_left (level_nonneg ha hb j))
  exact (le_log_iff_exp_le (by linarith : 0 < 64 * factor A B p j)).mpr
    (by linarith [Real.exp_one_lt_three])

open scoped Classical in
theorem lifted (ha : 0 ≤ A) (hb : 0 < B) (hp : 0 < p) (hu : p ≤ 1) (j : ℕ) :
    raised A B p (j+1) ≤ exp (raised A B p j) := by
  let s := level A B j
  let t := factor A B p j
  have ht : 1 ≤ t := factor_one ha hb hp hu j
  have hs : 1 ≤ exp s := one_le_exp_iff.mpr (level_nonneg ha hb j)
  have hd : correction A B p (j+1) ≤ 21*t := correction_next ha hb hp hu j
  have h₁ : size B j * (1+A) * exp s ≤ t * exp s :=
    mul_le_mul_of_nonneg_right (factor_dominates ha hb hp hu j) (exp_pos _).le
  have h₂ : t ≤ t * exp s := le_mul_of_one_le_right (by linarith) hs
  have h₃ : exp s ≤ t * exp s := le_mul_of_one_le_left (exp_pos _).le ht
  rw [raised,raised,level,step,exp_add,show correction A B p j = log (64*t) from rfl,
      exp_log (by linarith :
    0 < 64 * t)]
  change s + size B j * (1+A) * exp s + correction A B p (j+1) ≤ exp s * (64*t)
  linarith [add_one_le_exp s]

open scoped Classical in
theorem raised_initial (ha : 0 ≤ A) (hp : 1 / 2 ≤ p) :
    raised A 8 p 1 ≤ 46*(1+A) := by
  have hp' : 0 < p := by linarith
  have hc : correction A 8 p 1 ≤ 20 + 18*(1+A) := by
    have he : log (1024:ℝ) ≤ 20 := by
      rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
      norm_num
      linarith [log_le_self (by norm_num : (0:ℝ) ≤ 2)]
    rw [correction,show 64 * factor A 8 p 1 = 1024 * (9*(1+A)/p) by
      unfold factor; push_cast; ring,log_mul (by norm_num) (by positivity)]
    exact add_le_add he ((log_le_self (by positivity)).trans
      ((div_le_iff₀ hp').mpr (by nlinarith)))
  norm_num [raised,level,step,size]
  linarith


end Crossing
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
