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

public import Papers.quantum_learning_and_measurement.LearnBridgeClippedLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inverting the barrier uniformly in the number of feedback stages
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Info
open ProductTest Samples

variable {X Y I T : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype T]
    {a b c p q δ ε h : ℝ} {r k N : ℕ} {U : T → Type} [∀ i, Fintype (U i)]

variable {Z O : Type}

variable {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

open Real
variable {j : ℕ} {A : ℝ}

/-- `lift` is given by `barrier A j + 1 + log (64*stride A j)`. -/
def lift (A : ℝ) (j : ℕ) := barrier A j + 1 + log (64*stride A j)

theorem lift_one (ha : 0 ≤ A) (j : ℕ) : 1 ≤ lift A j := by
  have h := stride_one ha j
  exact (le_add_of_nonneg_left (barrier_nonneg ha j)).trans
    (le_add_of_nonneg_right (log_nonneg (by linarith)))

theorem lift_initial (ha : 0 ≤ A) : lift A 1 ≤ 137*(1+A) := by
  have hh := log_le_self (show 0 ≤ 64*stride A 1 by
    have h := stride_pos ha 1
    positivity)
  norm_num [lift,barrier,stride] at hh ⊢
  linarith

theorem lift_step (ha : 0 ≤ A) (j : ℕ) : lift A (j+1) ≤ exp (lift A j) := by
  let T := stride A j
  have h₁ : 1 ≤ T := stride_one ha j
  have h₂ := barrier_nonneg ha j
  have h₃ := Real.one_le_exp_iff.mpr h₂
  have ht : 0 < T := zero_lt_one.trans_le h₁
  have h₄ : log (64*stride A (j+1)) ≤ 16 + 8*T := by
    rw [show 64*stride A (j+1) = 16 * (8*T) by unfold T stride; ring,
      log_mul (by norm_num) (by positivity)]
    exact add_le_add (log_le_self (by norm_num)) (log_le_self (by positivity))
  refine le_trans (b := exp (barrier A j) * (64*T)) ?_ ?_
  · rw [lift,barrier]
    change barrier A j + 8*T*exp (barrier A j) + 1 + log _ ≤ _
    have h₅ := le_mul_of_one_le_right ht.le h₃
    have h₆ := add_one_le_exp (barrier A j)
    have h₇ := le_mul_of_one_le_left (zero_le_one.trans h₃) h₁
    linarith
  rw [lift,exp_add,exp_log (mul_pos (by norm_num) ht)]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem one_clip (ha : 0 ≤ A) (hx : 0 < x) (h : x / 4 ≤ exp (barrier A r)) :
    depth 1 x ≤ lift A r := by
  have h₁ := lift_one ha r
  refine max_le h₁ ?_
  have ht := stride_one ha r
  have hu : log x ≤ log (exp (barrier A r) * 4) :=
    log_le_log hx ((div_le_iff₀ (by norm_num)).mp h)
  rw [log_mul (exp_pos _).ne' (by norm_num),log_exp] at hu
  exact hu.trans (add_le_add (le_add_of_nonneg_right zero_le_one)
    (log_le_log (by norm_num) (by linarith)))

theorem descend (ha : 0 ≤ A) (hx : 1 ≤ x) (j k : ℕ)
    (h : x ≤ lift A (j + k)) : depth k x ≤ lift A j := by
  induction k generalizing j with
  | zero => exact h
  | succ k ih =>
    have h₁ := ih (j+1) (by rwa [show j+1+k = j+(k+1) by omega])
    rw [depth]
    refine max_le (lift_one ha j) ?_
    exact (log_le_iff_le_exp (zero_lt_one.trans_le (depth_one _ hx))).mpr
      (h₁.trans (lift_step ha j))

theorem Policy.batch_lower {x : Z} {y : I → Z} [Nonempty I]
    (P : Policy S f (r + 1) N K) (hf : Decoding f)
    (hp : Positive S) (h : Forward S x y c) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hn : N * c ≤ A * Fintype.card I) (success : ∀ i, 1 / 2 ≤ K (y i) i) :
    depth (r+1) (Fintype.card I) ≤ 137*(1+A) := by
  have hj : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hl := one_clip ha (zero_lt_one.trans_le hj) (P.crosses hf hp h hc ha hn success)
  rw [Nat.add_comm r 1] at hl ⊢
  rw [depth_add]
  exact (descend ha (depth_one 1 hj) 1 r hl).trans (lift_initial ha)


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
