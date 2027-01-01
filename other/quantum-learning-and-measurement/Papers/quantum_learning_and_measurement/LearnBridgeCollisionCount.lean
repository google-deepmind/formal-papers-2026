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

public import Papers.quantum_learning_and_measurement.LearnBridgeCollisionGap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summation over Pauli labels and branch lengths
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {N : Bath F a}
variable {K : Letters q} {J : Letters p}

/-- `collisionCost` is given by `2*(n.choose 2:ℝ)/m * (R^n / n.factorial)`. -/
def collisionCost (R : ℝ) (m n : ℕ) :=
  2*(n.choose 2:ℝ)/m * (R^n / n.factorial)

theorem averaged_entries (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (hn : 1 ≤ n)
    (hd : oneBit T M N = 0) (hq : q ≤ n) :
    (∑ K : Letters q, ∑ J : Letters (n-q),
      gap T (M.averaged hT m) (N.averaged hT m) K J) ≤
      (n.choose q : ℝ) * collisionCost (3*a*T) m n := by
  have hq' := Nat.add_sub_of_le hq
  have hh : 1 ≤ q+(n-q) := hq'.symm ▸ hn
  refine (sum_le_sum fun K _ => sum_le_sum fun J _ =>
    averaged_gap ha hT hm hh hd K J).trans_eq ?_
  simp only [sum_const, card_univ, list_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← pow_add, hq',collisionCost,
    show 3*a*T = 3*(a*T) by ring, mul_pow 3]
  have he := choose_div_factorial hq
  linear_combination -(3^n*(a*T)^n * (2*(n.choose 2:ℝ)/m)) * he

theorem averaged_order (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (hn : 1 ≤ n)
    (hd : oneBit T M N = 0) :
    orderGap T (M.averaged hT m) (N.averaged hT m) n ≤ collisionCost (6*a*T) m n := by
  refine (sum_le_sum fun q hq => averaged_entries ha hT hm hn hd
    (Nat.lt_succ_iff.mp (mem_range.mp hq))).trans_eq ?_
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    collisionCost, collisionCost,show 6*a*T = 2*(3*a*T) by ring,mul_pow 2 (3*a*T)]
  ring

theorem collisionCost_shift (R : ℝ) (m n : ℕ) :
    collisionCost R m (n+2) = R^2/m * majorant 1 R n := by
  have he := choose_div_factorial (show 2 ≤ n+2 by omega)
  rw [Nat.add_sub_cancel,Nat.factorial_two,Nat.cast_ofNat] at he
  rw [collisionCost,majorant,pow_add]
  linear_combination (2*R^n*R^2/m) * he


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
