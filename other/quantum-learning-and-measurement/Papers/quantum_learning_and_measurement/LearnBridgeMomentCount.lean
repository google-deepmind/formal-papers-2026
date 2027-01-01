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

public import Papers.quantum_learning_and_measurement.LearnBridgeMomentRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summation over branch lengths and all Pauli lists
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}

/-- `orderGap` is given by `∑ q ∈ range (n+1), ∑ K : Letters q, ∑ J : Letters (n-q), gap T M N K
J`. -/
def orderGap (T : ℝ) (M : Bath E a) (N : Bath F a) (n : ℕ) :=
  ∑ q ∈ range (n+1), ∑ K : Letters q, ∑ J : Letters (n-q), gap T M N K J

/-- `partialGap` is given by `∑ i ∈ range m, orderGap T M N (i+1)`. -/
def partialGap (T : ℝ) (M : Bath E a) (N : Bath F a) (m : ℕ) :=
  ∑ i ∈ range m, orderGap T M N (i+1)

theorem list_count (n : ℕ) : Fintype.card (Letters n) = 3^n := by simp [Letters]

theorem orderGap_bound {c : ℝ}
    (h : ∀ q p : ℕ, q+p = n → ∀ K : Letters q, ∀ J : Letters p, gap T M N K J ≤ c) :
    orderGap T M N n ≤ ((n : ℝ)+1) * 3^n * c := by
  calc
    _ ≤ ∑ _q ∈ range (n+1), (3 : ℝ)^n * c := by
      refine sum_le_sum fun q hq => ?_
      have hq' : q+(n-q) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hq))
      refine (sum_le_sum fun K _ => sum_le_sum fun J _ => h _ _ hq' K J).trans_eq ?_
      simp only [sum_const, card_univ, list_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← pow_add, hq']
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

theorem orderGap_nonneg (T : ℝ) (M : Bath E a) (N : Bath F a) (n : ℕ) :
    0 ≤ orderGap T M N n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => gap_nonneg _ _ _ _ _

theorem dyads (n : ℕ) : (n : ℝ)+1 ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n))

variable [CompleteSpace E] [CompleteSpace F]

theorem orderGap_rate (ha : 0 < a) (hT : 0 < T) (hn : 1 ≤ n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (h : AllTests T δ M N) :
    orderGap T M N n ≤
      (6 * price a T (2*a*T))^n * L δ^2 * δ^(1/(n : ℝ)) := by
  have hh : ∀ q p : ℕ, q+p = n → ∀ K : Letters q, ∀ J : Letters p, gap T M N K J ≤
      price a T (2*a*T)^n * L δ^2 * δ^(1/(n : ℝ)) := by
    rintro q p rfl K J
    exact moment_rate ha hT hn hδ hδ' (h _ _ hn _ _)
  have hp := price_pos ha.le hT.le (2*a*T)
  refine (orderGap_bound hh).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (dyads n) (by positivity : 0 ≤ (3:ℝ)^n))
      (by positivity)).trans_eq ?_
  rw [← mul_pow, mul_pow 6]
  ring


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
