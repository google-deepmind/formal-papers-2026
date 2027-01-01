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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineRequirement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pricing the likelihood mass beyond a prescribed ratio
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

theorem tail_value (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p*t ≤ exp δ * (q*t) + (shift p q + p) / δ := by
  by_cases h : p/q ≤ exp δ
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp h) ht.1).trans
      (le_add_of_nonneg_right (div_nonneg (add_nonneg (shift_nonneg hp hq) hp.le) hd.le))
  have h₁ : δ < log (p/q) := lt_log_iff_exp_lt (div_pos hp hq) |>.mpr (lt_of_not_ge h)
  refine (mul_le_of_le_one_right hp.le ht.2).trans
    (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (mul_nonneg hq.le ht.1))))
  rw [le_div_iff₀ hd]
  unfold shift
  nlinarith

theorem tail_law {P Q : Law X} (hp : full P) (hq : full Q)
    (hd : 0 < δ) {d : X → ℝ} (ht : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    P.avg d ≤ exp δ*Q.avg d + (divergence P Q + 1)/δ := by
  refine (sum_le_sum (s := univ) fun y _ => tail_value (hp y) (hq y) hd (ht y)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib,P.total,divergence_eq]
  rfl

theorem tail_all {P : I → Law X} {Q : Law X} (hp : ∀ i, full (P i)) (hq : full Q)
    (hd : 0 < δ) {d : I → X → ℝ} (ht : ∀ i y, d i y ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, (P i).avg (d i) ≤
      exp δ * Q.avg (fun y => ∑ i, d i y) +
        ((∑ i, divergence (P i) Q) + Fintype.card I)/δ := by
  refine (sum_le_sum fun i _ => tail_law (hp i) hq hd (ht i)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,Law.sum_avg]

/-- `stride` is given by `(1+A)*2^j`. -/
def stride (A : ℝ) (j : ℕ) := (1+A)*2^j

/-- `barrier` in pricing the likelihood mass beyond a prescribed ratio. -/
def barrier (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => barrier A j + 8*stride A j * exp (barrier A j)

theorem stride_one (ha : 0 ≤ A) (j : ℕ) : 1 ≤ stride A j :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ha)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem stride_pos (ha : 0 ≤ A) (j : ℕ) : 0 < stride A j :=
  zero_lt_one.trans_le (stride_one ha j)

theorem barrier_mono (ha : 0 ≤ A) : Monotone (barrier A) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [barrier]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (stride_pos ha j).le)
    (exp_pos _).le)

theorem barrier_nonneg (ha : 0 ≤ A) (j : ℕ) : 0 ≤ barrier A j :=
  barrier_mono ha (Nat.zero_le _)

theorem forwards {P : I → Law X} {Q : Law X} (hp : ∀ i, full (P i)) (hq : full Q)
    {d : I → X → ℝ} (ht : ∀ i y, d i y ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ A)
    (hc : ∑ i, divergence (P i) Q ≤ A * Fintype.card I) (j : ℕ) :
    exp (barrier A j) * ∑ i, (P i).avg (d i) ≤
      Q.avg (fun y => exp (barrier A (j+1)) * ∑ i, d i y) + Fintype.card I/(8*2^j) := by
  let s := barrier A j
  have h := stride_pos ha j
  let δ := 8*stride A j * exp s
  have hd : 0 < δ := by unfold δ; positivity
  refine (mul_le_mul_of_nonneg_left (tail_all hp hq hd ht) (exp_pos _).le).trans ?_
  rw [mul_add,← mul_assoc,← exp_add,Law.left]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hc le_rfl) hd.le)
    (exp_pos _).le).trans_eq ?_
  unfold δ stride s
  field_simp
  ring


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
