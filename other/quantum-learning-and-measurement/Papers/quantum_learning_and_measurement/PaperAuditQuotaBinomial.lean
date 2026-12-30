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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaSpread

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moments of the binomial error count
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

/-- `mass` is given by `(n.choose k : ℝ) * a^k * (1-a)^(n-k)`. -/
def mass (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * a^k * (1-a)^(n-k)

theorem mass_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    0 ≤ mass n a k := by
  have hu := sub_nonneg.mpr ha.2
  have hl := ha.1
  unfold mass
  positivity

theorem mass_total (n : ℕ) (a : ℝ) : ∑ k ∈ range (n+1), mass n a k = 1 := by
  have h := add_pow a (1-a) n
  rw [show a + (1-a) = 1 by ring, one_pow] at h
  refine Eq.trans (sum_congr rfl ?_) h.symm
  intro i _
  unfold mass
  ring

lemma mass_lower (n k : ℕ) (a : ℝ) :
    mass (n+1) a (k+1) * (↑(k+1 : ℕ) : ℝ) = (↑(n+1 : ℕ) : ℝ) * a * mass n a k := by
  have h : (↑(n+1 : ℕ) : ℝ) * n.choose k =
      (↑((n+1).choose (k+1)) : ℝ) * (↑(k+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold mass
  rw [Nat.add_sub_add_right, pow_succ a k]
  linear_combination -a^(k+1) * (1-a)^(n-k) * h

theorem mass_mean (n : ℕ) (a : ℝ) :
    ∑ k ∈ range (n+1), mass n a k * (k:ℝ) = (n:ℝ)*a := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [mass_lower, Nat.cast_zero, mul_zero, add_zero, ← mul_sum, mass_total, mul_one]

theorem mass_variance (n : ℕ) (a : ℝ) :
    variance (mass n a) (n+1) = n*a*(1-a) := by
  unfold variance
  rw [mass_mean]
  cases n with
  | zero => simp
  | succ n =>
    have h (k : ℕ) :
        mass (n+1) a (k+1) * (↑(k+1 : ℕ) : ℝ)^2 =
        (↑(n+1 : ℕ) : ℝ)*a * (mass n a k * (k:ℝ) + mass n a k) := by
      rw [sq, ← mul_assoc, mass_lower]
      push_cast
      ring
    rw [sum_range_succ']
    simp only [h, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, ← mul_sum, sum_add_distrib, mass_mean, mass_total]
    push_cast
    ring

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
