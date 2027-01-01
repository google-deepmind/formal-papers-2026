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

public import Papers.quantum_learning_and_measurement.CombFactorPrefix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Polynomial division with a zero and its reflection

Everything is expressed in finite lists of coefficients. The reflected
factor replaces z - a by 1 - conj(a) z, of equal modulus on the circle.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- `series` is given by `∑ n ∈ range L, z^n • q n`. -/
def series (L : ℕ) (q : ℕ → E) (z : ℂ) : E :=
  ∑ n ∈ range L, z^n • q n

/-- `tail` is given by `∑ k ∈ Ico n L, a^(k-n) • q k`. -/
def tail (L : ℕ) (q : ℕ → E) (a : ℂ) (n : ℕ) : E :=
  ∑ k ∈ Ico n L, a^(k-n) • q k

variable {L : ℕ} {q : ℕ → E} {a : ℂ}

theorem tail_zero : tail L q a 0 = series L q a := by simp [tail, series]

theorem tail_end : tail L q a L = 0 := by simp [tail]

theorem tail_step {n : ℕ} (hn : n < L) :
    tail L q a n = q n + a • tail L q a (n + 1) := by
  unfold tail
  rw [sum_eq_sum_Ico_succ_bot hn, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have h := (mem_Ico.mp hk).1
  rw [smul_smul, ← pow_succ', show k - (n + 1) + 1 = k - n by omega]

theorem series_shift {w : ℕ → E} (h : w 0 = 0) (h' : w L = 0) (z : ℂ) :
    series L w z = z • series L (fun k => w (k+1)) z := by
  apply sub_eq_zero.mp
  rw [series, series, Finset.smul_sum, ← sum_sub_distrib]
  have ht := sum_range_sub' (fun k => z^k • w k) L
  simp only [smul_smul, ← pow_succ', h, h', smul_zero, sub_zero] at ht ⊢
  exact ht

theorem series_sub (L : ℕ) (r s : ℕ → E) (b z : ℂ) :
    series L (fun n => r n - b • s n) z = series L r z - b • series L s z := by
  simp only [series, smul_sub, sum_sub_distrib, Finset.smul_sum, smul_comm b]

theorem series_add (L : ℕ) (r s : ℕ → E) (z : ℂ) :
    series L (fun n => r n + s n) z = series L r z + series L s z := by
  simp only [series, smul_add, sum_add_distrib]

theorem series_congr {r : ℕ → E} (h : ∀ n < L, q n = r n) (z : ℂ) :
    series L q z = series L r z := by
  exact sum_congr rfl fun n hn => by rw [h n (mem_range.mp hn)]

theorem series_factor (h : series L q a = 0) (z : ℂ) :
    series L q z = (z - a) • series L (fun k => tail L q a (k+1)) z := by
  have he : ∀ n < L, q n = tail L q a n - a • tail L q a (n + 1) :=
    fun _ hn => by rw [tail_step hn, add_sub_cancel_right]
  rw [series_congr he z, series_sub, series_shift (tail_zero.trans h) tail_end, sub_smul]

/-- `reflect` is given by `tail L q a (n + 1) - conj a • tail L q a n`. -/
def reflect (L : ℕ) (q : ℕ → E) (a : ℂ) (n : ℕ) : E :=
  tail L q a (n + 1) - conj a • tail L q a n

theorem series_reflect (h : series L q a = 0) (z : ℂ) :
    series L (reflect L q a) z =
      (1 - conj a * z) • series L (fun k => tail L q a (k+1)) z := by
  unfold reflect
  rw [series_sub, series_shift (tail_zero.trans h) tail_end, smul_smul, sub_smul, one_smul]

theorem reflection_norm (z a : ℂ) (hz : ‖z‖ = 1) :
    (1 - conj a * z) * conj (1 - conj a * z) = (z-a) * conj (z-a) := by
  have he : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  simp only [map_sub, map_mul, map_one, Complex.conj_conj]
  linear_combination (a * conj a - 1) * he

theorem telescope (L : ℕ) (r : ℕ → ℝ) (h : r L = 0) :
    ∑ n ∈ range L, ((n:ℝ) + 1) * (r n - r (n+1)) = ∑ n ∈ range L, r n := by
  have he := sum_range_sub' (fun n => (n:ℝ) * r n) L
  simp only [Nat.cast_zero, zero_mul, h, mul_zero, sub_zero] at he
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  push_cast
  ring

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
