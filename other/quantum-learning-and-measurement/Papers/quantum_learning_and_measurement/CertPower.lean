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

public import Papers.quantum_learning_and_measurement.CertTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging powers without a choice of spectral phase

For every positive j the displacement of j copies of I minus C is
controlled by the displacement of I minus C to the jth power and the
sum of the preceding displacements times the one-step norm. Summing
over j controls both short times and long times in a single estimate.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.Certification
open Phase.UnitaryMemory

variable {k : Type} [Fintype k] [DecidableEq k] {C : Mat k} {t : ℕ}

lemma power_telescope (C : Mat k) (j : ℕ) :
    (j + 1) • (1 - C) = 1 - C ^ (j + 1) +
      (1 - C) * ∑ i ∈ Finset.range j, (1 - C ^ (i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ih, Finset.sum_range_succ, Matrix.mul_add, Matrix.mul_sub (1 - C) 1,
      Matrix.mul_one, Matrix.sub_mul 1 C (C ^ (j + 1)), Matrix.one_mul, ← pow_succ']
    abel

lemma power_distance (C : Mat k) (j : ℕ) (hj : j < t) :
    ((j : ℝ) + 1) * ‖1 - C‖ ≤ ‖1 - C ^ (j + 1)‖ +
      ‖1 - C‖ * ∑ i ∈ Finset.range t, ‖1 - C ^ (i + 1)‖ := by
  have hn := congrArg norm (power_telescope C j)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one] at hn
  rw [hn]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
      (fun _ _ _ => norm_nonneg _))

lemma power_sum_linear (t : ℕ) :
    (∑ j ∈ Finset.range t, ((j : ℝ) + 1)) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

lemma power_sum_distance (C : Mat k) (t : ℕ) :
    (t : ℝ) * ((t : ℝ) + 1) / 2 * ‖1 - C‖ ≤
      (1 + (t : ℝ) * ‖1 - C‖) * (∑ j ∈ Finset.range t, ‖1 - C ^ (j + 1)‖) := by
  have h := Finset.sum_le_sum (s := Finset.range t)
    (fun j hj => power_distance C j (Finset.mem_range.mp hj))
  rw [← Finset.sum_mul, power_sum_linear, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

lemma power_sum_floor {t h y : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hb : t * (t + 1) / 2 * h ≤ (1 + t * h) * y) :
    t * min 1 (t * h) ≤ 4 * y := by
  have hn := mul_nonneg ht hh
  have hs : (1 + t * h) * min 1 (t * h) ≤ 2 * (t * h) := by
    rcases le_total 1 (t * h) with hx|hx
    · rw [min_eq_left hx]
      linarith
    · rw [min_eq_right hx]
      exact mul_le_mul_of_nonneg_right (by linarith) hn
  apply le_of_mul_le_mul_left _ (show 0 < 1 + t * h by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs ht,hb,hn]

theorem power_average (hc : ‖C‖ ≤ 1) (ht : 0 < t) :
    min 1 (((t : ℝ) * ‖1 - C‖) ^ 2) / 32 ≤
      (∑ j ∈ Finset.range t, (1 - C ^ (j + 1)).trace.re) / (t : ℝ) := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht
  have hh := power_sum_floor hp.le (norm_nonneg _) (power_sum_distance C t)
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  have hg (j : ℕ) := contraction_loss
    ((norm_pow_le' C (Nat.succ_pos j)).trans (pow_le_one₀ (norm_nonneg _) hc))
  have hy := Finset.sum_le_sum (s := Finset.range t) (fun j _ => hg j)
  rw [← Finset.mul_sum] at hy
  have hz := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) (fun _ => (1 : ℝ))
    (fun i => ‖1 - C ^ (i + 1)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hz
  have hl := hz.trans (mul_le_mul_of_nonneg_left hy hp.le)
  rw [mul_pow, mul_pow] at hs
  have hx : min 1 (((t : ℝ) * ‖1 - C‖) ^ 2) =
      (min 1 ((t : ℝ) * ‖1 - C‖)) ^ 2 := by
    rcases le_total 1 ((t : ℝ) * ‖1 - C‖) with h|h
    · rw [min_eq_left h, min_eq_left (one_le_pow₀ h), one_pow]
    · rw [min_eq_right h, min_eq_right (pow_le_one₀ (by positivity) h)]
  rw [hx, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs,hl]


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
