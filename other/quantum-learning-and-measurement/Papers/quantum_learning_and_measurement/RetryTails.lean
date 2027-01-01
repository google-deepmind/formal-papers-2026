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

public import Papers.quantum_learning_and_measurement.RetryCount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A two-tail bound allowing dependence within each device -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

/-- `tilt` is given by `1 + p*(a-1)`. -/
def tilt (p a : ℝ) : ℝ := 1 + p*(a-1)

/-- `Limited` is given by `∀ P ∈ L, P.errors ≤ p ∧ P.retries ≤ q`. -/
def Limited (L : List Trial) (p q : ℝ) : Prop :=
  ∀ P ∈ L, P.errors ≤ p ∧ P.retries ≤ q

lemma tilt_mono {a p q : ℝ} (ha : 1 ≤ a) (h : p ≤ q) : tilt p a ≤ tilt q a :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha))

lemma tilt_pos {a p : ℝ} (ha : 1 ≤ a) (hp : 0 ≤ p) : 0 ≤ tilt p a :=
  add_nonneg zero_le_one (mul_nonneg hp (sub_nonneg.mpr ha))

lemma error_step (P : Trial) (b a : ℝ) :
    mixFour P b (b*a) b (b*a) = b * tilt P.errors a := by
  unfold mixFour tilt Trial.errors
  linear_combination b * P.total

lemma extra_step (P : Trial) (b a : ℝ) :
    mixFour P b b (b*a) (b*a) = b * tilt P.retries a := by
  unfold mixFour tilt Trial.retries
  linear_combination b * P.total

lemma error_moment (L : List Trial) {a p q : ℝ} (ha : 1 ≤ a) (hp : 0 ≤ p)
    (h : Limited L p q) : count L (fun i _ => a^i) ≤ (tilt p a)^L.length := by
  induction L with
  | nil => simp [count]
  | cons P L ih =>
    have he := (h P List.mem_cons_self).1
    have ht := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
    simp only [count,pow_succ,List.length_cons]
    rw [count_mul L a (fun i _ => a^i),error_step]
    exact mul_le_mul ht (tilt_mono ha he) (tilt_pos ha P.error_unit.1)
      (pow_nonneg (tilt_pos ha hp) _)

lemma retry_moment (L : List Trial) {a p q : ℝ} (ha : 1 ≤ a) (hq : 0 ≤ q)
    (h : Limited L p q) : count L (fun _ j => a^j) ≤ (tilt q a)^L.length := by
  induction L with
  | nil => simp [count]
  | cons P L ih =>
    have he := (h P List.mem_cons_self).2
    have ht := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
    simp only [count,pow_succ,List.length_cons]
    rw [count_mul L a (fun _ j => a^j),extra_step]
    exact mul_le_mul ht (tilt_mono ha he) (tilt_pos ha P.retry_unit.1)
      (pow_nonneg (tilt_pos ha hq) _)

lemma lower_point (m r i j : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 - a^i * (a^(m+1))⁻¹ - b^j * (b^(r+1))⁻¹ ≤ win m r i j := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hx : 0 ≤ a^i * (a^(m+1))⁻¹ := by positivity
  have hy : 0 ≤ b^j * (b^(r+1))⁻¹ := by positivity
  unfold win
  split
  · linarith
  rename_i h
  by_cases hi : i ≤ m
  · have hj : r < j := by omega
    have hb' : 1 ≤ b^j * (b^(r+1))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div (pow_pos hbp _)).mpr (pow_le_pow_right₀ hb hj)
    linarith
  have ha' : 1 ≤ a^i * (a^(m+1))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div (pow_pos hap _)).mpr (pow_le_pow_right₀ ha (by omega))
  linarith

/-- The probability that the sequential protocol either exceeds its reserve
or makes too many mistakes is bounded by the sum of two tails. -/
theorem two_tails (L : List Trial) (m r : ℕ) {p q a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Limited L p q) :
    1 - success L m r ≤ tilt p a ^ L.length / a^(m+1) + tilt q b ^ L.length / b^(r+1) := by
  have hc := count_mono L (f:=fun i j =>
      1 - a^i * (a^(m+1))⁻¹ - b^j * (b^(r+1))⁻¹) (g:=win m r)
    (fun i j => lower_point m r i j ha hb)
  rw [count_sub,count_sub,count_const,count_mul L _ (fun i _ => a^i),
    count_mul L _ (fun _ j => b^j),← div_eq_mul_inv,← div_eq_mul_inv] at hc
  have ha' := div_le_div_of_nonneg_right (error_moment L ha hp h)
    (pow_nonneg (le_trans zero_le_one ha) (m+1))
  have hb' := div_le_div_of_nonneg_right (retry_moment L hb hq h)
    (pow_nonneg (le_trans zero_le_one hb) (r+1))
  unfold success
  linarith

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
