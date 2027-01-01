module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson test functions

The generating function and the first two factorial moments, with the integrability
statements used to average products of independent messages.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma poisson_sum {r : ℝ≥0} {f : ℕ → ℝ} {m : ℝ}
    (hf : ∀ k, 0 ≤ f k)
    (hs : HasSum (fun k => Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial * f k) m) :
    Integrable f (poissonMeasure r) ∧ ∫ k, f k ∂poissonMeasure r = m := by
  have hi : Integrable f (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simp_rw [Real.norm_of_nonneg (hf _)]
    exact hs.summable
  refine ⟨hi, ?_⟩
  rw [integral_poissonMeasure' hi]
  simpa only [smul_eq_mul] using hs.tsum_eq

lemma poisson_power (r : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun k : ℕ => u ^ k) (poissonMeasure r) ∧
      ∫ k : ℕ, u ^ k ∂poissonMeasure r = Real.exp ((r : ℝ) * (u - 1)) := by
  apply poisson_sum fun k => pow_nonneg hu k
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * u)).mul_left (Real.exp (-(r : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -(r : ℝ) + r * u = r * (u - 1) by ring] at hs
  exact hs.congr_fun fun k => by rw [mul_pow]; ring

private lemma poisson_size_bias (r : ℝ≥0) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hi : Integrable f (poissonMeasure r)) :
    Integrable (fun k : ℕ => (k : ℝ) * f (k - 1)) (poissonMeasure r) ∧
      ∫ k : ℕ, (k : ℝ) * f (k - 1) ∂poissonMeasure r = r * ∫ k, f k ∂poissonMeasure r := by
  apply poisson_sum fun k => mul_nonneg (Nat.cast_nonneg k) (hf _)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.add_sub_cancel]
  apply ((hasSum_integral_poissonMeasure hi).mul_left (r : ℝ)).congr_fun
  intro n
  rw [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma poisson_nat (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) ∧
      ∫ k : ℕ, (k : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  simpa using poisson_size_bias r (fun _ => zero_le_one) (integrable_const (1 : ℝ))

lemma poisson_second (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ) * ((k - 1 : ℕ) : ℝ)) (poissonMeasure r) ∧
      ∫ k : ℕ, (k : ℝ) * ((k - 1 : ℕ) : ℝ) ∂poissonMeasure r = (r : ℝ) ^ 2 := by
  simpa only [sq, (poisson_nat r).2] using
    poisson_size_bias r (fun n => Nat.cast_nonneg n) (poisson_nat r).1

end Papers.arxiv_2610_40510.ColorEntropy
