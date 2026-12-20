module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Adding a scalar compensator to the Poisson series
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

/-- The two choices for the distinguished point in a convolution. -/
theorem convolution_succ (u v : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * (∑ p ∈ antidiagonal (n + 1), u p.1 * v p.2) =
      (∑ p ∈ antidiagonal n, ((p.1 : ℝ) + 1) * u (p.1 + 1) * v p.2) +
      (∑ p ∈ antidiagonal n, u p.1 * (((p.2 : ℝ) + 1) * v (p.2 + 1))) := by
  let a (p : ℕ × ℕ) := (p.1 : ℝ) * u p.1 * v p.2
  let b (p : ℕ × ℕ) := u p.1 * ((p.2 : ℝ) * v p.2)
  have he : ((n : ℝ) + 1) * (∑ p ∈ antidiagonal (n + 1), u p.1 * v p.2) =
      (∑ p ∈ antidiagonal (n + 1), a p) + ∑ p ∈ antidiagonal (n + 1), b p := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have h : (p.1 : ℝ) + p.2 = n + 1 := by exact_mod_cast mem_antidiagonal.mp hp
    rw [← h]
    unfold a b
    ring
  rw [he, Nat.sum_antidiagonal_succ (f := a), Nat.sum_antidiagonal_succ' (f := b)]
  simp only [a, b, Nat.cast_zero, zero_mul, zero_add, mul_zero, Nat.cast_succ]

variable {A : Type} {p y : A → ℝ} {f : ℝ → ℝ}

/-- The n-th coefficient after adding a constant times the identity.
Grouping by the two counts avoids differentiating an infinite series. -/
@[expose] def boosted (p y : A → ℝ) (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ ij ∈ antidiagonal n, c ^ ij.1 / ij.1.factorial * coeff p y f ij.2 t

theorem boosted_zero (p y : A → ℝ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    boosted p y c f 0 t = f t := by
  simp [boosted, coeff_zero]

theorem boosted_series (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (y : A → ℝ) (c t : ℝ) :
    HasSum (fun n ↦ boosted p y c f n t)
      (exp c * (exp (∑' i, p i) * applyShifts (weight p) (shift y) f t)) := by
  have ha := NormedSpace.expSeries_div_hasSum_exp c
  rw [← Real.exp_eq_exp_ℝ] at ha
  have hb := coeff_series hf.probe hp hs y t
  rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm]
  exact (summable_sum_mul_antidiagonal_of_summable_norm' ha.summable.norm ha.summable
    hb.summable.norm hb.summable).hasSum

private theorem factorial_step (c : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) * (c ^ (i + 1) / (i + 1).factorial) = c * (c ^ i / i.factorial) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ']
  field_simp

theorem boosted_succ (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → ℝ)
    (c : ℝ) (n : ℕ) (t : ℝ) :
    ((n : ℝ) + 1) * boosted p y c f (n + 1) t =
      c * boosted p y c f n t + applyShifts p y (boosted p y c f n) t := by
  rw [boosted, convolution_succ (fun i ↦ c ^ i / i.factorial) (fun j ↦ coeff p y f j t)]
  simp only [factorial_step, coeff_succ hf.probe hp hs]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [boosted, mul_sum, mul_assoc]
  · have h (ij : ℕ × ℕ) : Summable fun i ↦
        p i * (c ^ ij.1 / ij.1.factorial * coeff p y f ij.2 (t + y i)) := by
      simpa only [mul_left_comm] using
        ((hf.coeff_test hp hs y ij.2).weighted_sum hp hs (fun i ↦ t + y i)).mul_left
          (c ^ ij.1 / ij.1.factorial)
    simp only [applyShifts, boosted, mul_sum]
    rw [Summable.tsum_finsetSum (fun ij _ ↦ h ij)]
    exact sum_congr rfl fun _ _ ↦ by rw [← tsum_mul_left]; simp only [mul_left_comm]

end

end

end Papers.arxiv_2611_05981.SoftField
