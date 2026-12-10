/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.LogEnclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Rational endpoints for evaluating the logarithms in Appendix F. -/
public section
open Finset
namespace Papers.arxiv_2611_30220.LogEnclosure

/-- The rational lower bound for the logarithm from the first `n` odd-power terms. -/
@[expose] def logLower (n : ℕ) (y : ℚ) : ℚ :=
  let z := (y-1)/(y+1)
  2 * ∑ j ∈ range n, z^(2*j+1)/(2*j+1 : ℚ)

/-- The rational upper bound obtained by adding a geometric remainder to `logLower`. -/
@[expose] def logUpper (n : ℕ) (y : ℚ) : ℚ :=
  let z := (y-1)/(y+1)
  logLower n y + 2*z^(2*n+1)/((2*n+1 : ℚ)*(1-z^2))

/-- The computable rational endpoints enclose the real logarithm. -/
theorem rational_log_bounds (n : ℕ) {y : ℚ} (hy : 1 ≤ y) :
    (logLower n y : ℝ) ≤ Real.log y ∧ Real.log y ≤ (logUpper n y : ℝ) := by
  have h := rational_log_enclosure (y := (y : ℝ)) (by exact_mod_cast hy) n
  dsimp only at h
  unfold logUpper logLower
  push_cast
  constructor <;> linarith [h.1,h.2]

/-- A finite rational interval after restoring the factor 2^m for a small argument. -/
theorem scaled_log_bounds (n m : ℕ) {x : ℚ} (hx : 0 < x) (hy : 1 ≤ 2 ^ m * x) :
    (logLower n (2 ^ m * x) - m*logUpper n 2 : ℚ) ≤ Real.log x ∧
      Real.log x ≤ (logUpper n (2 ^ m * x) - m*logLower n 2 : ℚ) := by
  have h := rational_log_bounds n hy
  have h2 := rational_log_bounds n (y := 2) (by norm_num)
  have he : Real.log ((2 ^ m * x : ℚ) : ℝ) = (m:ℝ)*Real.log 2 + Real.log x := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast hx.ne'), Real.log_pow]
  rw [he] at h
  push_cast at h2 ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) m),h.1]
  · linarith [mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α := ℝ) m),h.2]

end Papers.arxiv_2611_30220.LogEnclosure
