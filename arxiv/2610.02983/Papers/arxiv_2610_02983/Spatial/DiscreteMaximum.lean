module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite maximum principle for nonnegative log-convex sequences. -/
public section

namespace Papers.arxiv_2610_02983

theorem discrete_convex_maximum (x : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, 0 < k → k < n → 2 * x k ≤ x (k - 1) + x (k + 1)) :
    ∀ k, k ≤ n → x k ≤ max (x 0) (x n) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    simp [this]
  | succ n ih =>
    have hp := ih (fun k hk hn => h k hk (by omega))
    have hend : x n ≤ max (x 0) (x (n+1)) := by
      by_cases hn : n = 0
      · subst n; exact le_max_left _ _
      by_contra hh
      have hlarge := lt_of_not_ge hh
      have h0 : x 0 < x n := lt_of_le_of_lt (le_max_left _ _) hlarge
      have hnext : x (n+1) < x n := lt_of_le_of_lt (le_max_right _ _) hlarge
      have hprev := hp (n-1) (by omega)
      rw [max_eq_right h0.le] at hprev
      have hc := h n (by omega) (by omega)
      linarith
    intro k hk
    by_cases he : k = n+1
    · subst k; exact le_max_right _ _
    exact (hp k (by omega)).trans (max_le (le_max_left _ _) hend)

theorem discrete_logConvex_maximum (x : ℕ → ℝ) (n : ℕ)
    (hx : ∀ k, 0 ≤ x k)
    (h : ∀ k, 0 < k → k < n → (x k) ^ 2 ≤ x (k - 1) * x (k + 1)) :
    ∀ k, k ≤ n → x k ≤ max (x 0) (x n) := by
  apply discrete_convex_maximum x n
  intro k hk hn
  have hh := h k hk hn
  have hp := hx (k-1)
  have hq := hx (k+1)
  have hm := hx k
  nlinarith [sq_nonneg (x (k-1)-x (k+1))]

end Papers.arxiv_2610_02983
