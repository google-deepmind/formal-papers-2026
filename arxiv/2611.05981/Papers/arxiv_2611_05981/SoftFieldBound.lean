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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar bounds on the critical parameter of the soft-field recursion

When the exponent uses a value between half the current iterate and the
iterate itself, the tangent to the exponential at `log 2` yields a uniform
increment below `1 - log 2`. At parameters at least one, the upper comparison
preserves the bound one. Neither comparison requires monotonicity in the
parameter.
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

/-- Parameters at which the scalar iterates have a finite upper bound. -/
@[expose] def bounded (M : ℝ → ℕ → ℝ) : Set ℝ := {γ | BddAbove (Set.range (M γ))}

/-- Infimum of the parameters with bounded iterates. -/
@[expose] noncomputable def critical (M : ℝ → ℕ → ℝ) : ℝ := sInf (bounded M)

variable (M H : ℝ → ℕ → ℝ)
  (hzero : ∀ γ, M γ 0 = 0)
  (hstep : ∀ γ r, M γ (r + 1) = Real.exp (H γ r - γ))
  (hh : ∀ γ r, 1 / 2 * M γ r ≤ H γ r ∧ H γ r ≤ M γ r)

include hzero hstep hh

/-- Linear lower bound, with positive slope for parameters below the
critical point of the lower comparison. -/
theorem linear_lower (γ : ℝ) (r : ℕ) :
    r * (2 * (1 - Real.log 2 - γ)) ≤ M γ r := by
  induction r with
  | zero => rw [hzero, Nat.cast_zero, zero_mul]
  | succ r ih =>
    have ht := Real.add_one_le_exp (H γ r - γ - Real.log 2)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at ht
    rw [Nat.cast_succ, hstep]
    linarith only [ih, ht, (hh γ r).1]

/-- A parameter yielding bounded iterates must be at least `1 - log 2`. -/
theorem lower_bound : 1 - Real.log 2 ∈ lowerBounds (bounded M) := by
  rintro γ ⟨C, hC⟩
  by_contra! h
  have hp : 0 < 2 * (1 - Real.log 2 - γ) := by linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (C / (2 * (1 - Real.log 2 - γ)))
  exact ((div_lt_iff₀ hp).mp hr).not_ge
    ((linear_lower M H hzero hstep hh γ r).trans (hC (Set.mem_range_self r)))

/-- The interval of parameters above one is contained in the bounded set. -/
theorem bounded_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) : γ ∈ bounded M := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, rfl⟩
  induction r with
  | zero => rw [hzero]; exact zero_le_one
  | succ r ih =>
    rw [hstep, Real.exp_le_one_iff]
    exact sub_nonpos.mpr ((hh γ r).2.trans (ih.trans hγ))

/-- The two scalar comparison bounds on the infimum. -/
theorem critical_bounds_sharp : 1 - Real.log 2 ≤ critical M ∧ critical M ≤ 1 := by
  have hl := lower_bound M H hzero hstep hh
  have hu := bounded_of_one_le M H hzero hstep hh (γ := 1) le_rfl
  exact ⟨le_csInf ⟨1, hu⟩ hl, csInf_le ⟨_, hl⟩ hu⟩

/-- In particular the critical parameter is in the unit interval. -/
theorem critical_bounds : 0 ≤ critical M ∧ critical M ≤ 1 := by
  obtain ⟨hl, hu⟩ := critical_bounds_sharp M H hzero hstep hh
  refine ⟨?_, hu⟩
  linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end

end Papers.arxiv_2611_05981.SoftField
