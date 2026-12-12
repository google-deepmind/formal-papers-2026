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

public import Papers.arxiv_2611_05981.ConnectivityReduction
import Mathlib.Tactic.Linarith

/-!
# Density range for the unforced-root method

The logarithmic gap from the leading term is chosen to leave room for
a depth-one forcing tree at most roots.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Connectivity Filter

/-- Density for the radius-one unforced-root argument. -/
@[expose] noncomputable def unforcedDensity (k : ℕ) : ℝ :=
  2 ^ k * (Real.log k - 10 * Real.log (Real.log k)) / k

theorem unforced_size {n k m : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) (hkn : k ≤ n)
    (hm : (m : ℝ) / n ≤ unforcedDensity k) : m ≤ 2 ^ k * n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : Real.log k - 10 * Real.log (Real.log k) ≤ (k : ℝ) := by
    linarith only [Real.log_nonneg hl, Real.log_le_sub_one_of_pos hp]
  have hh : (m : ℝ) / n ≤ 2 ^ k := hm.trans ((div_le_iff₀ hp).mpr
    (mul_le_mul_of_nonneg_left hi (by positivity)))
  exact_mod_cast (div_le_iff₀ hn).mp hh

end

end Papers.arxiv_2611_05981.Escape
