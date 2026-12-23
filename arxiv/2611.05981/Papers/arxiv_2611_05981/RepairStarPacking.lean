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

public import Papers.arxiv_2611_05981.RepairLocalLimit
public import Papers.arxiv_2611_05981.EscapeUnforced
public import Papers.arxiv_2611_05981.RepairStarMean
import Mathlib.Tactic.Linarith

/-!
# Packing depth-one forcing trees for the unforced-variable estimate

The mean at radius one suffices for the packing concentration argument.
The local structure test costs at most one thirty-second of the roots
under the repair density hypothesis.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Augmentation Escape Connectivity ForcingDrift

/-- The one-step trees supply a packing in the unforced-variable range. -/
theorem eventual_star_packing :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ unforcedDensity k → (m : ℝ) / n ≤ repairDensity k →
      PackingBound hkn m := by
  filter_upwards [eventually_large, eventual_root_risk, eventual_packing_of_mean,
    eventual_star_mean] with k hk hr hp hs
  filter_upwards [hr, hp, hs, eventually_gt_atTop 0] with n hr' hp' hs' hn
  intro hkn m hm hd
  have h1 : ((1 : ℕ) : ℝ) ≤ 26 * Real.log k := by
    rw [Nat.cast_one]
    linarith only [hk.hl]
  have h2 : 3 * (1 + 3) ≤ ⌈Real.log k ^ 6⌉₊ := by
    have he : ((12 : ℕ) : ℝ) ≤ Real.log k ^ 6 := by
      rw [Nat.cast_ofNat]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hk.hl 6)
    exact_mod_cast he.trans (Nat.le_ceil _)
  exact hp' hkn m 1 (capacity hk hn hd) h2 fun z ↦ hs' hkn m hm z (hr' hkn m 1 hd h1 z)

end

end Papers.arxiv_2611_05981.LocalRepair
