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

public import Papers.arxiv_2611_05981.RepairMargin
public import Papers.arxiv_2611_05981.SupportTilt

/-!
# Transfer of the repair estimates to arbitrary Poisson means
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Real Finset Filter Augmentation ConnectEvents Spread Escape Connectivity
open scoped NNReal

open Neighborhood

variable {C : Type} [Fintype C] {k n : ℕ}

/-- The integer estimate has enough margin to round either the mean or half
the mean, at a cost of at most two units in the Poisson parameter. -/
theorem change_mean (hs : 4 ≤ repairScale k ^ 8 * n)
    {a : ℝ≥0} {m : ℕ} (hm : 1 ≤ (m : ℝ)) (he : |(a : ℝ) - m| ≤ 2)
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1)
    {f : Multiset C → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1)
    (hi : poissonMass w f m ≤ 4 * exp (-10 * repairScale k ^ 8 * n)) :
    avg (PoissonSupport.atom a) (fixedMass w f) ≤ exp (-(repairScale k ^ 8) * n) := by
  rw [neg_mul]
  refine PoissonSupport.tilt_of_square (b := m) (by simpa using hm) ?_ hs
    (by linarith only [hs]) (fixedMass_mem hw ht hf) (le_trans hi ?_)
  · have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hp
    push_cast
    linarith only [hm, hp]
  have hh : 4 ≤ exp (6 * (repairScale k ^ 8 * n)) := by
    linarith only [hs, add_one_le_exp (6 * (repairScale k ^ 8 * n))]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem double_mean (hn : 0 < n) (hl : 1 ≤ (n : ℝ) * repairDensity k)
    (hs : 4 ≤ repairScale k ^ 8 * n) {a : ℝ≥0} (ha : (a : ℝ) / n ≤ repairDensity k)
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1)
    {f : Multiset C → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ m : ℕ, (m : ℝ) / n ≤ repairDensity k →
      poissonMass w f (m + m) ≤ 4 * exp (-10 * repairScale k ^ 8 * n)) :
    avg (PoissonSupport.atom (a + a)) (fixedMass w f) ≤ exp (-(repairScale k ^ 8) * n) := by
  obtain ⟨m, hm, hu, he⟩ := round_mean hn hl ha
  refine change_mean hs ?_ ?_ hw ht hf (hi m hu)
  · push_cast
    linarith only [hm]
  push_cast
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he]

end

end

end Papers.arxiv_2611_05981.LocalRepair
