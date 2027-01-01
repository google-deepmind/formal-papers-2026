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

public import Papers.arxiv_2611_05981.CoreDensity
public import Papers.arxiv_2611_05981.ShatterScale
public import Papers.arxiv_2611_05981.ReconstructionRange
public import Papers.arxiv_2611_05981.RepairDistancePacking

/-!
# Common nonempty density ranges for the four main theorems
-/

namespace Papers.arxiv_2611_05981.Instances

public section

noncomputable section

open Real Filter Finset ForcingDrift Reconstruction
open scoped Topology

variable {k n : ℕ}

theorem scale_one (hk : Large k) : 1 ≤ (2 : ℝ) ^ k / k :=
  (one_le_div hk.kpos).mpr (by linarith only [CoreLaw.clauses_ge k])

theorem errors (hk : Large k) :
    (log (log k) + 1 / 2) / log k ∈ Set.Icc (0 : ℝ) 1 ∧ eps k ≤ 1 := by
  have he : log (log k) ≤ log k := by linarith only [hk.hl, hk.hbl]
  refine ⟨⟨div_nonneg (by linarith only [hk.hb]) hk.lpos.le,
    (div_le_one hk.lpos).mpr (by linarith only [hk.hl, hk.hbl])⟩, ?_⟩
  exact (div_le_one (pow_pos hk.lpos 2)).mpr (pow_le_pow_left₀ hk.bpos.le he 2)

theorem lower :
    ∀ᶠ k : ℕ in atTop, 1 ≤ Connectivity.endpoint k ∧ 1 ≤ LocalRepair.loosenessLower k := by
  filter_upwards [eventually_large, eventually_ge_atTop 3,
    margin_zero.eventually_le_const zero_lt_one] with k hk hk' hm
  obtain ⟨hc, he⟩ := errors hk
  rw [endpoint_eq hk', line, center, LocalRepair.loosenessLower]
  have hu : 8 * log (log k) ^ 2 / log k ^ 2 = 8 * eps k := by rw [eps, mul_div_assoc]
  rw [hu]
  constructor
  · exact one_le_mul_of_one_le_of_one_le (scale_one hk)
      (by linarith only [hk.hl, hk.hb, SoftField.gammaStar_bounds.1, hm])
  exact one_le_mul_of_one_le_of_one_le (scale_one hk)
    (by linarith only [hk.hl, hk.hb, hc.1, he])

theorem upper (hk : Large k) :
    CoreLaw.rigidityDensity k + 1 ≤ line k 16 ∧ Shatter.density k ≤ line k 16 := by
  have hs := scale_one hk
  obtain ⟨hc, he⟩ := errors hk
  rw [CoreLaw.rigidityDensity, CoreLaw.threshold, base, line, center,
    Shatter.density, Witness.center]
  constructor
  · refine le_trans (add_le_add le_rfl hs) ?_
    have hmul (x y : ℝ) : x * y + x = x * (y + 1) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hc.2, he, SoftField.gammaStar_bounds.1]) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 34 / 13),
      SoftField.gammaStar_bounds.1]) (by positivity)

theorem rounded (hk : Large k) (hn : 0 < n) (hu : line k 16 ≤ countDensity k) :
    CoreLaw.rigidityDensity k ≤ (⌊line k 16 * n⌋₊ : ℝ) / n ∧
      (⌊line k 16 * n⌋₊ : ℝ) / n ≤ countDensity k := by
  have hp : 0 < (n : ℝ) := by positivity
  have ha := mul_le_mul_of_nonneg_right (upper hk).1 hp.le
  have hb : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < CoreLaw.rigidityDensity k := by
    have ht : 0 < CoreLaw.threshold k 8 := by
      unfold CoreLaw.threshold base
      linarith only [hk.hl, hk.hb, (errors hk).1.1, hk.eps_pos]
    exact mul_pos (zero_lt_one.trans_le (scale_one hk)) ht
  refine ⟨(le_div_iff₀ hp).mpr ?_, le_trans ?_ hu⟩
  · linarith only [ha, hb, Nat.lt_floor_add_one (line k 16 * n)]
  exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg
    (by linarith only [hc, (upper hk).1]) hp.le))

end

end

end Papers.arxiv_2611_05981.Instances
