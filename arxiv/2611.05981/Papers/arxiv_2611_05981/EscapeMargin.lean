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

public import Papers.arxiv_2611_05981.EscapeFull

/-!
# Escape with enough margin to vary the Poisson mean
-/

namespace Papers.arxiv_2611_05981.Escape

public section

noncomputable section

open Real Finset Filter Augmentation Connectivity LocalRepair
open scoped NNReal

theorem scale_margin {k : ℕ} (hk : 128 ≤ k) :
    (2 * repairScale k) ^ 10 ≤ repairScale k ^ 8 ∧
      128 * (2 * repairScale k) ^ 10 ≤ 1 / (k : ℝ) := by
  have hk' : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hr, hu, _⟩ := repairScale_bounds (k := k) (by omega)
  have hb : repairScale k ≤ 1 / 128 :=
    hu.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hc : 2 ^ 10 * repairScale k ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hb 2)
      (by norm_num : (0 : ℝ) ≤ 2 ^ 10)).trans (by norm_num)
  have he : (2 * repairScale k) ^ 10 ≤ repairScale k ^ 8 := by
    rw [mul_pow, show 10 = 2 + 8 by decide, pow_add (repairScale k), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hc
  refine ⟨he, (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 128)).trans ?_⟩
  have hh := pow_le_pow_of_le_one hr.le (by linarith : repairScale k ≤ 1)
    (show 2 ≤ 8 by decide)
  have hi := (le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mp hb
  calc
    _ ≤ 128 * repairScale k ^ 2 := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ repairScale k := by nlinarith only [mul_le_mul_of_nonneg_right hi hr.le]
    _ ≤ _ := hu

theorem escape_margin :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (hkn : k ≤ n) (m : ℕ), (m : ℝ) / n ≤ endpoint k →
        ∀ t : ℕ, T * n ≤ t → ∀ z,
          poissonMass (clauseWeight hkn)
            (ConnectEvents.shortRate t k D (repairScale k) (treeTolerance k) z) m ≤
              exp (-4 * (2 * repairScale k) ^ 10 * n) := by
  filter_upwards [eventually_ge_atTop 128, ForcingDrift.eventually_large, eventual_ball,
    eventual_density SoftField.gammaStar_bounds.2, eventual_score_tail, eventual_full_mean]
    with k hk hw hb hm ht hf D
  have hr := (repairScale_bounds hw.hk).1
  obtain ⟨hp, hs⟩ := scale_margin hk
  have hη := hs.trans (inverse_le_tolerance hw.hk (by linarith only [hw.hl]))
  have he := (by positivity : 0 < 128 * (2 * repairScale k) ^ 10).trans_le hη
  have hc := flowConstant_pos k D he
  filter_upwards [rates_at he (by positivity) hp hη hc] with T hT
  filter_upwards [hT, ht, hf] with n hn htail hflow hkn m hu t htime z
  obtain ⟨K, L, g, hK, hL, hg, hd, hμ⟩ := hflow hkn m hu D
  refine (escape_le (by omega) hkn hc (min_le_left _ _) htime
    (hK.expansion (by omega) _) ?_ (hb n) z).trans hn
  refine initialMass_of_root_tail hkn g (fun S x i ↦ (hg.unit S x i).2) (hd.mem_good hK) ?_
  exact htail hkn m (capacity hw (by omega) (hu.trans hm.2.1)) L hL g hg hμ

end

end

end Papers.arxiv_2611_05981.Escape
