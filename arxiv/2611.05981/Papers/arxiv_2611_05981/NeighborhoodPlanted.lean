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

public import Papers.arxiv_2611_05981.NeighborhoodBudget
public import Papers.arxiv_2611_05981.NeighborhoodTransfer
public import Papers.arxiv_2611_05981.ConnectivityPlanted
public import Papers.arxiv_2611_05981.SoftFieldEndpoint
import Mathlib.Tactic.Linarith

/-!
# The expected Algorithm 1 score throughout the connectivity range
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

open Filter Connectivity Escape

variable {n k m : ℕ} {a : ℝ}

/-- The forward mean here uses the unconditioned clause intensity of the
Poisson draw. The threshold leaves room for the whole degree error. -/
theorem rate_endpoint (h : Width k a) (hm : (m : ℝ) / n ≤ endpoint k) :
    forcingMean n k m ≤ log k + log (log k) + gammaStar - 1 / a := by
  have hk := h.kpos
  rw [endpoint, connectivityDensity, ite_eq_left h.degree, h.root, div_mul_eq_mul_div] at hm
  unfold forcingMean
  exact (div_le_iff₀ (by positivity)).mpr (by
    have hh := (le_div_iff₀ hk).mp hm
    linarith only [hh])

theorem spare_tolerance (h : Width k a) : 1 / (k : ℝ) ≤ entropyTolerance k := by
  have hl : 1 ≤ log k := by linarith only [h.lge, h.big.one]
  rw [entropyTolerance, ite_eq_left (by have := h.degree; omega)]
  exact div_le_div_of_nonneg_right
    (by linarith only [one_le_pow₀ hl (n := 8)]) h.kpos.le

theorem planted_mean (h : Width k a) (hk : 8 ≤ k) (hkn : k ≤ n)
    (hc : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * log k → Scale n k (limit k) μ)
    (hm : (m : ℝ) / n ≤ endpoint k) : PlantedMean hkn m := by
  have hu := rate_endpoint h hm
  have hμ : 0 ≤ forcingMean n k m := by unfold forcingMean; positivity
  have he : forcingMean n k m ≤ 2 * log k := by
    linarith only [hu, h.scale, h.bound, h.lge, h.big.one, gammaStar_lt_one,
      one_div_pos.mpr h.big.pos]
  obtain ⟨r, θ, ht, hr, hg⟩ := marked_gain h hμ
    (hu.trans (le_add_of_nonneg_right (one_div_pos.mpr h.lpos).le))
  obtain ⟨hp, hq⟩ := h.layers hr
  refine ⟨r, θ, ht, hp, hq, fun z ↦ ?_⟩
  refine (hc _ hμ he).total z ht (limit_le hp) ?_
  have hh := h.spare.trans (hg _ (active_admissible _))
  linarith only [hh, total_error hk hp, spare_tolerance h, one_div_pos.mpr h.kpos]

/-- A single threshold on n for all m up to the endpoint. The depth
and retention coin are chosen before the planting and the root. -/
theorem eventual_planted_mean :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ endpoint k → PlantedMean hkn m := by
  filter_upwards [eventual_width, eventually_ge_atTop 8] with k hw hk
  obtain ⟨a, h⟩ := hw
  filter_upwards [eventual_scale hk (limit k)] with n hc
  exact fun hkn _ hm ↦ planted_mean h hk hkn hc hm

end

end

end Papers.arxiv_2611_05981.Neighborhood
