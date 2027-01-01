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

public import Papers.arxiv_2611_05981.NeighborhoodPlanted
public import Papers.arxiv_2611_05981.PruneResult

/-!
# The planted flow estimate at the tolerance of Section 7
-/

namespace Papers.arxiv_2611_05981.Escape

public section

noncomputable section

open Real Finset Filter Augmentation Connectivity LocalRepair
open scoped NNReal

open Neighborhood SoftField TreeFlow

variable {n k m : ℕ} {a : ℝ}

/-- The target planted flow is sixty-four times the tolerance. The
finite-tree comparison costs at most one tolerance. -/
theorem full_mean (h : Width k a) (hk : 8 ≤ k) (hkn : k ≤ n)
    (hc : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * log k → Scale n k (limit k) μ)
    (hm : (m : ℝ) / n ≤ endpoint k) (D : ℕ) :
    FlowAt hkn m D (treeTolerance k) := by
  have hu := rate_endpoint h hm
  have hμ : 0 ≤ forcingMean n k m := by unfold forcingMean; positivity
  have he : forcingMean n k m ≤ 2 * log k := by
    linarith only [hu, h.scale, h.bound, h.lge, h.big.one, gammaStar_lt_one,
      one_div_pos.mpr h.big.pos]
  obtain ⟨r, θ, ht, hr, hg⟩ := marked_gain h hμ
    (hu.trans (le_add_of_nonneg_right (one_div_pos.mpr h.lpos).le))
  obtain ⟨hp, hq⟩ := h.layers hr
  refine Reveal.flow_at_of_reveal ht hp hq (Reveal.pruning _ _ _ ht) (fun z ↦ ?_) D
  refine (hc _ hμ he).total z ht (limit_le hp) ?_
  have hi := inverse_le_tolerance (k := k) (by omega) (by linarith only [h.lge, h.big.one])
  have ht' : log k ^ 10 / k = 64 * treeTolerance k := by
    rw [treeTolerance, ite_eq_left (by omega)]
    field_simp
  have hh := hg _ (active_admissible _)
  rw [ht'] at hh
  linarith only [hh, total_error hk hp, hi, one_div_pos.mpr h.kpos]

/-- A single threshold on n for all m up to the endpoint. The depth
and retention coin are chosen before the planting and the root. -/
theorem eventual_full_mean :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ endpoint k → ∀ D, FlowAt hkn m D (treeTolerance k) := by
  filter_upwards [eventual_width, eventually_ge_atTop 8] with k hw hk
  obtain ⟨a, h⟩ := hw
  filter_upwards [eventual_scale hk (limit k)] with n hc
  exact fun hkn _ hm ↦ full_mean h hk hkn hc hm

end

end

end Papers.arxiv_2611_05981.Escape
