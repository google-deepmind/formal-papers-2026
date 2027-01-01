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

public import Papers.arxiv_2611_05981.GraphTreePinned

/-!
# Contraction of pinned marginals as in Lemma 6.9
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {A : Type} {l : Filter A} {f g e : A → ℝ} {a b c α : ℝ} {d t K : ℕ}

theorem limsup_drift [l.NeBot] (hf : ∀ i, f i ∈ Set.Icc a b)
    (hg : ∀ i, g i ∈ Set.Icc a b) (he : UpperLimit l e c)
    (h : ∀ i, |f i - g i| ≤ e i) :
    |limsup f l - limsup g l| ≤ c := by
  have h₁ := UpperLimit.bounded (l := l) fun i ↦ (hf i).2
  have h₂ := UpperLimit.bounded (l := l) fun i ↦ (hg i).2
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
  · exact ((he.add h₂).of_le (Eventually.of_forall fun i ↦
      sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h i)).1)).limsup_le fun i ↦ (hf i).1
  exact ((he.add h₁).of_le (Eventually.of_forall fun i ↦
    sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h i)).2)).limsup_le fun i ↦ (hg i).1

theorem upperPinned_drift (hd : 0 < d) (hα : 0 ≤ α) (K t : ℕ) :
    |upperPinned d K t α - discrepancyLimit d t α| ≤ 2 * overflow d ((d + 1) * α) K t := by
  have := density_live hα
  refine limsup_drift (upperGraph_mem hd hα K t) (fun M ↦ limsup_mem (treeMean_mem hd t M))
    (UpperLimit.const _ _) ?_
  exact fun M ↦ limsup_drift (pinnedGraph_mem hd K t (Nat.succ_pos M)) (treeMean_mem hd t M)
    ((failure_upper d K t hα).scale (by norm_num : (0 : ℝ) ≤ 2)) (treeMean_compare hd K t M)

/-- The cutoff approximation converges to the exact ordered upper limits. -/
theorem upperPinned_limit (hd : 0 < d) (hα : 0 ≤ α) (t : ℕ) :
    Tendsto (fun K ↦ upperPinned d K t α) atTop (𝓝 (discrepancyLimit d t α)) := by
  have ht := (overflow_zero d t ((d + 1) * α)).const_mul 2
  rw [mul_zero] at ht
  exact close_tendsto tendsto_const_nhds ht (fun K ↦ upperPinned_drift hd hα K t)

theorem discrepancy_eq (hd : 0 < d) (hα : 0 ≤ α) (t : ℕ) :
    discrepancyLimit d t α = asymptotic d t α :=
  (upperPinned_limit hd hα t).limsup_eq.symm

/-- Lemma 6.9 with an explicit factor exp(-k / (256 log² k)).
The graph limit is taken over the density filter, and then the pin budget tends to infinity. -/
theorem pinned_marginal_contraction :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ countDensity (d + 1) →
      ∀ t : ℕ, discrepancyLimit d (t + 1) α ≤ kappa (d + 1) * discrepancyLimit d t α ∧
        discrepancyLimit d t α ≤ 2 * kappa (d + 1) ^ t := by
  filter_upwards [regime_eventual] with d hd α hα hu t
  have h := hd α hα hu
  rw [discrepancy_eq h.dpos hα, discrepancy_eq h.dpos hα]
  exact ⟨h.succ t, h.geometric t⟩

end

end

end Papers.arxiv_2611_05981.GraphLaw
