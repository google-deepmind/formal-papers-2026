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

public import Papers.arxiv_2611_05981.GraphBranchLimit
public import Papers.arxiv_2611_05981.GraphRegime

/-!
# Pinned Hellinger discrepancy for the untruncated tree reference
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {n d K t M : ℕ}

theorem treePrior_mem (hd : 0 < d) (t : ℕ) (F : Instance n (d + 1)) (v : Fin n) :
    treePrior t F v ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold treePrior
  split
  · exact (prior_inside hd _ _ _ _).interior (floorAt_mem _ _).1
  norm_num

open scoped Classical in
/-- Pinned cost with the free marginal on the actual tree ball. -/
@[expose] def treeCost (hn : 0 < n) (hM : 0 < M) (t : ℕ)
    (F : Instance n (d + 1)) (v : Fin n) : ℝ :=
  if (models F).Nonempty then
    pinned hn hM (gibbs F) (siteError v (treePrior t F v))
  else 0

theorem treeCost_mem (hd : 0 < d) (hn : 0 < n) (hM : 0 < M) (t : ℕ)
    (F : Instance n (d + 1)) (v : Fin n) :
    treeCost hn hM t F v ∈ Set.Icc (0 : ℝ) 2 := by
  unfold treeCost
  split
  · exact ⟨pinned_pos _ _ _ _ (fun _ ↦ hd_nonneg _ _),
      E_le fun _ _ ↦ E_le fun _ _ ↦ E_le fun _ _ ↦ hd_le (marg_mem _ _)
        (Set.Ioo_subset_Icc_self (treePrior_mem hd t F v))⟩
  exact ⟨le_rfl, by norm_num⟩

theorem treeCost_compare (hd : 0 < d) (hn : 0 < n) (hM : 0 < M) (K t : ℕ)
    (F : Instance n (d + 1)) (v : Fin n) :
    |pinnedSite hn hM K t F v - treeCost hn hM t F v| ≤ 2 * failed K t F v := by
  by_cases h : Branch K t F v
  · rw [treeCost, pinnedSite, h.prior_eq, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (failed_mem _ _ _ _).1
  rw [failed, ite_eq_right h, mul_one]
  obtain ⟨a, b⟩ := pinnedSite_mem hd hn hM K t F v
  obtain ⟨c, e⟩ := treeCost_mem hd hn hM t F v
  exact abs_le.mpr ⟨by linarith only [a, e], by linarith only [b, c]⟩

/-- Average over lengths from zero to M inclusive, one length chosen uniformly. -/
@[expose] def treeMean (d t M : ℕ) (i : Index) :=
  rooted d i (treeCost (positive d i.1) (Nat.succ_pos M) t)

/-- The two successive upper limits in the definition of the paper's discrepancy. -/
@[expose] def discrepancyLimit (d t : ℕ) (α : ℝ) :=
  limsup (fun M ↦ limsup (treeMean d t M) (density α)) atTop

theorem treeMean_mem (hd : 0 < d) (t M : ℕ) (i : Index) :
    treeMean d t M i ∈ Set.Icc (0 : ℝ) 2 := by
  unfold treeMean rooted random
  exact ⟨E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ (treeCost_mem hd _ _ _ _ _).1,
    E_le fun _ _ ↦ E_le fun _ _ ↦ (treeCost_mem hd _ _ _ _ _).2⟩

theorem treeMean_compare (hd : 0 < d) (K t M : ℕ) (i : Index) :
    |pinnedGraph d K t (Nat.succ_pos M) i - treeMean d t M i| ≤ 2 * failure d K t i := by
  unfold pinnedGraph treeMean failure rooted random pinnedMean
  rw [← E_sub, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun y _ ↦ ?_)
  rw [← E_sub, ← E_mul]
  exact (abs_E _ _).trans (E_mono fun v _ ↦ treeCost_compare hd _ _ K t (bag y) v)

end

end

end Papers.arxiv_2611_05981.GraphLaw
