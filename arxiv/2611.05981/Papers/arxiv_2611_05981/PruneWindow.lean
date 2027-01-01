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

public import Papers.arxiv_2611_05981.PruneTests

/-!
# Comparing the final marginal-window test at each level
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- More distant layers cannot expose any bit closer to the root. -/
theorem level_outside (hs : s < r) (hw : w ∈ near F I o s) :
    w ∈ run x (levelRules F I o k t r) R ↔ w ∈ R := by
  have he : Acts x (near F I o s)ᶜ (levelRules F I o k t r) := by
    refine acts_flat ?_
    intro v hv
    refine acts_vertex.enlarge ?_
    intro u hu
    obtain ⟨d, hd, _, hh⟩ := below_level (mem_toList.mp hv) hu
    exact mem_compl.mpr (layer_not_before hh (hs.trans_le hd))
  exact he.outside (notMem_compl.mpr hw)

namespace Trim

variable (h : Trim F I G J o (L + 1) x)
include h

theorem same_window (k : ℕ) (ht : r + t ≤ L + 1) (hv : v ∈ layer G J o r)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : SameFree F I G J o t r v R P) :
    SameFree F I G J o t r v
      (run x [windowRule F I o k t r v] R) (run x [windowRule G J o k t r v] P) := by
  have he := h.prob_eq ht hv hR hf true
  simp only [SameFree, run, window_rule_eq, he]
  by_cases hp : window k ≤ probAt G J x (below G J o t r v) P v true ∧
      probAt G J x (below G J o t r v) P v true ≤ 1 - window k
  · simp only [ite_eq_left hp, union_empty]
    exact hf
  · simp only [ite_eq_right hp]
    exact (sdiff_eq_empty_iff_subset.mpr subset_union_right).trans
      (sdiff_eq_empty_iff_subset.mpr subset_union_right).symm

theorem same_vertex (k : ℕ) (ht : r + 1 + t ≤ L + 1) (hv : v ∈ layer G J o r)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : LayerFree F I G J o t (r + 1) R P)
    (hp : v ∈ R ↔ v ∈ P) :
    SameFree F I G J o (t + 1) r v
      (run x (vertexRules F I o k (t + 1) r v) R) (run x (vertexRules G J o k (t + 1) r v) P) := by
  rw [vertex_eq, vertex_eq, run_append, run_append]
  exact h.same_window k (by omega) hv (hR.trans (subset_run _ _ _))
    (h.same_tests ht hv hR hf hp)

/-- Advance the free-set invariant from the children to the parents. -/
theorem same_level (k : ℕ) (ht : r + 1 + t ≤ L + 1)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : LayerFree F I G J o t (r + 1) R P)
    (hp : Pins (layer G J o r) R P) :
    LayerFree F I G J o (t + 1) r
      (run x (levelRules F I o k (t + 1) r) R) (run x (levelRules G J o k (t + 1) r) P) := by
  intro v hv
  have hlt : r + (t + 1) ≤ L + 1 := by omega
  have hv' := h.layer_full (by omega) hv
  rw [SameFree, (level_at_vertex h.full hlt hv').diff, (level_at_vertex h.small hlt hv).diff]
  exact h.same_vertex k ht hv hR hf (hp v hv)

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
