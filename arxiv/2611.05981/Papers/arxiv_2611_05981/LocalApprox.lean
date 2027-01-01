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

public import Papers.arxiv_2611_05981.LocalStart
public import Papers.arxiv_2611_05981.LocalExterior

/-!
# The ordinary pair experiment approximates both root marginals
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Filter
open scoped Topology

variable {d : ℕ} {α b : ℝ} {u : Index → ℝ} {v : Params → ℝ}

theorem root_comparison (h : Regime d α) (r : ℕ) (f : ℝ → ℝ → ℝ)
    (hf : Regular (readBit f)) :
    Matches α (fun i ↦ rooted d i fun F x ↦ solutionTest F r x f)
      (fun j ↦ (model h r j).test f) := by
  have hg : graph d r 0 (readBit f) = fun i ↦ rooted d i fun F x ↦ solutionTest F r x f :=
    funext (graph_read d r f)
  have ht : target h r 0 (readBit f) = fun j ↦ (model h r j).test f := by
    funext j
    rw [target, tuple_zero, copies_read]
  rw [← hg, ← ht]
  exact comparison h r 0 (Nat.zero_le _) _ hf

theorem comparison_close (h : Matches α u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in treeFilter, ∀ᶠ i in density α, |u i - v j| < ε := by
  have he := h.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa))
  exact he

theorem tree_live : treeFilter.NeBot := by
  refine neBot_iff.mpr fun h ↦ ?_
  have he : ∀ᶠ _j in treeFilter, False := by simp [h]
  obtain ⟨_, hK⟩ := (eventually_curry_iff.mp he).exists
  exact hK.exists.choose_spec

theorem approximation_upper (h : Matches α u v) (hv : ∀ᶠ j in treeFilter, v j ≤ b) :
    UpperLimit (density α) u b := by
  intro c hc
  have := tree_live
  obtain ⟨j, h₁, h₂⟩ := (hv.and (comparison_close h (sub_pos.mpr hc))).exists
  filter_upwards [h₂] with i hi
  linarith only [h₁, (abs_lt.mp hi).2]

theorem approximation_lower (h : Matches α u v) (hv : ∀ᶠ j in treeFilter, b ≤ v j) :
    ∀ c < b, ∀ᶠ i in density α, c < u i := by
  intro c hc
  have := tree_live
  obtain ⟨j, h₁, h₂⟩ := (hv.and (comparison_close h (sub_pos.mpr hc))).exists
  filter_upwards [h₂] with i hi
  linarith only [h₁, (abs_lt.mp hi).1]

end

end

end Papers.arxiv_2611_05981.LocalLaw
