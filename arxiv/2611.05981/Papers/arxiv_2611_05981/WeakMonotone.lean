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

public import Papers.arxiv_2611_05981.WeakStationary
public import Papers.arxiv_2611_05981.LocalInformation
public import Papers.arxiv_2611_05981.WeakJensen

/-!
# Monotonicity of expected conditional variance in the ordinary tree
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Finset GraphLaw LocalLaw

variable {n k r s d : ℕ} {α : ℝ}

private theorem refine_variance (T : Finset (Assignment n)) (v : Fin n)
    (e : Assignment n → Assignment n) :
    (∑ x ∈ T, frequency (cell T e (e x)) v * (1 - frequency (cell T e (e x)) v)) ≤
      ∑ _x ∈ T, frequency T v * (1 - frequency T v) := by
  let p := frequency T v
  let q := fun x ↦ frequency (cell T e (e x)) v
  have he : ∑ x ∈ T, (q x - p) = 0 := by rw [sum_sub_distrib, cell_mean, sub_self]
  calc
    _ ≤ ∑ x ∈ T, (p * (1 - p) + (1 - 2 * p) * (q x - p)) := by
      refine sum_le_sum fun x _ ↦ ?_
      change q x * (1 - q x) ≤ _
      nlinarith [sq_nonneg (q x - p)]
    _ = _ := by rw [sum_add_distrib, ← mul_sum _ _ (1 - 2 * p), he, mul_zero, add_zero]

private theorem post_eq (F : Instance n k) (v : Fin n) (x : Assignment n) :
    post (pairAt F r v x) = postBit F r v x := by
  apply clamp_mem
  unfold postBit
  by_cases ht : (compatible F r v x).Nonempty
  · rw [frequency_eq ht]
    exact marg_mem _ _
  simp [frequency, not_nonempty_iff_eq_empty.mp ht]

theorem uncertainty_mono (F : Instance n k) (v : Fin n) (hrs : r ≤ s) :
    E (uniformSet (models F)) (fun x ↦ uncertainty (pairAt F r v x)) ≤
      E (uniformSet (models F)) (fun x ↦ uncertainty (pairAt F s v x)) := by
  simp only [uncertainty, post_eq]
  by_cases ht : (models F).Nonempty
  · let U := GraphLaw.hidden F r v
    let V := GraphLaw.hidden F s v
    have h : U ⊆ V := fun _ hi ↦ hidden_mono hi hrs
    rw [uniform_E ht, uniform_E ht]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [cell_partition (models F) (see V), cell_partition (models F) (see V)
      (fun x ↦ postBit F s v x * (1 - postBit F s v x))]
    refine sum_le_sum fun a _ ↦ ?_
    refine le_trans ?_ (le_trans (refine_variance (cell (models F) (see V) a) v (see U)) ?_)
    · refine le_of_eq (sum_congr rfl fun x hx ↦ ?_)
      rw [finer_cell _ h (mem_cell.mp hx).2]
      rfl
    refine le_of_eq (sum_congr rfl fun x hx ↦ ?_)
    unfold postBit compatible
    unfold V at *
    rw [(mem_cell.mp hx).2]
  simp [postBit, compatible, cell, not_nonempty_iff_eq_empty.mp ht]

theorem posterior_monotonicity (h : Regime d α) :
    Monotone fun r ↦ mean (pairLaw h r) uncertainty := by
  have := density_live h.nonneg
  have hc : Continuous uncertainty :=
    continuous_post.mul (continuous_const.sub continuous_post)
  intro r s hrs
  refine le_of_tendsto_of_tendsto (mean_tendsto (graph_limit h r) hc)
    (mean_tendsto (graph_limit h s) hc) (Eventually.of_forall fun i ↦ ?_)
  simp only [mean_graph, rooted, random]
  exact E_mono fun y _ ↦ E_mono fun v _ ↦ uncertainty_mono (Augmentation.bag y) v hrs

end

end

end Papers.arxiv_2611_05981.Weak
