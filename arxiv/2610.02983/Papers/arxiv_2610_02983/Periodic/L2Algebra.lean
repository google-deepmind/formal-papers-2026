module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Continuous.EulerTimeEmbedding

/-! Algebra of the actual dt-weighted sequence L² norm. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.TimeGrid
variable (g : TimeGrid) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem l2Norm_add_le (u v : g.Sequence H) :
    g.l2Norm (u + v) ≤ g.l2Norm u + g.l2Norm v := by
  have he : Orientation.plus.extensionLp g (u+v) =
      Orientation.plus.extensionLp g u + Orientation.plus.extensionLp g v := by
    apply Lp.ext
    filter_upwards [Orientation.plus.extensionLp_ae g (u+v),
      Orientation.plus.extensionLp_ae g u, Orientation.plus.extensionLp_ae g v,
      Lp.coeFn_add (Orientation.plus.extensionLp g u) (Orientation.plus.extensionLp g v)]
      with t h1 h2 h3 h4
    rw [h1,h4]
    change _ = Orientation.plus.extensionLp g u t + Orientation.plus.extensionLp g v t
    rw [h2,h3]
    rfl
  simpa only [← Orientation.plus.extensionLp_norm, he] using
    norm_add_le (Orientation.plus.extensionLp g u) (Orientation.plus.extensionLp g v)

theorem l2Norm_neg (u : g.Sequence H) : g.l2Norm (-u) = g.l2Norm u := by
  simp only [l2Norm, weightedNorm, weightedSq, Pi.neg_apply, map_neg_eq_map]

theorem l2Norm_sub_le (u v : g.Sequence H) :
    g.l2Norm (u-v) ≤ g.l2Norm u + g.l2Norm v := by
  simpa only [sub_eq_add_neg, g.l2Norm_neg] using g.l2Norm_add_le u (-v)

theorem l2Norm_comp_equiv (e : g.Index ≃ g.Index) (u : g.Sequence H) :
    g.l2Norm (u ∘ e) = g.l2Norm u := by
  unfold l2Norm weightedNorm weightedSq
  congr 2
  exact e.sum_comp (fun i => (normSeminorm ℝ H (u i))^2)
end Papers.arxiv_2610_02983.TimeGrid
