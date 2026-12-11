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

public import Papers.arxiv_2610_02983.Periodic.AffineReconstruction

/-! The affine cell identity controls every real seminorm at the same time.
This allows varying spatial weights without differentiating the step state. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Orientation
variable (s : Orientation) (g : TimeGrid) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact vector defect is a scalar multiple of the actual signed difference. -/
theorem affine_defect_scalar_ae (u : g.Sequence H) :
    ∀ᵐ t ∂g.timeMeasure, ∃ c : ℝ, |c| ≤ g.dt ∧
      g.affineReconstruction u t - s.extension g u t =
        c • s.extension g (s.difference g u) t := by
  filter_upwards [g.ae_open_cell] with t ht
  obtain ⟨n, _, hn⟩ := ht
  have hd := s.signed_difference_on_open_cell g u n hn
  rw [g.affineReconstruction_cell u n ⟨hn.1.le,hn.2.le⟩]
  cases s
  · refine ⟨t-g.cellTime n-g.dt, ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith [g.cellTime_succ_sub n, hn.1],
        by linarith [g.cellTime_succ_sub n, hn.2, g.dt_pos]⟩
    · simp only [sign, one_smul] at hd
      rw [hd, extension, g.extensionPlus_on_open_cell u n hn, g.forwardSlope_step u n]
      module
  · refine ⟨-(t-g.cellTime n), ?_, ?_⟩
    · rw [abs_neg, abs_of_pos (sub_pos.mpr hn.1)]
      linarith [g.cellTime_succ_sub n, hn.2]
    · simp only [sign, neg_one_smul] at hd
      rw [neg_smul, ← smul_neg, hd, extension, g.extensionMinus_on_open_cell u n hn]
      module

/-- No regularity of p is required for this pointwise, same-time comparison. -/
theorem affine_defect_seminorm_ae (p : ℝ → Seminorm ℝ H) (u : g.Sequence H) :
    ∀ᵐ t ∂g.timeMeasure,
      p t (g.affineReconstruction u t - s.extension g u t) ≤
        g.dt * p t (s.extension g (s.difference g u) t) := by
  filter_upwards [s.affine_defect_scalar_ae g u] with t ht
  obtain ⟨c,hc,he⟩ := ht
  rw [he, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (apply_nonneg _ _)

end Papers.arxiv_2610_02983.Orientation
