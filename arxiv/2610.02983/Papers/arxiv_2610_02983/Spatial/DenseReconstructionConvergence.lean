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

public import Papers.arxiv_2610_02983.Spatial.IsometricReconstructionProjection

/-! Strong convergence of genuine orthogonal reconstruction projections from dense data. -/
public noncomputable section

open Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, InnerProductSpace ℝ (X n)]
  [∀ n, CompleteSpace (X n)] (E : ∀ n, X n →ₗᵢ[ℝ] H)

theorem isometric_reconstruction_residual_bound (n : ℕ) (u : H) :
    ‖u-E n ((E n).toContinuousLinearMap.adjoint u)‖ ≤ ‖u‖ := by
  simpa only [map_zero,sub_zero] using reconstruction_best_approximation (E n) u 0

theorem isometric_reconstruction_tendsto_of_denseRange {D : Type*} (f : D → H)
    (hd : DenseRange f)
    (hf : ∀ v, Tendsto (fun n => ‖f v - E n ((E n).toContinuousLinearMap.adjoint (f v))‖)
      atTop (𝓝 0)) (u : H) :
    Tendsto (fun n => E n ((E n).toContinuousLinearMap.adjoint u)) atTop (𝓝 u) := by
  have hn : Tendsto (fun n => ‖u-E n ((E n).toContinuousLinearMap.adjoint u)‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨v,hv⟩ := hd.exists_dist_lt u (half_pos hε)
    have hsmall := (hf v).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hsmall] with n hn
    let R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H-
      (E n).toContinuousLinearMap.comp (E n).toContinuousLinearMap.adjoint
    have hr z : R z = z-E n ((E n).toContinuousLinearMap.adjoint z) := rfl
    have he : R u = R (u-f v)+R (f v) := by rw [map_sub]; abel
    have hbound : ‖R u‖ ≤ ‖u-f v‖+‖R (f v)‖ := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (isometric_reconstruction_residual_bound E n
          (u-f v)) le_rfl)
    rw [dist_eq_norm] at hv
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    change ‖R u‖ < ε
    rw [hr]
    rw [hr] at hbound
    rw [hr] at hbound
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev] using hn

end Papers.arxiv_2610_02983
