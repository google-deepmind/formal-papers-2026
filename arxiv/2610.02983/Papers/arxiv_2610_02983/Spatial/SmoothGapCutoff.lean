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

public import Papers.arxiv_2610_02983.Spatial.WeakScalarChainRule
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A genuine smooth scalar cutoff separates zero from values with a fixed
positive absolute gap. Its derivative vanishes on both parts of that range. -/
public noncomputable section

open Filter Metric
open scoped Topology ContDiff NNReal
namespace Papers.arxiv_2610_02983

theorem exists_smooth_gap_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ → ℝ) (M : ℝ≥0), ContDiff ℝ ∞ η ∧ LipschitzWith M η ∧
      η 0=0 ∧ deriv η 0=0 ∧ ∀ t, δ ≤ |t| → η t=1 ∧ deriv η t=0 := by
  let b : ContDiffBump (0:ℝ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    (b.contDiff : ContDiff ℝ ∞ b) (by simp)
  let η := fun t => 1-b t
  have hη : ContDiff ℝ ∞ η := contDiff_const.sub b.contDiff
  have hL : LipschitzWith M η := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [η,dist_eq_norm,show (1-b x)-(1-b y)=-(b x-b y) by ring,norm_neg]
        using hM.dist_le_mul x y
  have hnear : η =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) :=
    b.eventuallyEq_one.mono fun t ht => by dsimp only [η]; rw [ht]; simp
  refine ⟨η,M,hη,hL,hnear.eq_of_nhds,?_,?_⟩
  · rw [hnear.deriv_eq,deriv_const]
  · intro t ht
    have hnot : t ∉ tsupport (b : ℝ → ℝ) := by
      rw [b.tsupport_eq,mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      change ¬ |t| ≤ δ/2
      linarith
    have hb0 : b =ᶠ[𝓝 t] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have he : η =ᶠ[𝓝 t] (fun _ => 1) :=
      hb0.mono fun y hy => by dsimp only [η]; rw [hy]; simp only [sub_zero]
    exact ⟨he.eq_of_nhds,by rw [he.deriv_eq,deriv_const]⟩

end Papers.arxiv_2610_02983
