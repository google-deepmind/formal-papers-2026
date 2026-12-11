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

public import Papers.arxiv_2610_02983.Control.PhysicalQClass
public import Papers.arxiv_2610_02983.Weights.IntervalQClass
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The actual physical weight satisfies the original interval class,
   including both derivative traces. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983

theorem smooth_interval_derivatives {q : ℝ → ℝ} (hq : ContDiff ℝ ⊤ q)
    {T : ℝ} (hT : 0 < T) :
    ∀ t ∈ Icc 0 T, derivWithin q (Icc 0 T) t=deriv q t ∧
      derivWithin (derivWithin q (Icc 0 T)) (Icc 0 T) t=deriv (deriv q) t := by
  have hd : EqOn (derivWithin q (Icc 0 T)) (deriv q) (Icc 0 T) := by
    intro t ht
    exact ((hq.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hdq : ContDiff ℝ ⊤ (deriv q) := hq.deriv'
  intro t ht
  refine ⟨hd ht,?_⟩
  rw [derivWithin_congr hd (hd ht)]
  exact ((hdq.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hT t ht)

namespace Physical

theorem PhysicalQClass.toInterval {w : TimeWeight} {g : TimeGrid} {β qc : ℝ}
    (h : PhysicalQClass w g.period β qc) : IntervalQClass w.q g.period β qc := by
  have hd := smooth_interval_derivatives h.smooth g.period_pos
  have h0 : (0:ℝ) ∈ Icc 0 g.period := ⟨le_rfl,g.period_pos.le⟩
  have hT : g.period ∈ Icc 0 g.period := ⟨g.period_pos.le,le_rfl⟩
  refine ⟨h.beta_pos,h.qc_ge_one,(h.smooth.of_le (by norm_num)).contDiffOn,
    fun t _ => h.lower t,?_,?_,h.endpoint,?_,?_⟩
  · intro t ht
    rw [(hd t ht).1]
    exact h.first_bound t
  · intro t ht
    rw [(hd t ht).2]
    exact h.second_bound t
  · rw [(hd 0 h0).1,(hd g.period hT).1]
    exact h.first_endpoint
  · rw [(hd 0 h0).2,(hd g.period hT).2]
    exact h.second_endpoint

end Physical
end Papers.arxiv_2610_02983
