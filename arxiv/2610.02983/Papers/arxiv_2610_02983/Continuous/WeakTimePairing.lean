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

public import Papers.arxiv_2610_02983.Continuous.WeakTimeProduct
public import Papers.arxiv_2610_02983.Continuous.WeakPeriodicUnique
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Periodic integration by parts for arbitrary H-valued weak H¹ paths.
The actual continuous endpoint representatives are used, with no pointwise
operator-domain hypothesis. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem HasWeakTimeDerivative.periodic_pairing {g : TimeGrid} {u du v dv : ℝ → H}
    (hu : HasWeakTimeDerivative g u du) (hv : HasWeakTimeDerivative g v dv)
    (huc : ContinuousOn u (Icc 0 g.period)) (hvc : ContinuousOn v (Icc 0 g.period))
    (hdu : MemLp du 2 g.timeMeasure) (hdv : MemLp dv 2 g.timeMeasure)
    (hup : u 0 = u g.period) (hvp : v 0 = v g.period) :
    (∫ t, inner ℝ (du t) (v t) ∂g.timeMeasure) +
      (∫ t, inner ℝ (u t) (dv t) ∂g.timeMeasure) = 0 := by
  have hACu := hu.absolutelyContinuous huc hdu
  have hACv := hv.absolutelyContinuous hvc hdv
  have hW : AbsolutelyContinuousOnInterval (fun t => innerSL ℝ (u t)) 0 g.period :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval hACu
  have hh := absolutelyContinuous_clm_apply hW hACv
  have hAC : AbsolutelyContinuousOnInterval (fun t => inner ℝ (u t) (v t)) 0 g.period := by
    simpa only [innerSL_apply_apply] using hh
  have he := hAC.integral_deriv_eq_sub
  rw [← g.timeIntegral_eq_intervalIntegral, ← hup, ← hvp, sub_self] at he
  have hd : (fun t => deriv (fun x => inner ℝ (u x) (v x)) t) =ᵐ[g.timeMeasure]
      (fun t => inner ℝ (du t) (v t) + inner ℝ (u t) (dv t)) := by
    filter_upwards [hu.ae_hasDerivAt huc hdu, hv.ae_hasDerivAt hvc hdv] with t h1 h2
    simpa only [add_comm] using (h1.inner ℝ h2).deriv
  rw [integral_congr_ae hd, integral_add
    (integrable_inner_of_memLp hdu (g.memLp_of_continuousOn hvc))
    (integrable_inner_of_memLp (g.memLp_of_continuousOn huc) hdv)] at he
  exact he

end Papers.arxiv_2610_02983
