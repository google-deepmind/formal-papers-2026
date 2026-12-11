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

public import Papers.arxiv_2610_02983.Control.TensorAdjointPairing

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Papers.arxiv_2610_02983

theorem HasWeakTimeDerivative.of_injective_map_integral
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : TimeGrid} {u du : ℝ → H}
    (hu : MemLp u 2 g.timeMeasure) (hdu : MemLp du 2 g.timeMeasure)
    (L : H →L[ℝ] F) (hL : Function.Injective L)
    (hw : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 g.period →
      (∫ t, deriv φ t • L (u t) ∂g.timeMeasure) = -(∫ t, φ t • L (du t) ∂g.timeMeasure)) :
    HasWeakTimeDerivative g u du := by
  intro φ hφ hc hs
  have hiu : Integrable (fun t => deriv φ t • u t) g.timeMeasure :=
    memLp_one_iff_integrable.mp ((g.memLp_of_continuousOn (hφ.continuous_deriv
        (by simp)).continuousOn).smul hu)
  have hid : Integrable (fun t => φ t • du t) g.timeMeasure :=
    memLp_one_iff_integrable.mp ((g.memLp_of_continuousOn hφ.continuous.continuousOn).smul hdu)
  apply hL
  rw [_root_.map_neg,← L.integral_comp_comm hiu,← L.integral_comp_comm hid]
  simpa only [_root_.map_smul] using hw φ hφ hc hs

end Papers.arxiv_2610_02983
