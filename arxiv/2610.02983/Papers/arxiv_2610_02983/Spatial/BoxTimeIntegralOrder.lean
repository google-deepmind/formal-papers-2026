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

public import Papers.arxiv_2610_02983.Spatial.SmoothBoxTimeIntegral

/-! Order and scalar operations for the actual restricted cylinder integral. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem boxTimeIntegral_const_mul (a b : Fin d → ℝ) (T C : ℝ)
    (f : (ℝ × SpatialCoordinates d) → ℝ) :
    boxTimeIntegral a b T (fun x => C*f x)=C*boxTimeIntegral a b T f :=
  integral_const_mul C f

theorem boxTimeIntegral_mono_on (a b : Fin d → ℝ) (T : ℝ)
    {f g : (ℝ × SpatialCoordinates d) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ t ∈ Icc 0 T, ∀ x ∈ openCoordinateBox a b, f (t, x) ≤ g (t, x)) :
    boxTimeIntegral a b T f ≤ boxTimeIntegral a b T g := by
  have hfi := continuous_box_time_integrable a b T hf
  have hgi := continuous_box_time_integrable a b T hg
  unfold boxTimeIntegral
  rw [Measure.prod_restrict] at hfi hgi ⊢
  exact setIntegral_mono_on hfi hgi
    (measurableSet_Icc.prod (openCoordinateBox_isOpen a b).measurableSet)
    (fun tx hx => hfg tx.1 hx.1 tx.2 hx.2)

end Papers.arxiv_2610_02983
