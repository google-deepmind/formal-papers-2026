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

public import Papers.arxiv_2610_02983.Control.DirichletTimeEndpoints
public import Papers.arxiv_2610_02983.Control.DirichletDualTimeDerivative

/-! The same original energy state solves the actual dual equation and has a continuous null-control
   trace. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Papers.arxiv_2610_02983
open scoped ContDiff in
/-- The actual energy state has a closed-interval H trace and solves the original V'-valued
   null-control equation. -/
@[expose]
def DirichletNullControlState {d : ℕ} (T : ℝ) (S : Set (SpatialCoordinates d))
    (hS : IsOpen S) [IsFiniteMeasure (volume.restrict S)]
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)))
    (y0 : Lp ℝ 2 (volume.restrict S))
    (Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)))
    (U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))) : Prop :=
  ∃ q : ℝ → Lp ℝ 2 (volume.restrict S), ContinuousOn q (Icc 0 T) ∧
    q =ᵐ[volume.restrict (Ioc 0 T)] (fun t => dirichletStateValue S (Y t)) ∧
    q 0=y0 ∧ q T=0 ∧
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t, deriv φ t • dirichletPivotDual S hS (Y t) ∂(volume.restrict (Ioc 0 T)))=
        -(∫ t, φ t • dirichletDualTimeLoadOfSFinite T hS
            (@instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite (volume.restrict S)))
            b Y U t ∂(volume.restrict (Ioc 0 T)))

theorem FiniteDirichletControlIdentity.null_control_state
    {d : ℕ} {S : Set (SpatialCoordinates d)} {T : ℝ}
    (hTpos : 0 < T) (hS : IsOpen S) [IsFiniteMeasure (volume.restrict S)]
    {b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))}
    {y0 : Lp ℝ 2 (volume.restrict S)}
    {Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))}
    {U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))}
    (hid : FiniteDirichletControlIdentity T S b y0 Y U) :
    DirichletNullControlState T S hS b y0 Y U := by
  obtain ⟨q,hc,hq,h0,hT⟩ := hid.continuous_H_trace hTpos hS
  exact ⟨q,hc,hq,h0,hT,hid.dual_weak_time_derivative hTpos hS⟩

end Papers.arxiv_2610_02983
