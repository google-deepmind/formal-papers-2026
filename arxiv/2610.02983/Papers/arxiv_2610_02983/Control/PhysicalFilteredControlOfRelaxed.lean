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

public import Papers.arxiv_2610_02983.Control.FilterPenaltyBound
public import Papers.arxiv_2610_02983.Control.PhysicalControlConclusion

/-! Filtered observation and control with a common terminal budget. -/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983.Physical
variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem physical_filtered_control_of_relaxed (g : TimeGrid) (M θ d S C0 : ℝ)
    (hM : 0 ≤ M) (hsmall : g.dt * M ≤ 1 / 2) (hC : 1 ≤ C0)
    (A : X →L[ℝ] X) (hAs : A.IsSymmetric) (hA : ∀ x, 0 ≤ inner ℝ (A x) x)
    (V : Fin g.steps → X →L[ℝ] X) (hVs : ∀ i, (V i).IsSymmetric) (hV : ∀ i, ‖V i‖ ≤ M)
    (B : U →L[ℝ] X)
    (hobs : ∀ p : Fin (g.steps + 1) → X, AdjointEquation g.dt (fun i => A + V i) p →
      ‖p 0‖ ^ 2 ≤ C0 * ((g.dt*∑ i : Fin g.steps, ‖B.adjoint (p i.castSucc)‖ ^ 2)+
        Real.exp (-2 * d * S) * ‖p (Fin.last g.steps)‖ ^ 2))
    (F : Submodule ℝ X) (hΛ : g.period * filterRayleigh A F ≤ θ * d * S)
    (hgap : M * g.period + M ^ 2 * g.period ^ 2/2 + Real.log (4 * C0)/2 ≤ (1-θ) * d * S)
    (hbudget : 2 * (filterTerminalFactor g.period M)^2 ≤ C0) :
    PhysicalFilteredObservationControl g (fun i => A + V i) B C0 θ d S F := by
  refine ⟨filtered_observation_of_relaxed g M θ d S C0 hM hsmall hC A hAs hA V hVs hV
    B hobs F hΛ hgap, ?_⟩
  intro y0
  obtain ⟨u,y,hy0,hy,hu,hproj,hterm⟩ := filtered_control_of_relaxed g M θ d S C0 hM hsmall hC
    A hAs hA V hVs hV B hobs F hΛ hgap y0
  refine ⟨u,y,hy0,hy,hu,hproj,?_⟩
  have hpen := filter_penalty_decay g.period M (filterRayleigh A F) θ d S g.period_pos.le hM
    (filterRayleigh_nonneg A hA F) hΛ
  have h1 := mul_le_mul_of_nonneg_right hpen
    (mul_nonneg (Real.sqrt_nonneg (2*C0)) (norm_nonneg y0))
  have h2 := mul_le_mul_of_nonneg_right
    (filter_terminal_constant_budget g.period M C0 (zero_le_one.trans hC) hbudget)
    (mul_nonneg (Real.exp_pos (-(1-θ)*d*S)).le (norm_nonneg y0))
  change Real.sqrt (2*C0) *
    (Real.sqrt (1+2*(Real.exp (2*M*g.period))^2)*Real.exp (M*g.period+M^2*g.period^2/2)) *
    (Real.exp (-(1-θ)*d*S)*‖y0‖) ≤ _ at h2
  nlinarith only [hterm,h1,h2]

end Papers.arxiv_2610_02983.Physical
