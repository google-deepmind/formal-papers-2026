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

public import Papers.arxiv_2610_02983.Transfer.ScaleSmallness

/-! Approximation and stiffness error scales for the stretched Cartesian heat scheme. -/

public noncomputable section

namespace Papers.arxiv_2610_02983.StretchedCartesian

/-- The energy, mass and stiffness scales with independent, mesh-uniform constants. -/
@[expose] def heatErrorScales (Ca Cs h : ℝ) (ha : 0 ≤ Ca) (hs : 0 ≤ Cs) (hh : 0 ≤ h) :
    ErrorScales where
  aE := Ca * h
  a₀ := Ca * h ^ 2
  ηA := Cs * h ^ 2
  aE_nonneg := mul_nonneg ha hh
  a₀_nonneg := mul_nonneg ha (sq_nonneg h)
  ηA_nonneg := mul_nonneg hs (sq_nonneg h)

/-- The same mesh-independent upper constant supplies both orders in Corollary 2.3. -/
theorem heatErrorScales_orders (Ca Cs h : ℝ) (ha : 0 ≤ Ca) (hs : 0 ≤ Cs) (hh : 0 ≤ h) :
    let e := heatErrorScales Ca Cs h ha hs hh
    e.aE ≤ (Ca + Cs) * h ^ CarlemanExponents.heat.m ∧
      e.a₀ + e.ηA ≤ (Ca + Cs) * h ^ (2 * CarlemanExponents.heat.m) := by
  simp only [heatErrorScales, CarlemanExponents.heat, pow_one, Nat.mul_one]
  refine ⟨mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) hh, ?_⟩
  rw [add_mul]

/-- For a quadratic stiffness defect and independent temporal refinement, the heat
exponents control the two residual budgets as well as the space and time restrictions.
All three cutoffs precede the grid and the maximal weight. -/
theorem heat_scale_smallness (Ca Cs δx δt ηstar cStar : ℝ) (ha : 0 ≤ Ca) (hs : 0 ≤ Cs)
    (hx : 0 < δx) (ht : 0 < δt) (hη : 0 < ηstar) (hc : 0 < cStar) :
    ∃ κ h0 Δ0 : ℝ, 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧
      ∀ (g : TimeGrid) (h Q : ℝ) (hh : 0 < h), h ≤ h0 → g.dt ≤ Δ0 → 1 ≤ Q →
      Q ≤ κ * min (h ^ (-(4 / 5 : ℝ))) (g.dt ^ (-(2 / 5 : ℝ))) →
      let e := heatErrorScales Ca Cs h ha hs hh.le
      e.aE ≤ 1 ∧ e.ηA ≤ ηstar ∧ h * Q ≤ δx ∧ g.dt * Q ^ 2 ≤ δt ∧
        e.loadDefect g CarlemanExponents.heat Q ≤ 1 ∧
        e.stateDefect g CarlemanExponents.heat Q ≤ cStar := by
  obtain ⟨κ, h0, Δ0, hκ, hh0, hh1, hΔ0, hΔ1, H⟩ :=
    exists_scale_smallness CarlemanExponents.heat (Ca + Cs) δx δt ηstar cStar
      (add_nonneg ha hs) hx ht hη hc
  refine ⟨κ, h0, Δ0, hκ, hh0, hh1, hΔ0, hΔ1, ?_⟩
  intro g h Q hh hh0' hdt hQ hscale
  have horder := heatErrorScales_orders Ca Cs h ha hs hh.le
  apply H g h Q (heatErrorScales Ca Cs h ha hs hh.le) hh hh0' hdt hQ _ horder.1 horder.2
  simpa only [CarlemanExponents.heat_scale_exponents.2.2.2.2.1,
    CarlemanExponents.heat_scale_exponents.2.2.2.2.2] using hscale

end Papers.arxiv_2610_02983.StretchedCartesian
