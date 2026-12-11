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

public import Papers.arxiv_2610_02983.Control.PhysicalHUM
public import Papers.arxiv_2610_02983.Control.PhysicalRefinement

/-! The physical terminal penalty in the square-root null-controllability estimate. -/
public noncomputable section

open Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2610_02983.Physical

/-- Squared terminal observability remainder at the physical space-time mesh scale. -/
@[expose] def physicalNullPenalty (κ d₀ h dt : ℝ) : ℝ :=
  Real.exp (-2 * d₀ * physicalMeshScale κ h dt)

/-- The terminal control error decays at the square root of the observability penalty. -/
theorem sqrt_physicalNullPenalty (κ d₀ h dt : ℝ) :
    Real.sqrt (physicalNullPenalty κ d₀ h dt) = Real.exp (-d₀ * physicalMeshScale κ h dt) := by
  rw [physicalNullPenalty, ← Real.exp_half]
  congr 1
  ring

/-- The penalty tends to zero under independent spatial and temporal refinement. -/
theorem physicalNullPenalty_tendsto_zero {κ d₀ : ℝ} (hκ : 0 < κ) (hd : 0 < d₀)
    (h dt : ℕ → ℝ) (hh : ∀ n, 0 < h n) (ht : ∀ n, 0 < dt n)
    (hlim : Tendsto h atTop (𝓝 0)) (tlim : Tendsto dt atTop (𝓝 0)) :
    Tendsto (fun n => physicalNullPenalty κ d₀ (h n) (dt n)) atTop (𝓝 0) := by
  have hs := physicalMeshScale_tendsto_atTop hκ h dt hh ht hlim tlim
  exact Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (show -2 * d₀ < 0 by linarith))

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

/-- The physical relaxed observation estimate constructs an actual control with uniform cost
and the square-root terminal remainder of Remark 7.2. -/
theorem physical_control_with_null_penalty
    (κ d₀ h dt M C : ℝ) (ht : 0 < dt) (hsmall : dt * M ≤ 1 / 2) (hC : 0 ≤ C)
    (L : Fin N → X →ₗ[ℝ] X) (hL : ∀ i x, -M * ‖x‖ ^ 2 ≤ inner ℝ (L i x) x)
    (hs : ∀ i, (L i).IsSymmetric) (B : U →L[ℝ] X)
    (hobs : ∀ p : Fin (N + 1) → X, Adjoint dt L p →
      ‖p 0‖ ^ 2 ≤ C * (dt * (∑ i : Fin N, ‖B.adjoint (p i.castSucc)‖ ^ 2) +
        physicalNullPenalty κ d₀ h dt * ‖p (Fin.last N)‖ ^ 2)) (y₀ : X) :
    ∃ u : Fin N → U, ∃ y : Fin (N + 1) → X,
      y 0 = y₀ ∧ Forward dt L (fun i => B (u i)) y ∧
      controlNorm dt u ≤ Real.sqrt C * ‖y₀‖ ∧
      ‖y (Fin.last N)‖ ≤ Real.sqrt (physicalNullPenalty κ d₀ h dt) * Real.sqrt C * ‖y₀‖ := by
  have hp : 0 < physicalNullPenalty κ d₀ h dt := Real.exp_pos _
  apply physical_hum_control dt M ht.le hsmall L hL B ht hs _ C (Real.sqrt_pos.mpr hp) hC _ y₀
  simpa only [Real.sq_sqrt hp.le] using hobs

end Papers.arxiv_2610_02983.Physical
