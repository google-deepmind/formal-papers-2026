/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.StationaryAssumptions
public import Papers.arxiv_2604_00681.TorusEllipticFourier

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quadratic & Logarithmic Stationary MFG Regularization and First-Order Estimates (`Section 5`)

This module formalizes Problem 3 (`\label{Qproblem}`, `\eqref{QMFG}`), Problem 4
(`\label{Qproblem-log}`, `\eqref{QMFG-log}`), the regularized system `\eqref{Rmfg}` with smooth
monotone singular penalization `\eqref{eq:defbeta}`, Remark 5.2 (`\label{rem:entropy}`,
`\eqref{entropy}`), smooth periodic torus calculus helpers, and Lemma 5.3 (`\label{Lemma:FOE}`)
from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

Lemma 5.4 (`\label{Lemma:SOE}`) and Corollary 5.6 (`\label{cor1}`) are in
`QuadraticEstimates.lean`.

## Main declarations

* `QuadraticProblem`, `IsQuadraticWeakSol`, `IsQuadraticStrongSol`: Problem 3 (`\eqref{QMFG}`).
* `LogQuadraticProblem`, `LogQuadraticProblem.toQuadratic`: Problem 4 (`\eqref{QMFG-log}`).
* `IsAdmissiblePenalty`, `betaSigma`, `isAdmissiblePenalty_betaSigma`: penalization
  `\eqref{eq:defbeta}` and its smooth constructive realization via `Real.smoothTransition`.
* `IsRegularizedClassicalSol`: classical solutions of `\eqref{Rmfg}`.
* `entropy_inequality`: pointwise and integrated entropy inequality (`\eqref{entropy}`).
* `lemma_5_3_first_order_estimates`: uniform `σ`-independent first-order bounds
  (`\label{Lemma:FOE}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Problem 3 (`Qproblem`), Problem 4 (`Qproblem-log`), and Solution Notions -/

section QuadraticProblems

/-- **Problem 3 (`\label{Qproblem}`)**: stationary quadratic MFG data `(𝔼, a, b, F)` on `𝕋^d`
with `a ∈ C^2_per` strictly positive, `b ∈ C^1_per`, and `F ∈ C^∞(𝕋^d × 𝔼)` strictly increasing
in its second variable. -/
structure QuadraticProblem (d : ℕ) where
  /-- Admissible density domain (`(0, ∞)` or `[0, ∞)`). -/
  E : DensityDomain
  /-- Periodic scalar diffusion coefficient `a : 𝕋^d → ℝ`. -/
  a : Euc d → ℝ
  /-- Periodic drift coefficient `b : 𝕋^d → ℝ^d`. -/
  b : Euc d → Euc d
  /-- Spatially periodic coupling nonlinearity `F(x, m)`. -/
  F : Euc d → ℝ → ℝ
  ha : IsPeriodicContDiff 2 a
  ha_pos : ∀ x : Euc d, 0 < a x
  hb : IsPeriodicContDiff 1 b
  hF_cd : ContDiffOn ℝ ∞ (fun q : Euc d × ℝ ↦ F q.1 q.2) (Set.univ ×ˢ E.set)
  hF_per : ∀ (x : Euc d) (s : ℝ) (k : Fin d → ℤ), F (x + intVec k) s = F x s
  hF_mono : ∀ (x : Euc d) (s₁ s₂ : ℝ),
    s₁ ∈ E.set → s₂ ∈ E.set → s₁ < s₂ → F x s₁ < F x s₂

namespace QuadraticProblem

/-- Coupling derivative `D_m F(x, s)` with respect to the density variable `s`. -/
@[expose] def derivM {d : ℕ} (P : QuadraticProblem d) (x : Euc d) (s : ℝ) : ℝ :=
  deriv (P.F x) s

lemma differentiableAt_F_of_pos {d : ℕ} (P : QuadraticProblem d) (x : Euc d)
    {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ (P.F x) s := by
  have hsub : (Set.univ : Set (Euc d)) ×ˢ Ioi (0 : ℝ) ⊆ Set.univ ×ˢ P.E.set := by
    intro ⟨y, t⟩ ⟨_, ht⟩
    refine ⟨trivial, ?_⟩
    cases P.E
    · exact ht
    · exact ht.le
  have hopen : IsOpen ((Set.univ : Set (Euc d)) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hnhds : (Set.univ : Set (Euc d)) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (x, s) :=
    hopen.mem_nhds ⟨Set.mem_univ x, hs⟩
  have hcd : ContDiffAt ℝ ∞ (fun q : Euc d × ℝ ↦ P.F q.1 q.2) (x, s) :=
    (P.hF_cd.mono hsub).contDiffAt hnhds
  exact (ContDiffAt.differentiableAt hcd (by simp)).comp s
    ((differentiableAt_const x).prodMk differentiableAt_id)

theorem derivM_nonneg_of_pos {d : ℕ} (P : QuadraticProblem d) (x : Euc d)
    {s : ℝ} (hs : 0 < s) : 0 ≤ P.derivM x s := by
  have hd := P.differentiableAt_F_of_pos x hs
  have hmem : ∀ {t : ℝ}, 0 < t → t ∈ P.E.set := fun ht ↦ by
    cases P.E
    · exact ht
    · exact ht.le
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.mem_nhds hs),
    self_mem_nhdsWithin] with h hh hne
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (P.hF_mono x h s (hmem hh) (hmem hs) hlt).le)
      (sub_nonpos.mpr hlt.le)
  · exact div_nonneg
      (sub_nonneg.mpr (P.hF_mono x s h (hmem hs) (hmem hh) hgt).le)
      (sub_nonneg.mpr hgt.le)

end QuadraticProblem

/-- Weak solution `(m_t, u_t) ∈ L^r(𝕋^d) × W^{1,γ}(𝕋^d)` to Problem 3 (`\eqref{QMFG}`). -/
@[expose] def IsQuadraticWeakSol {d : ℕ} (P : QuadraticProblem d) (r γ : ℝ)
    (m_t u_t : Euc d → ℝ) : Prop :=
  MemLp m_t (ENNReal.ofReal r) (torusMeasure d) ∧
  MemPeriodicW1p (ENNReal.ofReal γ) u_t ∧
  (∀ᵐ x ∂torusMeasure d, 0 ≤ m_t x) ∧
  ∀ (η v : Euc d → ℝ),
    IsPeriodicContDiff ∞ η →
    (∀ x : Euc d, η x ∈ P.E.set) →
    IsPeriodicContDiff ∞ v →
    0 ≤ ∫ x in unitCube d,
      ((η x - m_t x) * (-v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x -
          ⟪P.b x, ∇ v x⟫_ℝ - ‖∇ v x‖ ^ 2 / 2 + P.F x (η x)) +
        (v x - u_t x) * (η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
          spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x))

/-- Strong solution `(m, u) ∈ W^{1,r₁}(𝕋^d) × W^{1,γ₁}(𝕋^d)` to Problem 3 (`\eqref{QMFG}`)
in `𝒟'(𝕋^d)`. -/
@[expose] def IsQuadraticStrongSol {d : ℕ} (P : QuadraticProblem d) (r₁ γ₁ : ℝ≥0∞)
    (m u : Euc d → ℝ) : Prop :=
  MemPeriodicW1p r₁ m ∧
  MemPeriodicW1p γ₁ u ∧
  (∀ᵐ x ∂torusMeasure d, m x ∈ P.E.set) ∧
  Integrable (fun x ↦ P.F x (m x)) (torusMeasure d) ∧
  Integrable (fun x ↦ ‖periodicWeakGrad u x‖ ^ 2) (torusMeasure d) ∧
  Integrable (fun x ↦ m x • periodicWeakGrad u x) (torusMeasure d) ∧
  (∀ φ : Euc d → ℝ, IsPeriodicContDiff ∞ φ →
    ∫ x in unitCube d, (-u x * φ x - ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ -
      (⟪P.b x, periodicWeakGrad u x⟫_ℝ + ‖periodicWeakGrad u x‖ ^ 2 / 2 -
        P.F x (m x)) * φ x) = 0) ∧
  (∀ ψ : Euc d → ℝ, IsPeriodicContDiff ∞ ψ →
    ∫ x in unitCube d, ((m x - 1) * ψ x +
      ⟪P.a x • periodicWeakGrad m x + m x • P.b x +
        m x • periodicWeakGrad u x, ∇ ψ x⟫_ℝ) = 0)

/-- **Problem 4 (`\label{Qproblem-log}`)**: stationary quadratic MFG with logarithmic coupling
`F(x, m) = -V(x) + log m`, smooth data `(a, b, V) ∈ C^∞_per`, and `min a > 0`. -/
structure LogQuadraticProblem (d : ℕ) where
  /-- Smooth periodic diffusion coefficient `a : 𝕋^d → ℝ`. -/
  a : Euc d → ℝ
  /-- Smooth periodic drift coefficient `b : 𝕋^d → ℝ^d`. -/
  b : Euc d → Euc d
  /-- Smooth periodic potential `V : 𝕋^d → ℝ`. -/
  V : Euc d → ℝ
  ha : IsPeriodicContDiff ∞ a
  ha_pos : ∀ x : Euc d, 0 < a x
  hb : IsPeriodicContDiff ∞ b
  hV : IsPeriodicContDiff ∞ V

/-- View a `LogQuadraticProblem` as a `QuadraticProblem` with `E = .pos` and
`F(x, s) = -V(x) + log s`. -/
@[expose] def LogQuadraticProblem.toQuadratic {d : ℕ} (P : LogQuadraticProblem d) :
    QuadraticProblem d where
  E := .pos
  a := P.a
  b := P.b
  F x s := -P.V x + Real.log s
  ha := P.ha.of_le (WithTop.coe_le_coe.mpr le_top)
  ha_pos := P.ha_pos
  hb := P.hb.of_le (WithTop.coe_le_coe.mpr le_top)
  hF_cd := by
    have hV_cd : ContDiffOn ℝ ∞ (fun q : Euc d × ℝ ↦ -P.V q.1) (Set.univ ×ˢ Ioi 0) :=
      (P.hV.1.comp contDiff_fst).neg.contDiffOn
    have hlog_cd : ContDiffOn ℝ ∞ (fun q : Euc d × ℝ ↦ Real.log q.2) (Set.univ ×ˢ Ioi 0) :=
      contDiff_snd.contDiffOn.log fun q hq ↦ hq.2.ne'
    simpa [DensityDomain.set] using hV_cd.add hlog_cd
  hF_per x s k := by simp [P.hV.2 x k]
  hF_mono x s₁ s₂ hs₁ hs₂ hlt := by
    have h1 : 0 < s₁ := by simpa using hs₁
    linarith [Real.log_lt_log h1 hlt]

@[simp] theorem LogQuadraticProblem.toQuadratic_E {d : ℕ} (P : LogQuadraticProblem d) :
    P.toQuadratic.E = .pos := rfl
@[simp] theorem LogQuadraticProblem.toQuadratic_a {d : ℕ} (P : LogQuadraticProblem d) :
    P.toQuadratic.a = P.a := rfl
@[simp] theorem LogQuadraticProblem.toQuadratic_b {d : ℕ} (P : LogQuadraticProblem d) :
    P.toQuadratic.b = P.b := rfl
@[simp] theorem LogQuadraticProblem.toQuadratic_F {d : ℕ} (P : LogQuadraticProblem d)
    (x : Euc d) (s : ℝ) : P.toQuadratic.F x s = -P.V x + Real.log s := rfl

theorem LogQuadraticProblem.toQuadratic_derivM {d : ℕ} (P : LogQuadraticProblem d)
    (x : Euc d) {s : ℝ} (hs : 0 < s) :
    P.toQuadratic.derivM x s = s⁻¹ := by
  have hd : HasDerivAt (fun t ↦ -P.V x + Real.log t) s⁻¹ s := by
    simpa only [zero_add] using
      (hasDerivAt_const s (-P.V x)).fun_add (Real.hasDerivAt_log hs.ne')
  exact hd.deriv

end QuadraticProblems

/-! ### 2. Admissible Regularized Penalization `β_σ` (`\eqref{eq:defbeta}`) -/

section Penalization

/-- Admissible smooth monotone penalization `β : (0, ∞) → (-∞, 0]` for `\eqref{Rmfg}` matching
`\eqref{eq:defbeta}`: `β(s) = -s^{-q}` on `(0, σ/2]` and `β(s) = 0` on `[σ, ∞)`. -/
@[expose] def IsAdmissiblePenalty (σ q : ℝ) (β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ β (Ioi 0) ∧
  (∀ s > 0, β s ≤ 0) ∧
  (∀ s > 0, 0 ≤ deriv β s) ∧
  (∀ s, 0 < s → s ≤ σ / 2 → β s = -s ^ (-q)) ∧
  (∀ s, σ ≤ s → β s = 0)

theorem IsAdmissiblePenalty.monotoneOn {σ q : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissiblePenalty σ q β) : MonotoneOn β (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hβ.1.continuousOn ?_ ?_
  · rw [interior_Ioi]
    exact hβ.1.differentiableOn (by simp)
  · intro s hs
    rw [interior_Ioi] at hs
    exact hβ.2.2.1 s hs

/-- Constructive smooth monotone realization of `\eqref{eq:defbeta}` using
`Real.smoothTransition`. -/
def betaSigma (σ q s : ℝ) : ℝ :=
  -(1 - Real.smoothTransition ((s - σ / 2) / (σ / 2))) * s ^ (-q)

private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hm : Monotone f)
    (hd : Differentiable ℝ f) (x : ℝ) : 0 ≤ deriv f x := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (hd x).hasDerivAt) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hlt.le)) (sub_nonpos.mpr hlt.le)
  · exact div_nonneg (sub_nonneg.mpr (hm hgt.le)) (sub_nonneg.mpr hgt.le)

theorem isAdmissiblePenalty_betaSigma {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    IsAdmissiblePenalty σ q (betaSigma σ q) := by
  let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - σ / 2) / (σ / 2))
  have hg_cd : ContDiff ℝ ∞ g :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).div_const _)
  have hg_mono : Monotone g := fun x y hxy ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy _)
      (by positivity))
  have hg_d : Differentiable ℝ g := hg_cd.differentiable (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ((contDiff_const.sub hg_cd).neg.contDiffOn).mul ?_
    exact contDiffOn_id.rpow_const_of_ne fun s hs ↦ hs.ne'
  · intro s hs
    have h1 : 0 ≤ 1 - g s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h2 : 0 ≤ s ^ (-q) := (Real.rpow_pos_of_pos hs (-q)).le
    dsimp only [betaSigma, g]
    rw [show -(1 - g s) * s ^ (-q) = -((1 - g s) * s ^ (-q)) by ring]
    exact neg_nonpos.mpr (mul_nonneg h1 h2)
  · intro s hs
    have hfun : betaSigma σ q = fun t ↦ (g t - 1) * t ^ (-q) := funext fun t ↦ by
      dsimp only [betaSigma, g]; ring
    have hg1 : HasDerivAt (fun t ↦ g t - 1) (deriv g s) s := by
      simpa using (hg_d s).hasDerivAt.sub_const 1
    have hr : HasDerivAt (fun t ↦ t ^ (-q)) ((-q) * s ^ (-q - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    rw [hfun, (hg1.fun_mul hr).deriv]
    have hdg : 0 ≤ deriv g s := deriv_nonneg_of_monotone hg_mono hg_d s
    have hg_le1 : g s - 1 ≤ 0 := sub_nonpos.mpr (Real.smoothTransition.le_one _)
    have hr_nn : 0 ≤ s ^ (-q) := (Real.rpow_pos_of_pos hs (-q)).le
    have hdr_np : (-q) * s ^ (-q - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le)
        (Real.rpow_pos_of_pos hs (-q - 1)).le
    exact add_nonneg (mul_nonneg hdg hr_nn) (mul_nonneg_of_nonpos_of_nonpos hg_le1 hdr_np)
  · intro s hs hle
    have hnp : (s - σ / 2) / (σ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by positivity)
    simp [betaSigma, Real.smoothTransition.zero_of_nonpos hnp]
  · intro s hge
    have h1 : 1 ≤ (s - σ / 2) / (σ / 2) := by
      rw [le_div_iff₀ (by positivity : 0 < σ / 2)]
      linarith
    simp [betaSigma, Real.smoothTransition.one_of_one_le h1]

end Penalization

/-! ### 3. Regularized System `\eqref{Rmfg}` and Entropy Inequality (`\eqref{entropy}`) -/

section RegularizedAndEntropy

/-- Classical periodic solution `(m, u) ∈ C^∞_per(𝕋^d; ℝ⁺) × C^∞_per(𝕋^d)` to `\eqref{Rmfg}`. -/
@[expose] def IsRegularizedClassicalSol {d : ℕ} (P : LogQuadraticProblem d) (k : ℕ)
    (σ : ℝ) (β : ℝ → ℝ) (m u : Euc d → ℝ) : Prop :=
  IsPeriodicContDiff ∞ m ∧
  IsPeriodicContDiff ∞ u ∧
  (∀ x : Euc d, 0 < m x) ∧
  (∀ x : Euc d,
    -u x + spatialDiv (fun y ↦ P.a y • ∇ u y) x - ⟪P.b x, ∇ u x⟫_ℝ - ‖∇ u x‖ ^ 2 / 2 -
      P.V x + σ * (m x + iterLaplacian (2 * k) m x) + β (m x) = -Real.log (m x)) ∧
  (∀ x : Euc d,
    m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x - spatialDiv (fun y ↦ m y • P.b y) x -
      spatialDiv (fun y ↦ m y • ∇ u y) x + σ * (u x + iterLaplacian (2 * k) u x) = 1)

theorem entropy_lower_bound {s : ℝ} (hs : 0 < s) : -Real.exp (-1) ≤ s * Real.log s := by
  have hle := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hs)
  rw [Real.log_div (Real.exp_pos (-1)).ne' hs.ne', Real.log_exp] at hle
  have h1 : -Real.log s ≤ Real.exp (-1) / s := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  rw [mul_div_cancel₀ _ hs.ne'] at h2
  linarith

theorem entropy_pointwise_le {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) :
    s ≤ Real.exp (1 / δ) + δ * Real.exp (-1) + 1 + δ * (s * Real.log s) := by
  let C : ℝ := Real.exp (1 / δ) + δ * Real.exp (-1) + 1
  by_cases hcmp : s ≤ Real.exp (1 / δ)
  · have hlb := mul_le_mul_of_nonneg_left (entropy_lower_bound hs) hδ.le
    have hnn : 0 ≤ δ * Real.exp (-1) + δ * (s * Real.log s) := by linarith
    linarith [hcmp]
  · have hgt : Real.exp (1 / δ) < s := lt_of_not_ge hcmp
    have hlog : 1 / δ < Real.log s := by
      calc 1 / δ = Real.log (Real.exp (1 / δ)) := (Real.log_exp _).symm
        _ < Real.log s := Real.log_lt_log (Real.exp_pos _) hgt
    have hmul : s ≤ δ * (s * Real.log s) := by
      have h1 := mul_le_mul_of_nonneg_left hlog.le (mul_nonneg hδ.le hs.le)
      calc s = δ * s * (1 / δ) := by field_simp
        _ ≤ δ * s * Real.log s := h1
        _ = δ * (s * Real.log s) := by ring
    have hC_nn : 0 ≤ C := by positivity
    linarith

private lemma isPer_zero_log {d : ℕ} {m : Euc d → ℝ} (hm : IsPeriodicContDiff 0 m)
    (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff 0 (fun x ↦ Real.log (m x)) := by
  refine ⟨contDiff_zero.mpr ?_, fun x k ↦ by simp [hm.2 x k]⟩
  exact continuous_iff_continuousAt.mpr fun x ↦
    (Real.continuousAt_log (hm_pos x).ne').comp hm.1.continuous.continuousAt

/-- **Remark 5.2 (`\label{rem:entropy}`, `\eqref{entropy}`)**: for any `δ > 0`, there exists `C > 0`
independent of `m` such that `max (∫_Q m) (∫_Q log m) ≤ C + δ ∫_Q m log m` for every positive
`m ∈ C^0_per(𝕋^d)`. -/
theorem entropy_inequality {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : Euc d → ℝ}, IsPeriodicContDiff 0 m → (∀ x : Euc d, 0 < m x) →
      max (∫ x in unitCube d, m x) (∫ x in unitCube d, Real.log (m x)) ≤
        C + δ * ∫ x in unitCube d, m x * Real.log (m x) := by
  let C : ℝ := Real.exp (1 / δ) + δ * Real.exp (-1) + 1
  refine ⟨C, by positivity, fun {m} hm hm_pos ↦ ?_⟩
  have hlog_cd : IsPeriodicContDiff 0 (fun x ↦ Real.log (m x)) := isPer_zero_log hm hm_pos
  have hm_int : Integrable m (torusMeasure d) := hm.integrable
  have hlog_int : Integrable (fun x ↦ Real.log (m x)) (torusMeasure d) := hlog_cd.integrable
  have hml_int : Integrable (fun x ↦ m x * Real.log (m x)) (torusMeasure d) :=
    (hm.mul hlog_cd).integrable
  have hrhs_int : Integrable (fun x ↦ C + δ * (m x * Real.log (m x))) (torusMeasure d) :=
    (integrable_const C).add (hml_int.const_mul δ)
  have hrhs_eq : ∫ x in unitCube d, (C + δ * (m x * Real.log (m x))) =
      C + δ * ∫ x in unitCube d, m x * Real.log (m x) := by
    rw [← torusMeasure_eq, integral_add (integrable_const C) (hml_int.const_mul δ),
      integral_const, smul_eq_mul,
      show (torusMeasure d).real Set.univ = 1 from by
        simp [Measure.real, torusMeasure, volume_unitCube],
      one_mul, integral_const_mul, torusMeasure_eq]
  have hm_le : ∫ x in unitCube d, m x ≤ C + δ * ∫ x in unitCube d, m x * Real.log (m x) := by
    rw [← hrhs_eq]
    exact setIntegral_mono_on hm_int hrhs_int (measurableSet_unitCube d) fun x _ ↦
      entropy_pointwise_le hδ (hm_pos x)
  have hlog_le : ∫ x in unitCube d, Real.log (m x) ≤
      C + δ * ∫ x in unitCube d, m x * Real.log (m x) := by
    refine le_trans (setIntegral_mono_on hlog_int hm_int (measurableSet_unitCube d) fun x _ ↦ ?_)
      hm_le
    exact (Real.log_le_sub_one_of_pos (hm_pos x)).trans (by linarith)
  exact max_le hm_le hlog_le

end RegularizedAndEntropy

/-! ### 4. Periodic `C^∞` Differential Calculus & IBP Helpers -/

section SmoothTorusCalculus

theorem isPer_coe {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {f : Euc d → F} (hf : IsPeriodicContDiff ∞ f) :
    IsPeriodicContDiff (n : WithTop ℕ∞) f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

theorem isPer_top_partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc d → F} (hf : IsPeriodicContDiff ∞ f) (i : Fin d) :
    IsPeriodicContDiff ∞ (partialDeriv i f) := by
  refine ⟨?_, hf.2.partialDeriv_periodic i⟩
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right le_rfl
  rw [show partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) from
    funext fun x ↦ partialDeriv_apply i f x]
  exact hfd.clm_apply contDiff_const

theorem isPer_top_gradient {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff ∞ f) :
    IsPeriodicContDiff ∞ (∇ f) := by
  refine ⟨?_, hf.2.gradient_periodic⟩
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right le_rfl
  rw [show ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ f x) from rfl]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap.contDiff.comp hfd

theorem isPer_top_coord {d : ℕ} {g : Euc d → Euc d} (hg : IsPeriodicContDiff ∞ g)
    (i : Fin d) : IsPeriodicContDiff ∞ (fun y ↦ g y i) :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff.comp hg.1,
    fun y k ↦ congrFun (congrArg WithLp.ofLp (hg.2 y k)) i⟩

theorem isPer_top_spatialDiv {d : ℕ} {g : Euc d → Euc d} (hg : IsPeriodicContDiff ∞ g) :
    IsPeriodicContDiff ∞ (spatialDiv g) := by
  refine ⟨?_, hg.2.spatialDiv_periodic⟩
  have hfun : spatialDiv g = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ g y i) x :=
    funext fun x ↦ spatialDiv_apply g x
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ (isPer_top_partialDeriv (isPer_top_coord hg i) i).1

theorem isPer_top_laplacian {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff ∞ f) :
    IsPeriodicContDiff ∞ (Δ f) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right le_rfl
  have hfun : Δ f = fun x ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := funext fun x ↦
    laplacian_eq_sum_partialDeriv (hfd.differentiable (by simp) x)
  rw [hfun]
  refine ⟨ContDiff.sum fun i _ ↦
    (isPer_top_partialDeriv (isPer_top_partialDeriv hf i) i).1, fun x k ↦ ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦
    (isPer_top_partialDeriv (isPer_top_partialDeriv hf i) i).2 x k

theorem isPer_top_iterLaplacian {d : ℕ} :
    ∀ (k : ℕ) {f : Euc d → ℝ}, IsPeriodicContDiff ∞ f →
      IsPeriodicContDiff ∞ (iterLaplacian k f)
  | 0, f, hf => by simpa [iterLaplacian_zero] using hf
  | k + 1, f, hf => by
      rw [iterLaplacian_succ k f]
      exact isPer_top_laplacian (isPer_top_iterLaplacian k hf)

theorem isPer_top_smul_vec {d : ℕ} {c : Euc d → ℝ} {g : Euc d → Euc d}
    (hc : IsPeriodicContDiff ∞ c) (hg : IsPeriodicContDiff ∞ g) :
    IsPeriodicContDiff ∞ (fun y ↦ c y • g y) :=
  ⟨hc.1.smul hg.1, hc.2.comp₂ hg.2 (· • ·)⟩

theorem isPer_top_normSq {d : ℕ} {g : Euc d → Euc d} (hg : IsPeriodicContDiff ∞ g) :
    IsPeriodicContDiff ∞ (fun x ↦ ‖g x‖ ^ 2) := by
  have hfun : (fun x ↦ ‖g x‖ ^ 2) = fun x ↦ ⟪g x, g x⟫_ℝ := funext fun x ↦
    (real_inner_self_eq_norm_sq (g x)).symm
  rw [hfun]
  exact hg.inner hg

theorem isPer_top_log {d : ℕ} {m : Euc d → ℝ} (hm : IsPeriodicContDiff ∞ m)
    (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff ∞ (fun x ↦ Real.log (m x)) :=
  ⟨hm.1.log fun x ↦ (hm_pos x).ne', fun x k ↦ by dsimp only; rw [hm.2 x k]⟩

theorem isPer_top_beta {d : ℕ} {σ q : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissiblePenalty σ q β) {m : Euc d → ℝ} (hm : IsPeriodicContDiff ∞ m)
    (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff ∞ (fun x ↦ β (m x)) :=
  ⟨hβ.1.comp_contDiff hm.1 hm_pos, fun x k ↦ by dsimp only; rw [hm.2 x k]⟩

theorem spatialDiv_smul_eq {d : ℕ} {v : Euc d → ℝ} {g : Euc d → Euc d}
    (hv : Differentiable ℝ v) (hg : Differentiable ℝ g) (x : Euc d) :
    spatialDiv (fun y ↦ v y • g y) x = ⟪∇ v x, g x⟫_ℝ + v x * spatialDiv g x := by
  rw [spatialDiv_apply, spatialDiv_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgi : DifferentiableAt ℝ (fun y ↦ g y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt.comp x (hg x)
  have hfun : (fun y ↦ (v y • g y) i) = fun y ↦ v y * g y i := funext fun y ↦ rfl
  rw [hfun, partialDeriv_fun_mul i (hv x) hgi, gradient_apply_eq_partialDeriv,
    RCLike.inner_apply, conj_trivial]
  ring

theorem integral_add_unitCube {d : ℕ} {f g : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) :
    (∫ x in unitCube d, f x + g x) =
      (∫ x in unitCube d, f x) + (∫ x in unitCube d, g x) := by
  rw [← torusMeasure_eq, integral_add hf hg, torusMeasure_eq]

theorem integral_sub_unitCube {d : ℕ} {f g : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) :
    (∫ x in unitCube d, f x - g x) =
      (∫ x in unitCube d, f x) - (∫ x in unitCube d, g x) := by
  rw [← torusMeasure_eq, integral_sub hf hg, torusMeasure_eq]

theorem integral_const_mul_unitCube {d : ℕ} (c : ℝ) (f : Euc d → ℝ) :
    (∫ x in unitCube d, c * f x) = c * (∫ x in unitCube d, f x) := by
  rw [← torusMeasure_eq, integral_const_mul, torusMeasure_eq]

theorem integral_neg_unitCube {d : ℕ} (f : Euc d → ℝ) :
    (∫ x in unitCube d, -f x) = -(∫ x in unitCube d, f x) := by
  rw [← torusMeasure_eq, integral_neg, torusMeasure_eq]

theorem integral_const_unitCube {d : ℕ} (c : ℝ) :
    (∫ _ in unitCube d, c) = c := by
  rw [← torusMeasure_eq, integral_const, smul_eq_mul,
    show (torusMeasure d).real Set.univ = 1 from by
      simp [Measure.real, torusMeasure, volume_unitCube],
    one_mul]

theorem integral_eq_of_split {d : ℕ} {L R : Euc d → ℝ}
    (hL : Integrable L (torusMeasure d)) (hR : Integrable R (torusMeasure d))
    (h0 : (∫ x in unitCube d, L x - R x) = 0) :
    (∫ x in unitCube d, L x) = (∫ x in unitCube d, R x) := by
  have hsub := integral_sub_unitCube hL hR
  linarith

theorem setIntegral_mono_unitCube {d : ℕ} {f g : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (hle : ∀ x ∈ unitCube d, f x ≤ g x) :
    (∫ x in unitCube d, f x) ≤ (∫ x in unitCube d, g x) :=
  setIntegral_mono_on hf hg (measurableSet_unitCube d) hle

theorem integrable_const_unitCube {d : ℕ} (c : ℝ) :
    Integrable (fun _ : Euc d ↦ c) (torusMeasure d) := by
  have : IsFiniteMeasure (torusMeasure d) := inferInstance
  exact integrable_const c

theorem integral_mul_spatialDiv_eq_neg {d : ℕ} {v : Euc d → ℝ} {g : Euc d → Euc d}
    (hv : IsPeriodicContDiff 1 v) (hg : IsPeriodicContDiff 1 g) :
    (∫ x in unitCube d, v x * spatialDiv g x) = -(∫ x in unitCube d, ⟪∇ v x, g x⟫_ℝ) := by
  have hvg : IsPeriodicContDiff 1 (fun y ↦ v y • g y) :=
    ⟨hv.1.smul hg.1, hv.2.comp₂ hg.2 (· • ·)⟩
  have hdiv0 := integral_spatialDiv_unitCube_eq_zero hvg
  have hsplit : ∀ x, spatialDiv (fun y ↦ v y • g y) x =
      ⟪∇ v x, g x⟫_ℝ + v x * spatialDiv g x :=
    spatialDiv_smul_eq (hv.1.differentiable one_ne_zero) (hg.1.differentiable one_ne_zero)
  have hint1 : Integrable (fun x ↦ ⟪∇ v x, g x⟫_ℝ) (torusMeasure d) :=
    (hv.gradient_of_one.inner (hg.of_le bot_le)).integrable
  have hint2 : Integrable (fun x ↦ v x * spatialDiv g x) (torusMeasure d) := by
    simpa [smul_eq_mul] using
      integrable_smul_periodicContDiff (hv.of_le bot_le).integrable hg.spatialDiv_of_one
  simp_rw [hsplit] at hdiv0
  rw [integral_add_unitCube hint1 hint2] at hdiv0
  linarith

theorem integral_iterLaplacian_eq_zero {d k : ℕ} (hk : 1 ≤ k) {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ∞ f) :
    (∫ x in unitCube d, iterLaplacian k f x) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iterLaplacian_succ m f]
  exact integral_laplacian_unitCube_eq_zero (isPer_coe 2 (isPer_top_iterLaplacian m hf))

theorem integral_iterLaplacian_two_mul {d : ℕ} (k : ℕ) {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff ∞ f) (hg : IsPeriodicContDiff ∞ g) :
    (∫ x in unitCube d, iterLaplacian (2 * k) f x * g x) =
      (∫ x in unitCube d, iterLaplacian k f x * iterLaplacian k g x) := by
  have hadd : iterLaplacian (2 * k) f = iterLaplacian k (iterLaplacian k f) := funext fun x ↦ by
    rw [two_mul, iterLaplacian_add]
  rw [hadd]
  have hf_int : (∫ x in unitCube d, iterLaplacian k (iterLaplacian k f) x * g x) =
      (∫ x in unitCube d, g x * iterLaplacian k (iterLaplacian k f) x) :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
  rw [hf_int]
  exact (integral_mul_iterLaplacian_eq k (isPer_coe (2 * k) hg)
    (isPer_coe (2 * k) (isPer_top_iterLaplacian k hf))).trans
      (setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _)

theorem integral_add_eq_zero {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 0 f) (hg : IsPeriodicContDiff 0 g)
    (hf0 : (∫ x in unitCube d, f x) = 0) (hg0 : (∫ x in unitCube d, g x) = 0) :
    (∫ x in unitCube d, (f x + g x)) = 0 := by
  rw [integral_add_unitCube hf.integrable hg.integrable, hf0, hg0, add_zero]

theorem partialDeriv_sum_eq {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → Euc d → F} (hg : ∀ i ∈ s, Differentiable ℝ (g i)) (j : Fin d) (x : Euc d) :
    partialDeriv j (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, partialDeriv j (g i) x :=
  partialDeriv_sum s j (fun i hi ↦ hg i hi x)

theorem partialDeriv_coord_eq {d : ℕ} {h : Euc d → Euc d} (hh : Differentiable ℝ h)
    (j i : Fin d) (x : Euc d) :
    partialDeriv j h x i = partialDeriv j (fun y ↦ h y i) x := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt.comp x (hh x).hasFDerivAt
  simp only [partialDeriv_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)
    (fderiv ℝ h x (EuclideanSpace.single j 1)) = _
  rw [← ContinuousLinearMap.comp_apply, ← hp.fderiv]
  rfl

theorem partialDeriv_laplacian {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff ∞ f)
    (j : Fin d) : partialDeriv j (Δ f) = Δ (partialDeriv j f) :=
  funext fun x ↦
    partialDeriv_laplacian_eq_laplacian_partialDeriv ((isPer_coe 3 hf).1.contDiffAt (x := x)) j

theorem partialDeriv_iterLaplacian {d : ℕ} :
    ∀ (k : ℕ) {f : Euc d → ℝ}, IsPeriodicContDiff ∞ f → ∀ j : Fin d,
      partialDeriv j (iterLaplacian k f) = iterLaplacian k (partialDeriv j f)
  | 0, f, _, j => by simp [iterLaplacian_zero]
  | k + 1, f, hf, j => by
      rw [iterLaplacian_succ k f, iterLaplacian_succ k (partialDeriv j f),
        partialDeriv_laplacian (isPer_top_iterLaplacian k hf) j,
        partialDeriv_iterLaplacian k hf j]

theorem partialDeriv_spatialDiv {d : ℕ} {g : Euc d → Euc d} (hg : IsPeriodicContDiff ∞ g)
    (j : Fin d) : partialDeriv j (spatialDiv g) = spatialDiv (partialDeriv j g) := by
  funext x
  have hdiv : spatialDiv g = fun y ↦ ∑ i : Fin d, partialDeriv i (fun z ↦ g z i) y :=
    funext fun y ↦ spatialDiv_apply g y
  have hdiv_pd : spatialDiv (partialDeriv j g) x =
      ∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv j g z i) x :=
    spatialDiv_apply (partialDeriv j g) x
  rw [hdiv, hdiv_pd, partialDeriv_sum_eq Finset.univ fun i _ ↦
    (isPer_top_partialDeriv (isPer_top_coord hg i) i).1.differentiable (by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (fun z ↦ partialDeriv j g z i) = partialDeriv j (fun z ↦ g z i) := funext fun z ↦
    partialDeriv_coord_eq (hg.1.differentiable (by simp)) j i z
  rw [hpi]
  exact partialDeriv_comm ((isPer_coe 2 (isPer_top_coord hg i)).1.contDiffAt) j i

theorem partialDeriv_gradient {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff ∞ f)
    (j : Fin d) : partialDeriv j (∇ f) = ∇ (partialDeriv j f) := by
  funext x
  ext i
  rw [partialDeriv_coord_eq ((isPer_top_gradient hf).1.differentiable (by simp)) j i x,
    gradient_apply_eq_partialDeriv,
    show (fun y ↦ ∇ f y i) = partialDeriv i f from funext fun y ↦
      gradient_apply_eq_partialDeriv f y i]
  exact partialDeriv_comm ((isPer_coe 2 hf).1.contDiffAt) j i

theorem differentiable_inner_euc {d : ℕ} {f g : Euc d → Euc d}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun y ↦ ⟪f y, g y⟫_ℝ) := fun y ↦ by
  have hpi : ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ f z i) y := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt.comp y (hf y)
  have hqi : ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ g z i) y := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt.comp y (hg y)
  have hfun : (fun z ↦ ⟪f z, g z⟫_ℝ) = fun z ↦ ∑ i : Fin d, g z i * f z i := funext fun z ↦ by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
  rw [hfun]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hqi i).mul (hpi i)

theorem partialDeriv_inner {d : ℕ} {f g : Euc d → Euc d}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin d) (x : Euc d) :
    partialDeriv j (fun y ↦ ⟪f y, g y⟫_ℝ) x =
      ⟪partialDeriv j f x, g x⟫_ℝ + ⟪f x, partialDeriv j g x⟫_ℝ := by
  have hpi : ∀ i : Fin d, Differentiable ℝ (fun y ↦ f y i) := fun i z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt.comp z (hf z)
  have hqi : ∀ i : Fin d, Differentiable ℝ (fun y ↦ g y i) := fun i z ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt.comp z (hg z)
  have hfun : (fun y ↦ ⟪f y, g y⟫_ℝ) = fun y ↦ ∑ i : Fin d, g y i * f y i := funext fun y ↦ by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
  rw [hfun, partialDeriv_sum Finset.univ j fun i _ ↦ (hqi i x).fun_mul (hpi i x)]
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_fun_mul j (hqi i x) (hpi i x),
    ← partialDeriv_coord_eq hf j i x, ← partialDeriv_coord_eq hg j i x]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem partialDeriv_smul_vec {d : ℕ} {c : Euc d → ℝ} {g : Euc d → Euc d}
    (hc : Differentiable ℝ c) (hg : Differentiable ℝ g) (j : Fin d) (x : Euc d) :
    partialDeriv j (fun y ↦ c y • g y) x =
      partialDeriv j c x • g x + c x • partialDeriv j g x :=
  partialDeriv_fun_smul j (hc x) (hg x)

theorem partialDeriv2_smul_grad {d : ℕ} {c u : Euc d → ℝ}
    (hc : IsPeriodicContDiff ∞ c) (hu : IsPeriodicContDiff ∞ u) (j : Fin d) :
    partialDeriv j (partialDeriv j (fun y ↦ c y • ∇ u y)) =
      fun y ↦ partialDeriv j (partialDeriv j c) y • ∇ u y +
        (2 * partialDeriv j c y) • ∇ (partialDeriv j u) y +
        c y • ∇ (partialDeriv j (partialDeriv j u)) y := by
  have hc0 : Differentiable ℝ c := hc.1.differentiable (by simp)
  have hu1 : Differentiable ℝ (∇ u) := (isPer_top_gradient hu).1.differentiable (by simp)
  have hc1 : IsPeriodicContDiff ∞ (partialDeriv j c) := isPer_top_partialDeriv hc j
  have huj : IsPeriodicContDiff ∞ (partialDeriv j u) := isPer_top_partialDeriv hu j
  have h1 : partialDeriv j (fun y ↦ c y • ∇ u y) =
      fun y ↦ partialDeriv j c y • ∇ u y + c y • ∇ (partialDeriv j u) y := funext fun y ↦ by
    rw [partialDeriv_smul_vec hc0 hu1 j y, partialDeriv_gradient hu j]
  rw [h1]
  funext x
  have hd1 : Differentiable ℝ (fun y ↦ partialDeriv j c y • ∇ u y) :=
    (hc1.1.differentiable (by simp)).smul hu1
  have hd2 : Differentiable ℝ (fun y ↦ c y • ∇ (partialDeriv j u) y) :=
    hc0.smul ((isPer_top_gradient huj).1.differentiable (by simp))
  have hadd := ((hd1 x).hasFDerivAt.fun_add (hd2 x).hasFDerivAt).fderiv
  rw [partialDeriv_apply, hadd, add_apply]
  change partialDeriv j (fun y ↦ partialDeriv j c y • ∇ u y) x +
      partialDeriv j (fun y ↦ c y • ∇ (partialDeriv j u) y) x = _
  rw [partialDeriv_smul_vec (hc1.1.differentiable (by simp)) hu1 j x,
    partialDeriv_smul_vec hc0 ((isPer_top_gradient huj).1.differentiable (by simp)) j x,
    partialDeriv_gradient hu j, partialDeriv_gradient huj j, two_mul, add_smul]
  abel

theorem partialDeriv2_inner_grad {d : ℕ} {b : Euc d → Euc d} {u : Euc d → ℝ}
    (hb : IsPeriodicContDiff ∞ b) (hu : IsPeriodicContDiff ∞ u) (j : Fin d) :
    partialDeriv j (partialDeriv j (fun y ↦ ⟪b y, ∇ u y⟫_ℝ)) =
      fun y ↦ ⟪partialDeriv j (partialDeriv j b) y, ∇ u y⟫_ℝ +
        2 * ⟪partialDeriv j b y, ∇ (partialDeriv j u) y⟫_ℝ +
        ⟪b y, ∇ (partialDeriv j (partialDeriv j u)) y⟫_ℝ := by
  have hb0 : Differentiable ℝ b := hb.1.differentiable (by simp)
  have hu1 : Differentiable ℝ (∇ u) := (isPer_top_gradient hu).1.differentiable (by simp)
  have hbj : IsPeriodicContDiff ∞ (partialDeriv j b) := isPer_top_partialDeriv hb j
  have huj : IsPeriodicContDiff ∞ (partialDeriv j u) := isPer_top_partialDeriv hu j
  have h1 : partialDeriv j (fun y ↦ ⟪b y, ∇ u y⟫_ℝ) =
      fun y ↦ ⟪partialDeriv j b y, ∇ u y⟫_ℝ + ⟪b y, ∇ (partialDeriv j u) y⟫_ℝ := funext fun y ↦ by
    rw [partialDeriv_inner hb0 hu1 j y, partialDeriv_gradient hu j]
  rw [h1]
  funext x
  have hd1 : Differentiable ℝ (fun y ↦ ⟪partialDeriv j b y, ∇ u y⟫_ℝ) :=
    differentiable_inner_euc (hbj.1.differentiable (by simp)) hu1
  have hd2 : Differentiable ℝ (fun y ↦ ⟪b y, ∇ (partialDeriv j u) y⟫_ℝ) :=
    differentiable_inner_euc hb0 ((isPer_top_gradient huj).1.differentiable (by simp))
  have hadd := ((hd1 x).hasFDerivAt.fun_add (hd2 x).hasFDerivAt).fderiv
  rw [partialDeriv_apply, hadd, add_apply]
  change partialDeriv j (fun y ↦ ⟪partialDeriv j b y, ∇ u y⟫_ℝ) x +
      partialDeriv j (fun y ↦ ⟪b y, ∇ (partialDeriv j u) y⟫_ℝ) x = _
  rw [partialDeriv_inner (hbj.1.differentiable (by simp)) hu1 j x,
    partialDeriv_inner hb0 ((isPer_top_gradient huj).1.differentiable (by simp)) j x,
    partialDeriv_gradient hu j, partialDeriv_gradient huj j]
  ring

theorem partialDeriv2_half_normSq_grad {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff ∞ u) (j : Fin d) :
    partialDeriv j (partialDeriv j (fun y ↦ ‖∇ u y‖ ^ 2 / 2)) =
      fun y ↦ ‖∇ (partialDeriv j u) y‖ ^ 2 +
        ⟪∇ u y, ∇ (partialDeriv j (partialDeriv j u)) y⟫_ℝ := by
  have hu1 : IsPeriodicContDiff ∞ (∇ u) := isPer_top_gradient hu
  have huj : IsPeriodicContDiff ∞ (partialDeriv j u) := isPer_top_partialDeriv hu j
  have h1 : partialDeriv j (fun y ↦ ‖∇ u y‖ ^ 2 / 2) =
      fun y ↦ ⟪∇ u y, ∇ (partialDeriv j u) y⟫_ℝ := funext fun y ↦ by
    have hin : partialDeriv j (fun z ↦ ⟪∇ u z, ∇ u z⟫_ℝ) y =
        2 * ⟪∇ u y, ∇ (partialDeriv j u) y⟫_ℝ := by
      rw [partialDeriv_inner (hu1.1.differentiable (by simp)) (hu1.1.differentiable (by simp)) j y,
        partialDeriv_gradient hu j, real_inner_comm (∇ (partialDeriv j u) y)]
      ring
    have hfun : (fun z ↦ ‖∇ u z‖ ^ 2 / 2) = fun z ↦ (2⁻¹ : ℝ) • ⟪∇ u z, ∇ u z⟫_ℝ :=
      funext fun z ↦ by rw [real_inner_self_eq_norm_sq, smul_eq_mul]; ring
    have hd_in : DifferentiableAt ℝ (fun z ↦ ⟪∇ u z, ∇ u z⟫_ℝ) y :=
      differentiable_inner_euc (hu1.1.differentiable (by simp))
        (hu1.1.differentiable (by simp)) y
    rw [hfun, partialDeriv_const_smul j (2⁻¹ : ℝ) hd_in, smul_eq_mul, hin]
    ring
  rw [h1]
  funext x
  rw [partialDeriv_inner (hu1.1.differentiable (by simp))
    ((isPer_top_gradient huj).1.differentiable (by simp)) j x,
    partialDeriv_gradient hu j, partialDeriv_gradient huj j, real_inner_self_eq_norm_sq]

theorem cauchy_schwarz_finset_abs {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i * b i| ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

theorem eLpNorm_two_toReal_le_sqrt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : Euc d → F}
    (hg : MemLp g 2 (torusMeasure d)) {A : ℝ} (hA : 0 ≤ A)
    (hint : (∫ x in unitCube d, ‖g x‖ ^ 2) ≤ A) :
    (eLpNorm g 2 (torusMeasure d)).toReal ≤ Real.sqrt A := by
  let gLp := hg.toLp g
  have hnorm_eq : (eLpNorm g 2 (torusMeasure d)).toReal = ‖gLp‖ := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hg.coeFn_toLp.symm)
  have hsq : ‖gLp‖ ^ 2 = (∫ x in unitCube d, ‖g x‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    change ∫ x, ⟪(gLp : Euc d → F) x, (gLp : Euc d → F) x⟫_ℝ ∂torusMeasure d = _
    simp_rw [real_inner_self_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  rw [hnorm_eq]
  have hn : ‖gLp‖ ^ 2 ≤ A := hsq ▸ hint
  nlinarith [norm_nonneg gLp, Real.sqrt_nonneg A, Real.sq_sqrt hA]

theorem integral_mul_partialDeriv2_eq_neg {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 1 f) (hg : IsPeriodicContDiff 2 g) (j : Fin d) :
    ∫ x in unitCube d, f x * partialDeriv j (partialDeriv j g) x =
      -∫ x in unitCube d, partialDeriv j f x * partialDeriv j g x := by
  have hgj : IsPeriodicContDiff 1 (partialDeriv j g) := by
    refine ⟨?_, hg.2.partialDeriv_periodic j⟩
    have hfd : ContDiff ℝ 1 (fderiv ℝ g) := hg.1.fderiv_right (by norm_num)
    rw [show partialDeriv j g = fun x ↦ fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) from
      funext fun x ↦ partialDeriv_apply j g x]
    exact hfd.clm_apply contDiff_const
  exact integral_mul_partialDeriv_eq_neg hf hgj j

theorem integral_mul_partialDeriv2_symm {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 2 f) (hg : IsPeriodicContDiff 2 g) (j : Fin d) :
    ∫ x in unitCube d, f x * partialDeriv j (partialDeriv j g) x =
      ∫ x in unitCube d, partialDeriv j (partialDeriv j f) x * g x := by
  rw [integral_mul_partialDeriv2_eq_neg (hf.of_le (by norm_num)) hg j]
  have hswap : ∫ x in unitCube d, partialDeriv j f x * partialDeriv j g x =
      ∫ x in unitCube d, partialDeriv j g x * partialDeriv j f x :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
  have h2 := integral_mul_partialDeriv2_eq_neg (hg.of_le (by norm_num)) hf j
  have hcomm : ∫ x in unitCube d, g x * partialDeriv j (partialDeriv j f) x =
      ∫ x in unitCube d, partialDeriv j (partialDeriv j f) x * g x :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
  linarith

end SmoothTorusCalculus

/-! ### 5. First-Order Estimates (`Lemma 5.3` / `\label{Lemma:FOE}`) -/

section FirstOrderEstimates

private lemma first_order_identity {d k : ℕ} (hk : 1 ≤ k) {P : LogQuadraticProblem d}
    {σ q : ℝ} {β : ℝ → ℝ} {m u : Euc d → ℝ}
    (hβ : IsAdmissiblePenalty σ q β)
    (hsol : IsRegularizedClassicalSol P k σ β m u) :
    (∫ x in unitCube d,
        ((m x / 2 + (σ + 1) / 2) * ‖∇ u x‖ ^ 2 +
          σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2) +
          (m x - σ) * β (m x) - β (m x) + m x * Real.log (m x))) =
      (∫ x in unitCube d,
        (-σ * u x + σ * (σ + 1) * m x + m x * P.V x - (σ + 1) * P.V x +
          (σ + 1) * Real.log (m x) - (σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ)) := by
  rcases hsol with ⟨hm, hu, hm_pos, heq1, heq2⟩
  have hgu := isPer_top_gradient hu
  have hgm := isPer_top_gradient hm
  have haDu := isPer_top_smul_vec P.ha hgu
  have haDm := isPer_top_smul_vec P.ha hgm
  have hmb := isPer_top_smul_vec hm P.hb
  have hmDu := isPer_top_smul_vec hm hgu
  have hdkm := isPer_top_iterLaplacian (2 * k) hm
  have hdkm_half := isPer_top_iterLaplacian k hm
  have hdku := isPer_top_iterLaplacian (2 * k) hu
  have hdku_half := isPer_top_iterLaplacian k hu
  have hlog := isPer_top_log hm hm_pos
  have hbeta := isPer_top_beta hβ hm hm_pos
  have hDu2 := isPer_top_normSq hgu
  have hbDu := P.hb.inner hgu
  have hms : IsPeriodicContDiff ∞ (fun x ↦ m x - σ - 1) :=
    ⟨(hm.1.sub contDiff_const).sub contDiff_const,
      (hm.2.sub (IsUnitPeriodic.const σ)).sub (IsUnitPeriodic.const 1)⟩
  let Z : Euc d → ℝ := fun x ↦
    (m x - σ - 1) * (-u x + spatialDiv (fun y ↦ P.a y • ∇ u y) x - ⟪P.b x, ∇ u x⟫_ℝ -
      ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * (m x + iterLaplacian (2 * k) m x) + β (m x) +
      Real.log (m x)) +
    u x * (m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x - spatialDiv (fun y ↦ m y • P.b y) x -
      spatialDiv (fun y ↦ m y • ∇ u y) x + σ * (u x + iterLaplacian (2 * k) u x) - 1)
  have hZ0 : ∀ x, Z x = 0 := fun x ↦ by
    have h1 : -u x + spatialDiv (fun y ↦ P.a y • ∇ u y) x - ⟪P.b x, ∇ u x⟫_ℝ -
        ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * (m x + iterLaplacian (2 * k) m x) + β (m x) +
        Real.log (m x) = 0 := by linarith [heq1 x]
    have h2 : m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x - spatialDiv (fun y ↦ m y • P.b y) x -
        spatialDiv (fun y ↦ m y • ∇ u y) x + σ * (u x + iterLaplacian (2 * k) u x) - 1 = 0 := by
      linarith [heq2 x]
    dsimp only [Z]
    rw [h1, h2]
    ring
  let Ta : Euc d → ℝ := fun x ↦
    -((m x - σ - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x -
      u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x)
  let Tb : Euc d → ℝ := fun x ↦
    u x * spatialDiv (fun y ↦ m y • P.b y) x + m x * ⟪P.b x, ∇ u x⟫_ℝ
  let Tu : Euc d → ℝ := fun x ↦
    u x * spatialDiv (fun y ↦ m y • ∇ u y) x + m x * ‖∇ u x‖ ^ 2
  let Tkm : Euc d → ℝ := fun x ↦
    -σ * ((m x - σ - 1) * iterLaplacian (2 * k) m x - (iterLaplacian k m x) ^ 2)
  let Tku : Euc d → ℝ := fun x ↦
    -σ * (u x * iterLaplacian (2 * k) u x - (iterLaplacian k u x) ^ 2)
  have hTa_raw : IsPeriodicContDiff ∞ (fun x ↦
      (m x - σ - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x -
      u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x) :=
    (hms.mul (isPer_top_spatialDiv haDu)).sub (hu.mul (isPer_top_spatialDiv haDm))
  have hTa_cd : IsPeriodicContDiff 0 Ta := isPer_coe 0 hTa_raw.neg
  have hTb_cd : IsPeriodicContDiff 0 Tb :=
    isPer_coe 0 ((hu.mul (isPer_top_spatialDiv hmb)).add (hm.mul hbDu))
  have hTu_cd : IsPeriodicContDiff 0 Tu :=
    isPer_coe 0 ((hu.mul (isPer_top_spatialDiv hmDu)).add (hm.mul hDu2))
  have hTkm_cd : IsPeriodicContDiff 0 Tkm := isPer_coe 0 <| by
    have h := ((hms.mul hdkm).sub (hdkm_half.mul hdkm_half)).smul (-σ)
    have hfun : (fun x ↦ (-σ) • ((m x - σ - 1) * iterLaplacian (2 * k) m x -
        iterLaplacian k m x * iterLaplacian k m x)) = Tkm := funext fun x ↦ by
      dsimp only [Tkm]; simp only [smul_eq_mul, sq]
    exact hfun ▸ h
  have hTku_cd : IsPeriodicContDiff 0 Tku := isPer_coe 0 <| by
    have h := ((hu.mul hdku).sub (hdku_half.mul hdku_half)).smul (-σ)
    have hfun : (fun x ↦ (-σ) • (u x * iterLaplacian (2 * k) u x -
        iterLaplacian k u x * iterLaplacian k u x)) = Tku := funext fun x ↦ by
      dsimp only [Tku]; simp only [smul_eq_mul, sq]
    exact hfun ▸ h
  have hTa0 : (∫ x in unitCube d, Ta x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hms) (isPer_coe 1 haDu)
    have h2 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hu) (isPer_coe 1 haDm)
    have hgm_eq : ∀ x, ∇ (fun y ↦ m y - σ - 1) x = ∇ m x := fun x ↦ by
      have hf : HasFDerivAt (fun y ↦ m y - σ - 1) (fderiv ℝ m x) x := by
        simpa using ((hm.1.differentiable (by simp) x).hasFDerivAt.sub_const σ).sub_const 1
      simp [gradient, hf.fderiv]
    have heq : (∫ x in unitCube d, ⟪∇ (fun y ↦ m y - σ - 1) x, P.a x • ∇ u x⟫_ℝ) =
        (∫ x in unitCube d, ⟪∇ u x, P.a x • ∇ m x⟫_ℝ) :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
        rw [hgm_eq, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    have hdiff : (∫ x in unitCube d, ((m x - σ - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x -
        u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x)) = 0 := by
      rw [integral_sub_unitCube (isPer_coe 0 (hms.mul (isPer_top_spatialDiv haDu))).integrable
        (isPer_coe 0 (hu.mul (isPer_top_spatialDiv haDm))).integrable, h1, h2, heq, sub_self]
    rw [show Ta = fun x ↦ -((m x - σ - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x -
      u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x) from rfl, integral_neg_unitCube, hdiff, neg_zero]
  have hTb0 : (∫ x in unitCube d, Tb x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hu) (isPer_coe 1 hmb)
    have heq : (∫ x in unitCube d, ⟪∇ u x, m x • P.b x⟫_ℝ) =
        (∫ x in unitCube d, m x * ⟪P.b x, ∇ u x⟫_ℝ) :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
        rw [real_inner_smul_right, real_inner_comm]
    rw [show Tb = fun x ↦ u x * spatialDiv (fun y ↦ m y • P.b y) x +
      m x * ⟪P.b x, ∇ u x⟫_ℝ from rfl,
      integral_add_unitCube (isPer_coe 0 (hu.mul (isPer_top_spatialDiv hmb))).integrable
        (isPer_coe 0 (hm.mul hbDu)).integrable, h1, heq, neg_add_cancel]
  have hTu0 : (∫ x in unitCube d, Tu x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hu) (isPer_coe 1 hmDu)
    have heq : (∫ x in unitCube d, ⟪∇ u x, m x • ∇ u x⟫_ℝ) =
        (∫ x in unitCube d, m x * ‖∇ u x‖ ^ 2) :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show Tu = fun x ↦ u x * spatialDiv (fun y ↦ m y • ∇ u y) x +
      m x * ‖∇ u x‖ ^ 2 from rfl,
      integral_add_unitCube (isPer_coe 0 (hu.mul (isPer_top_spatialDiv hmDu))).integrable
        (isPer_coe 0 (hm.mul hDu2)).integrable, h1, heq, neg_add_cancel]
  have hTkm0 : (∫ x in unitCube d, Tkm x) = 0 := by
    have h1 := integral_iterLaplacian_two_mul k hm hm
    have h0 := integral_iterLaplacian_eq_zero (by omega : 1 ≤ 2 * k) hm
    have hsp : ∀ x, Tkm x = (-σ) * ((m x * iterLaplacian (2 * k) m x -
        (iterLaplacian k m x) ^ 2) - (σ + 1) * iterLaplacian (2 * k) m x) := fun x ↦ by
      dsimp only [Tkm]; ring
    have hdkm_sq : IsPeriodicContDiff ∞ (fun x ↦ (iterLaplacian k m x) ^ 2) :=
      (funext fun x ↦ (sq (iterLaplacian k m x)).symm) ▸ hdkm_half.mul hdkm_half
    have hi_a : Integrable (fun x ↦ m x * iterLaplacian (2 * k) m x - (iterLaplacian k m x) ^ 2)
        (torusMeasure d) :=
      (isPer_coe 0 ((hm.mul hdkm).sub hdkm_sq)).integrable
    have hi_b : Integrable (fun x ↦ (σ + 1) * iterLaplacian (2 * k) m x) (torusMeasure d) :=
      (isPer_coe 0 hdkm).integrable.const_mul (σ + 1)
    simp_rw [hsp]
    rw [integral_const_mul_unitCube (-σ), integral_sub_unitCube hi_a hi_b,
      integral_sub_unitCube (isPer_coe 0 (hm.mul hdkm)).integrable (isPer_coe 0 hdkm_sq).integrable,
      integral_const_mul_unitCube (σ + 1),
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _, h1,
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ (sq _).symm, sub_self, h0,
      mul_zero, sub_self, mul_zero]
  have hTku0 : (∫ x in unitCube d, Tku x) = 0 := by
    have h1 := integral_iterLaplacian_two_mul k hu hu
    have hsp : ∀ x, Tku x = (-σ) * (u x * iterLaplacian (2 * k) u x -
        (iterLaplacian k u x) ^ 2) := fun _ ↦ rfl
    have hdku_sq : IsPeriodicContDiff ∞ (fun x ↦ (iterLaplacian k u x) ^ 2) :=
      (funext fun x ↦ (sq (iterLaplacian k u x)).symm) ▸ hdku_half.mul hdku_half
    simp_rw [hsp]
    rw [integral_const_mul_unitCube (-σ),
      integral_sub_unitCube (isPer_coe 0 (hu.mul hdku)).integrable (isPer_coe 0 hdku_sq).integrable,
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _, h1,
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ (sq _).symm, sub_self, mul_zero]
  let L : Euc d → ℝ := fun x ↦
    (m x / 2 + (σ + 1) / 2) * ‖∇ u x‖ ^ 2 +
      σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2) +
      (m x - σ) * β (m x) - β (m x) + m x * Real.log (m x)
  let R : Euc d → ℝ := fun x ↦
    -σ * u x + σ * (σ + 1) * m x + m x * P.V x - (σ + 1) * P.V x +
      (σ + 1) * Real.log (m x) - (σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ
  have hLR : ∀ x, L x - R x = Ta x + Tb x + Tu x + Tkm x + Tku x := fun x ↦ by
    have hpoly : L x - R x - (Ta x + Tb x + Tu x + Tkm x + Tku x) = Z x := by
      dsimp only [Z, L, R, Ta, Tb, Tu, Tkm, Tku]
      ring
    linarith [hZ0 x]
  have hL_cd : IsPeriodicContDiff 0 L := isPer_coe 0 <| by
    have hc1 : IsPeriodicContDiff ∞ (fun x ↦ m x / 2 + (σ + 1) / 2) := by
      have h := (hm.smul (2⁻¹ : ℝ)).add ⟨contDiff_const, IsUnitPeriodic.const ((σ + 1) / 2)⟩
      have hfun : (fun x ↦ (2⁻¹ : ℝ) • m x + (σ + 1) / 2) = fun x ↦ m x / 2 + (σ + 1) / 2 :=
        funext fun x ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
      exact hfun ▸ h
    have h1 := hc1.mul hDu2
    have h2 : IsPeriodicContDiff ∞ (fun x ↦ σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 +
        (iterLaplacian k m x) ^ 2 + m x ^ 2)) := by
      have h := (((hu.mul hu).add (hdku_half.mul hdku_half)).add
        ((hdkm_half.mul hdkm_half).add (hm.mul hm))).smul σ
      have hfun : (fun x ↦ σ • (u x * u x + iterLaplacian k u x * iterLaplacian k u x +
          (iterLaplacian k m x * iterLaplacian k m x + m x * m x))) =
          fun x ↦ σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 +
            (iterLaplacian k m x) ^ 2 + m x ^ 2) := funext fun x ↦ by
        simp only [smul_eq_mul, sq]; ring
      exact hfun ▸ h
    have h3 : IsPeriodicContDiff ∞ (fun x ↦ (m x - σ) * β (m x) - β (m x)) :=
      ((hm.sub ⟨contDiff_const, IsUnitPeriodic.const σ⟩).mul hbeta).sub hbeta
    have hfun : (fun x ↦ (m x / 2 + (σ + 1) / 2) * ‖∇ u x‖ ^ 2 +
        σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2) +
        ((m x - σ) * β (m x) - β (m x)) + m x * Real.log (m x)) = L := funext fun x ↦ by
      dsimp only [L]; ring
    exact hfun ▸ ((h1.add h2).add h3).add (hm.mul hlog)
  have hR_cd : IsPeriodicContDiff 0 R := isPer_coe 0 <| by
    have h := (((((hu.smul (-σ)).add (hm.smul (σ * (σ + 1)))).add (hm.mul P.hV)).sub
      (P.hV.smul (σ + 1))).add (hlog.smul (σ + 1))).sub (hbDu.smul (σ + 1))
    have hfun : (fun x ↦ (-σ) • u x + (σ * (σ + 1)) • m x + m x * P.V x -
        (σ + 1) • P.V x + (σ + 1) • Real.log (m x) - (σ + 1) • ⟪P.b x, ∇ u x⟫_ℝ) = R :=
      funext fun x ↦ by dsimp only [R]; simp only [smul_eq_mul]
    exact hfun ▸ h
  have h01 := integral_add_eq_zero hTa_cd hTb_cd hTa0 hTb0
  have h02 := integral_add_eq_zero (hTa_cd.add hTb_cd) hTu_cd h01 hTu0
  have h03 := integral_add_eq_zero ((hTa_cd.add hTb_cd).add hTu_cd) hTkm_cd h02 hTkm0
  have h04 := integral_add_eq_zero (((hTa_cd.add hTb_cd).add hTu_cd).add hTkm_cd) hTku_cd h03 hTku0
  refine integral_eq_of_split hL_cd.integrable hR_cd.integrable ?_
  rw [setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ hLR x]
  exact h04

private lemma first_order_scalar_finish
    {σ α C₁ C₂ MV Mb ImDu IDu Isig Iu2 Ilog Iml Imb Inb : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hα : 0 < α) (hC₁0 : 0 < C₁) (hC₂0 : 0 < C₂)
    (hMV0 : 0 ≤ MV)
    (hcomb : (1 / 2) * ImDu + ((σ + 1) / 2) * IDu + σ * Isig + Imb + Inb + Iml ≤
      (σ / 2) * Iu2 + ((σ + 1) / 4) * IDu + (σ + 1) * Ilog +
        (1 / 2 + α * C₁ + 2 * MV + 2 * Mb ^ 2) + (1 / 4) * Iml)
    (hlog_ent' : (σ + 1) * Ilog ≤ 2 * (C₂ + 1) + (1 / 4) * Iml)
    (hml_lb : -Real.exp (-1) ≤ Iml)
    (hnbeta_nn : 0 ≤ Inb) (hmbeta_nn : 0 ≤ Imb) (hDu_nn : 0 ≤ IDu) (hmDu_nn : 0 ≤ ImDu)
    (hu2_split : Iu2 ≤ Isig) (hIsig_nn : 0 ≤ Isig) :
    let C_est := 1 / 2 + α * C₁ + 2 * MV + 2 * Mb ^ 2 + 2 * (C₂ + 1)
    let C := 2 * C_est + Real.exp (-1) + 2
    ((1 / 2) * (ImDu + IDu) + Inb + Imb + σ * Isig ≤ C) ∧ |Iml| ≤ C ∧ -C ≤ Ilog := by
  intro C_est C
  have hsig_u : (σ / 2) * Iu2 ≤ (σ / 2) * Isig := mul_le_mul_of_nonneg_left hu2_split (by linarith)
  have hsig_nn : 0 ≤ σ * Isig := mul_nonneg hσ0.le hIsig_nn
  have hfirst3a :
      (1 / 2) * ImDu + ((σ + 1) / 4) * IDu + (σ / 2) * Isig + Imb + Inb + (3 / 4) * Iml ≤
      (σ + 1) * Ilog + (C_est - 2 * (C₂ + 1)) := by
    dsimp only [C_est]; linarith
  have h14 : (1 / 4 : ℝ) * IDu ≤ ((σ + 1) / 4) * IDu :=
    mul_le_mul_of_nonneg_right (by linarith) hDu_nn
  have hfirst3b :
      (1 / 2) * ImDu + (1 / 4) * IDu + (σ / 2) * Isig + Imb + Inb + (1 / 2) * Iml ≤ C_est := by
    linarith
  have hml_up : Iml ≤ 2 * C_est + Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  have hC_est_pos : 0 ≤ C_est := by
    dsimp only [C_est]; positivity
  have hml_abs : |Iml| ≤ C := by
    dsimp only [C]
    refine abs_le.mpr ⟨by linarith, by linarith⟩
  have h1st1 : (1 / 2) * (ImDu + IDu) + Inb + Imb + σ * Isig ≤ C := by
    dsimp only [C]; linarith
  have hlog_lb : -C ≤ Ilog := by
    have hsig_ll : -(C_est + Real.exp (-1)) ≤ (σ + 1) * Ilog := by
      have hC2_nn : 0 ≤ 2 * (C₂ + 1) := by linarith
      have hDu_mix_nn : 0 ≤ ((σ + 1) / 4) * IDu := mul_nonneg (by linarith) hDu_nn
      linarith [Real.exp_pos (-1)]
    by_cases hneg : Ilog ≤ 0
    · have h1 : 1 ≤ σ + 1 := by linarith
      have hmul : (σ + 1) * Ilog ≤ 1 * Ilog := mul_le_mul_of_nonpos_right h1 hneg
      dsimp only [C]; linarith
    · have hpos : 0 ≤ Ilog := le_of_not_ge hneg
      dsimp only [C]; linarith [Real.exp_pos (-1)]
  exact ⟨h1st1, hml_abs, hlog_lb⟩

/-- **Lemma 5.3 (`\label{Lemma:FOE}`)**: uniform `σ`-independent first-order a priori estimates
for classical solutions `(m_σ, u_σ)` of `\eqref{Rmfg}` with `σ ∈ (0, 1)` and `k ≥ 1`. -/
theorem lemma_5_3_first_order_estimates {d : ℕ} (P : LogQuadraticProblem d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ {q σ : ℝ}, σ ∈ Ioo (0 : ℝ) 1 →
      ∀ {β : ℝ → ℝ}, IsAdmissiblePenalty σ q β →
      ∀ {m u : Euc d → ℝ}, IsRegularizedClassicalSol P k σ β m u →
        ((1 / 2) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2 * (m x + 1)) +
            (∫ x in unitCube d, (-β (m x))) +
            (∫ x in unitCube d, β (m x) * (m x - σ)) +
            σ * (∫ x in unitCube d,
              ((iterLaplacian k u x) ^ 2 + u x ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2)) ≤ C) ∧
          |(∫ x in unitCube d, m x * Real.log (m x))| ≤ C ∧
          -C ≤ (∫ x in unitCube d, Real.log (m x)) := by
  obtain ⟨MV, hMV0, hMV⟩ := (isPer_coe 0 P.hV).bounded
  obtain ⟨Mb, hMb0, hMb⟩ := (isPer_coe 0 P.hb).bounded
  let α : ℝ := 2 + MV
  have hα : 0 < α := by positivity
  obtain ⟨C₁, hC₁0, hE1⟩ := entropy_inequality (d := d) (show 0 < 1 / (4 * α) by positivity)
  obtain ⟨C₂, hC₂0, hE2⟩ := entropy_inequality (d := d) (show 0 < (1 / 8 : ℝ) by norm_num)
  let C_est : ℝ := 1 / 2 + α * C₁ + 2 * MV + 2 * Mb ^ 2 + 2 * (C₂ + 1)
  let C : ℝ := 2 * C_est + Real.exp (-1) + 2
  refine ⟨C, by positivity, fun k hk q σ hσ β hβ m u hsol ↦ ?_⟩
  have hid := first_order_identity hk hβ hsol
  rcases hsol with ⟨hm, hu, hm_pos, _, _⟩
  have hgu := isPer_top_gradient hu
  have hlog := isPer_top_log hm hm_pos
  have hbeta := isPer_top_beta hβ hm hm_pos
  have hdkm := isPer_top_iterLaplacian k hm
  have hdku := isPer_top_iterLaplacian k hu
  have hm_int : Integrable m (torusMeasure d) := (isPer_coe 0 hm).integrable
  have hlog_int : Integrable (fun x ↦ Real.log (m x)) (torusMeasure d) :=
    (isPer_coe 0 hlog).integrable
  have hml_int : Integrable (fun x ↦ m x * Real.log (m x)) (torusMeasure d) :=
    (isPer_coe 0 (hm.mul hlog)).integrable
  have hu2_int : Integrable (fun x ↦ u x ^ 2) (torusMeasure d) :=
    (isPer_coe 0 (hu.mul hu)).integrable.congr (ae_of_all _ fun x ↦ by ring)
  have hDu2_int : Integrable (fun x ↦ ‖∇ u x‖ ^ 2) (torusMeasure d) :=
    (isPer_coe 0 (isPer_top_normSq hgu)).integrable
  have hsig_cd : IsPeriodicContDiff 0 (fun x ↦ u x ^ 2 + (iterLaplacian k u x) ^ 2 +
      (iterLaplacian k m x) ^ 2 + m x ^ 2) := isPer_coe 0 <| by
    have h := (((hu.mul hu).add (hdku.mul hdku)).add ((hdkm.mul hdkm).add (hm.mul hm)))
    have hfun : (fun x ↦ u x * u x + iterLaplacian k u x * iterLaplacian k u x +
        (iterLaplacian k m x * iterLaplacian k m x + m x * m x)) =
        fun x ↦ u x ^ 2 + (iterLaplacian k u x) ^ 2 +
          (iterLaplacian k m x) ^ 2 + m x ^ 2 := funext fun x ↦ by simp only [sq]; ring
    exact hfun ▸ h
  have hsig_int : Integrable (fun x ↦ u x ^ 2 + (iterLaplacian k u x) ^ 2 +
      (iterLaplacian k m x) ^ 2 + m x ^ 2) (torusMeasure d) := hsig_cd.integrable
  have hmDu_int : Integrable (fun x ↦ m x * ‖∇ u x‖ ^ 2) (torusMeasure d) :=
    (isPer_coe 0 (hm.mul (isPer_top_normSq hgu))).integrable
  have hnbeta_int : Integrable (fun x ↦ -β (m x)) (torusMeasure d) :=
    (isPer_coe 0 hbeta.neg).integrable
  have hmbeta_int : Integrable (fun x ↦ β (m x) * (m x - σ)) (torusMeasure d) :=
    (isPer_coe 0 (hbeta.mul (hm.sub ⟨contDiff_const, IsUnitPeriodic.const σ⟩))).integrable
  let ImDu : ℝ := ∫ x in unitCube d, m x * ‖∇ u x‖ ^ 2
  let IDu : ℝ := ∫ x in unitCube d, ‖∇ u x‖ ^ 2
  let Isig : ℝ := ∫ x in unitCube d,
    (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2)
  let Iu2 : ℝ := ∫ x in unitCube d, u x ^ 2
  let Im : ℝ := ∫ x in unitCube d, m x
  let Ilog : ℝ := ∫ x in unitCube d, Real.log (m x)
  let Iml : ℝ := ∫ x in unitCube d, m x * Real.log (m x)
  let Imb : ℝ := ∫ x in unitCube d, β (m x) * (m x - σ)
  let Inb : ℝ := ∫ x in unitCube d, (-β (m x))
  have hσ0 : 0 < σ := hσ.1
  have hσ1 : σ < 1 := hσ.2
  have hpt : ∀ x : Euc d,
      -σ * u x + σ * (σ + 1) * m x + m x * P.V x - (σ + 1) * P.V x +
        (σ + 1) * Real.log (m x) - (σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ ≤
      (σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
        (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2 := fun x ↦ by
    have hV_bd : |P.V x| ≤ MV := by simpa [Real.norm_eq_abs] using hMV x
    have hb_bd : ‖P.b x‖ ≤ Mb := hMb x
    have hy1 : -σ * u x ≤ (σ / 2) * u x ^ 2 + 1 / 2 := by
      have hsq : 0 ≤ (u x + 1) ^ 2 := sq_nonneg _
      nlinarith [hσ0.le, hσ1.le]
    have hy2 : σ * (σ + 1) * m x + m x * P.V x ≤ α * m x := by
      have h1 : σ * (σ + 1) ≤ 2 := by nlinarith
      have h2 : P.V x ≤ MV := (abs_le.mp hV_bd).2
      nlinarith [(hm_pos x).le]
    have hy3 : -(σ + 1) * P.V x ≤ 2 * MV := by
      have h1 : 0 ≤ σ + 1 := by linarith
      have h2 : σ + 1 ≤ 2 := by linarith
      nlinarith [(abs_le.mp hV_bd).1, hMV0]
    have hy4 : -(σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ ≤ ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2 := by
      have hcs : |⟪P.b x, ∇ u x⟫_ℝ| ≤ Mb * ‖∇ u x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb_bd (norm_nonneg _))
      have hbd : -(σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ ≤ (σ + 1) * (Mb * ‖∇ u x‖) := by
        nlinarith [(abs_le.mp hcs).1, (by linarith : 0 ≤ σ + 1)]
      have hsq : 0 ≤ (2 * Mb - ‖∇ u x‖) ^ 2 := sq_nonneg _
      have hyb : (σ + 1) * (Mb * ‖∇ u x‖) ≤
          ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + (σ + 1) * Mb ^ 2 := by
        nlinarith [(by linarith : 0 ≤ σ + 1)]
      nlinarith [sq_nonneg Mb]
    linarith
  have hm_ent := hE1 (isPer_coe 0 hm) hm_pos
  have hml_lb : -Real.exp (-1) ≤ Iml := by
    have hle := setIntegral_mono_unitCube (integrable_const_unitCube (-Real.exp (-1) : ℝ)) hml_int
      fun x _ ↦ entropy_lower_bound (hm_pos x)
    rw [integral_const_unitCube] at hle
    exact hle
  have hm_ent' : α * Im ≤ α * C₁ + (1 / 4) * Iml := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hm_ent) hα.le
    calc α * Im
        ≤ α * (C₁ + 1 / (4 * α) * Iml) := h1
      _ = α * C₁ + (1 / 4) * Iml := by field_simp
  have hlog_ent' : (σ + 1) * Ilog ≤ 2 * (C₂ + 1) + (1 / 4) * Iml := by
    have hlog_bd : Ilog ≤ C₂ + (1 / 8 : ℝ) * Iml :=
      le_trans (le_max_right _ _) (hE2 (isPer_coe 0 hm) hm_pos)
    by_cases hneg : Ilog ≤ 0
    · have h1 : (σ + 1) * Ilog ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith [hml_lb, hexp, hC₂0]
    · have hpos : 0 ≤ Ilog := le_of_not_ge hneg
      have h1 : (σ + 1) * Ilog ≤ 2 * Ilog := mul_le_mul_of_nonneg_right (by linarith) hpos
      nlinarith [h1, hlog_bd]
  have hrhs_cd : IsPeriodicContDiff 0 (fun x ↦ -σ * u x + σ * (σ + 1) * m x + m x * P.V x -
      (σ + 1) * P.V x + (σ + 1) * Real.log (m x) - (σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ) :=
    isPer_coe 0 <| by
      have h := (((((hu.smul (-σ)).add (hm.smul (σ * (σ + 1)))).add (hm.mul P.hV)).sub
        (P.hV.smul (σ + 1))).add (hlog.smul (σ + 1))).sub ((P.hb.inner hgu).smul (σ + 1))
      have hfun : (fun x ↦ (-σ) • u x + (σ * (σ + 1)) • m x + m x * P.V x -
          (σ + 1) • P.V x + (σ + 1) • Real.log (m x) - (σ + 1) • ⟪P.b x, ∇ u x⟫_ℝ) =
          fun x ↦ -σ * u x + σ * (σ + 1) * m x + m x * P.V x - (σ + 1) * P.V x +
            (σ + 1) * Real.log (m x) - (σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ := funext fun x ↦ by
        simp only [smul_eq_mul]
      exact hfun ▸ h
  have hup_cd : IsPeriodicContDiff 0 (fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
      (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2) :=
    isPer_coe 0 <| by
      have hc1 : IsPeriodicContDiff ∞ (fun _ : Euc d ↦ (1 / 2 : ℝ)) :=
        ⟨contDiff_const, IsUnitPeriodic.const _⟩
      have hc2 : IsPeriodicContDiff ∞ (fun _ : Euc d ↦ 2 * MV) :=
        ⟨contDiff_const, IsUnitPeriodic.const _⟩
      have hc3 : IsPeriodicContDiff ∞ (fun _ : Euc d ↦ 2 * Mb ^ 2) :=
        ⟨contDiff_const, IsUnitPeriodic.const _⟩
      have h := (((((((hu.mul hu).smul (σ / 2)).add hc1).add (hm.smul α)).add hc2).add
        (hlog.smul (σ + 1))).add ((isPer_top_normSq hgu).smul ((σ + 1) / 4))).add hc3
      have hfun : (fun x ↦ (σ / 2) • (u x * u x) + 1 / 2 + α • m x + 2 * MV +
          (σ + 1) • Real.log (m x) + ((σ + 1) / 4) • ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2) =
          fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
            (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2 :=
        funext fun x ↦ by simp only [smul_eq_mul, sq]
      exact hfun ▸ h
  have hrhs_int_le : (∫ x in unitCube d, (-σ * u x + σ * (σ + 1) * m x + m x * P.V x -
      (σ + 1) * P.V x + (σ + 1) * Real.log (m x) - (σ + 1) * ⟪P.b x, ∇ u x⟫_ℝ)) ≤
      (σ / 2) * Iu2 + ((σ + 1) / 4) * IDu + (σ + 1) * Ilog +
        (1 / 2 + α * C₁ + 2 * MV + 2 * Mb ^ 2) + (1 / 4) * Iml := by
    have hmon := setIntegral_mono_unitCube hrhs_cd.integrable hup_cd.integrable
      fun x _ ↦ hpt x
    have hi1 : Integrable (fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2) (torusMeasure d) :=
      (hu2_int.const_mul (σ / 2)).fun_add (integrable_const_unitCube _)
    have hi2 : Integrable (fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2 + α * m x) (torusMeasure d) :=
      hi1.fun_add (hm_int.const_mul α)
    have hi3 : Integrable (fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV)
        (torusMeasure d) :=
      hi2.fun_add (integrable_const_unitCube _)
    have hi4 : Integrable (fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
        (σ + 1) * Real.log (m x)) (torusMeasure d) :=
      hi3.fun_add (hlog_int.const_mul (σ + 1))
    have hi5 : Integrable (fun x ↦ (σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
        (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2) (torusMeasure d) :=
      hi4.fun_add (hDu2_int.const_mul ((σ + 1) / 4))
    have hsplit : (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
        (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2)) =
        (σ / 2) * Iu2 + ((σ + 1) / 4) * IDu + (σ + 1) * Ilog +
          α * Im + (1 / 2 + 2 * MV + 2 * Mb ^ 2) := by
      have heq1' : (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
          (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2 + 2 * Mb ^ 2)) =
          (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
            (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2)) +
          (∫ _ in unitCube d, (2 * Mb ^ 2)) :=
        integral_add_unitCube hi5 (integrable_const_unitCube _)
      have heq2' : (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
          (σ + 1) * Real.log (m x) + ((σ + 1) / 4) * ‖∇ u x‖ ^ 2)) =
          (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
            (σ + 1) * Real.log (m x))) + ((σ + 1) / 4) * IDu := by
        rw [integral_add_unitCube hi4 (hDu2_int.const_mul ((σ + 1) / 4)),
          integral_const_mul_unitCube]
      have heq3' : (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV +
          (σ + 1) * Real.log (m x))) =
          (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV)) +
          (σ + 1) * Ilog := by
        rw [integral_add_unitCube hi3 (hlog_int.const_mul (σ + 1)),
          integral_const_mul_unitCube]
      have heq4' : (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x + 2 * MV)) =
          (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x)) + 2 * MV := by
        rw [integral_add_unitCube hi2 (integrable_const_unitCube _), integral_const_unitCube]
      have heq5' : (∫ x in unitCube d, ((σ / 2) * u x ^ 2 + 1 / 2 + α * m x)) =
          (σ / 2) * Iu2 + 1 / 2 + α * Im := by
        rw [integral_add_unitCube hi1 (hm_int.const_mul α),
          integral_add_unitCube (hu2_int.const_mul (σ / 2)) (integrable_const_unitCube _),
          integral_const_mul_unitCube, integral_const_mul_unitCube, integral_const_unitCube]
      rw [heq1', heq2', heq3', heq4', heq5', integral_const_unitCube]
      ring
    linarith [hmon, hsplit, hm_ent']
  have hL_split : (∫ x in unitCube d,
      ((m x / 2 + (σ + 1) / 2) * ‖∇ u x‖ ^ 2 +
        σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2) +
        (m x - σ) * β (m x) - β (m x) + m x * Real.log (m x))) =
      (1 / 2) * ImDu + ((σ + 1) / 2) * IDu + σ * Isig + Imb + Inb + Iml := by
    have hfun : (fun x ↦ (m x / 2 + (σ + 1) / 2) * ‖∇ u x‖ ^ 2 +
        σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2) +
        (m x - σ) * β (m x) - β (m x) + m x * Real.log (m x)) =
        fun x ↦ (1 / 2) * (m x * ‖∇ u x‖ ^ 2) + ((σ + 1) / 2) * ‖∇ u x‖ ^ 2 +
          σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2) +
          β (m x) * (m x - σ) + (-β (m x)) + m x * Real.log (m x) := by
      funext x; ring
    have hi1 : Integrable (fun x ↦ (1 / 2 : ℝ) * (m x * ‖∇ u x‖ ^ 2) +
        ((σ + 1) / 2) * ‖∇ u x‖ ^ 2) (torusMeasure d) :=
      (hmDu_int.const_mul (1 / 2 : ℝ)).fun_add (hDu2_int.const_mul ((σ + 1) / 2))
    have hi2 : Integrable (fun x ↦ (1 / 2 : ℝ) * (m x * ‖∇ u x‖ ^ 2) +
        ((σ + 1) / 2) * ‖∇ u x‖ ^ 2 + σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 +
          (iterLaplacian k m x) ^ 2 + m x ^ 2)) (torusMeasure d) :=
      hi1.fun_add (hsig_int.const_mul σ)
    have hi3 : Integrable (fun x ↦ (1 / 2 : ℝ) * (m x * ‖∇ u x‖ ^ 2) +
        ((σ + 1) / 2) * ‖∇ u x‖ ^ 2 + σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 +
          (iterLaplacian k m x) ^ 2 + m x ^ 2) + β (m x) * (m x - σ)) (torusMeasure d) :=
      hi2.fun_add hmbeta_int
    have hi4 : Integrable (fun x ↦ (1 / 2 : ℝ) * (m x * ‖∇ u x‖ ^ 2) +
        ((σ + 1) / 2) * ‖∇ u x‖ ^ 2 + σ * (u x ^ 2 + (iterLaplacian k u x) ^ 2 +
          (iterLaplacian k m x) ^ 2 + m x ^ 2) + β (m x) * (m x - σ) + (-β (m x)))
        (torusMeasure d) :=
      hi3.fun_add hnbeta_int
    rw [hfun, integral_add_unitCube hi4 hml_int, integral_add_unitCube hi3 hnbeta_int,
      integral_add_unitCube hi2 hmbeta_int, integral_add_unitCube hi1 (hsig_int.const_mul σ),
      integral_add_unitCube (hmDu_int.const_mul (1 / 2 : ℝ)) (hDu2_int.const_mul ((σ + 1) / 2)),
      integral_const_mul_unitCube, integral_const_mul_unitCube, integral_const_mul_unitCube]
  have hnbeta_nn : 0 ≤ Inb :=
    setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ neg_nonneg.mpr (hβ.2.1 _ (hm_pos x))
  have hmbeta_nn : 0 ≤ Imb := by
    refine setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ ?_
    by_cases hcmp : σ ≤ m x
    · simp [hβ.2.2.2.2 (m x) hcmp]
    · exact mul_nonneg_of_nonpos_of_nonpos (hβ.2.1 _ (hm_pos x)) (by linarith [lt_of_not_ge hcmp])
  have hDu_nn : 0 ≤ IDu := setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ sq_nonneg _
  have hmDu_nn : 0 ≤ ImDu :=
    setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ mul_nonneg (hm_pos x).le (sq_nonneg _)
  have hu2_split : Iu2 ≤ Isig :=
    setIntegral_mono_unitCube hu2_int hsig_int fun x _ ↦ by
      linarith [sq_nonneg (iterLaplacian k u x), sq_nonneg (iterLaplacian k m x), sq_nonneg (m x)]
  have hIsig_nn : 0 ≤ Isig :=
    setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ by positivity
  have hcomb : (1 / 2) * ImDu + ((σ + 1) / 2) * IDu + σ * Isig + Imb + Inb + Iml ≤
      (σ / 2) * Iu2 + ((σ + 1) / 4) * IDu + (σ + 1) * Ilog +
        (1 / 2 + α * C₁ + 2 * MV + 2 * Mb ^ 2) + (1 / 4) * Iml :=
    (hL_split.symm.trans hid).trans_le hrhs_int_le
  have hfin := first_order_scalar_finish hσ0 hσ1 hα hC₁0 hC₂0 hMV0 hcomb hlog_ent'
    hml_lb hnbeta_nn hmbeta_nn hDu_nn hmDu_nn hu2_split hIsig_nn
  have hDu_mix : (∫ x in unitCube d, ‖∇ u x‖ ^ 2 * (m x + 1)) = ImDu + IDu := by
    have hsp : (fun x ↦ ‖∇ u x‖ ^ 2 * (m x + 1)) =
        fun x ↦ m x * ‖∇ u x‖ ^ 2 + ‖∇ u x‖ ^ 2 := funext fun x ↦ by ring
    rw [hsp, integral_add_unitCube hmDu_int hDu2_int]
  have hsig_perm : (∫ x in unitCube d, ((iterLaplacian k u x) ^ 2 + u x ^ 2 +
      (iterLaplacian k m x) ^ 2 + m x ^ 2)) = Isig :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ by ring
  rw [hDu_mix, hsig_perm]
  exact hfin

end FirstOrderEstimates

/-! ### 1. Chain Rules and Hessian Helpers -/

section ChainRulesAndHessian

theorem partialDeriv_comp_scalar {d : ℕ} {φ : ℝ → ℝ} {φ' : ℝ} {m : Euc d → ℝ}
    {x : Euc d} (hφ : HasDerivAt φ φ' (m x)) (hm : DifferentiableAt ℝ m x) (j : Fin d) :
    partialDeriv j (fun y ↦ φ (m y)) x = φ' * partialDeriv j m x := by
  have hc : HasFDerivAt (fun y ↦ φ (m y)) (φ' • fderiv ℝ m x) x :=
    hφ.comp_hasFDerivAt x hm.hasFDerivAt
  rw [partialDeriv_apply, hc.fderiv, smul_apply, smul_eq_mul, ← partialDeriv_apply]

theorem partialDeriv_comp_log {d : ℕ} {m : Euc d → ℝ} {x : Euc d}
    (hm_pos : 0 < m x) (hm : DifferentiableAt ℝ m x) (j : Fin d) :
    partialDeriv j (fun y ↦ Real.log (m y)) x = partialDeriv j m x / m x := by
  rw [partialDeriv_comp_scalar (Real.hasDerivAt_log hm_pos.ne') hm j, inv_mul_eq_div]

theorem partialDeriv_comp_beta {d : ℕ} {σ q : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissiblePenalty σ q β) {m : Euc d → ℝ} {x : Euc d}
    (hm_pos : 0 < m x) (hm : DifferentiableAt ℝ m x) (j : Fin d) :
    partialDeriv j (fun y ↦ β (m y)) x = deriv β (m x) * partialDeriv j m x := by
  have hcd : ContDiffAt ℝ ∞ β (m x) := hβ.1.contDiffAt (isOpen_Ioi.mem_nhds hm_pos)
  have hd : HasDerivAt β (deriv β (m x)) (m x) :=
    (ContDiffAt.differentiableAt hcd (by simp)).hasDerivAt
  exact partialDeriv_comp_scalar hd hm j

theorem partialDeriv_comp_sqrt {d : ℕ} {m : Euc d → ℝ} {x : Euc d}
    (hm_pos : 0 < m x) (hm : DifferentiableAt ℝ m x) (j : Fin d) :
    partialDeriv j (fun y ↦ Real.sqrt (m y)) x =
      partialDeriv j m x / (2 * Real.sqrt (m x)) := by
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
      (1 / 2 * m x ^ ((1 / 2 : ℝ) - 1)) (m x) :=
    Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne')
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (m x))) (m x) := by
    refine (hr.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioi.mem_nhds hm_pos] with t ht
      exact Real.sqrt_eq_rpow t
    · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
        ← Real.sqrt_eq_rpow]
      ring
  rw [partialDeriv_comp_scalar hs hm j, one_div, inv_mul_eq_div]

theorem isPer_top_sqrt {d : ℕ} {m : Euc d → ℝ} (hm : IsPeriodicContDiff ∞ m)
    (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff ∞ (fun x ↦ Real.sqrt (m x)) := by
  have hsq_on : ContDiffOn ℝ ∞ Real.sqrt (Ioi (0 : ℝ)) :=
    ((contDiffOn_id (s := Ioi (0 : ℝ))).rpow_const_of_ne (p := (1 / 2 : ℝ))
      fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ hs.ne').congr
      fun s (_ : s ∈ Ioi (0 : ℝ)) ↦ by simp [Real.sqrt_eq_rpow]
  exact ⟨hsq_on.comp_contDiff hm.1 hm_pos, fun x k ↦ by dsimp only; rw [hm.2 x k]⟩

theorem norm_sq_grad_eq_sum {d : ℕ} (f : Euc d → ℝ) (x : Euc d) :
    ‖∇ f x‖ ^ 2 = ∑ j : Fin d, partialDeriv j f x ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, gradient_apply_eq_partialDeriv]

theorem sum_norm_sq_grad_partialDeriv_eq_hessNormSq {d : ℕ} (u : Euc d → ℝ) (x : Euc d) :
    (∑ j : Fin d, ‖∇ (partialDeriv j u) x‖ ^ 2) = hessNormSq u x := by
  simp_rw [norm_sq_grad_eq_sum]
  rw [Finset.sum_comm, hessNormSq_def]

lemma isPer_top_finset_sum {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) {g : ι → Euc d → F}
    (hg : ∀ i ∈ s, IsPeriodicContDiff ∞ (g i)) :
    IsPeriodicContDiff ∞ (fun x ↦ ∑ i ∈ s, g i x) := by
  refine ⟨ContDiff.sum fun i hi ↦ (hg i hi).1, fun x k ↦ ?_⟩
  exact Finset.sum_congr rfl fun i hi ↦ (hg i hi).2 x k

lemma isPer_top_mul_scalar {d : ℕ} (c : ℝ) {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ∞ f) : IsPeriodicContDiff ∞ (fun x ↦ c * f x) := by
  have h : IsPeriodicContDiff ∞ (fun x ↦ c • f x) := hf.smul c
  exact (funext fun x ↦ smul_eq_mul c (f x) : (fun x ↦ c • f x) = fun x ↦ c * f x) ▸ h

lemma isPer_top_sq {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff ∞ f) :
    IsPeriodicContDiff ∞ (fun x ↦ f x ^ 2) := by
  have h : IsPeriodicContDiff ∞ (fun x ↦ f x * f x) := hf.mul hf
  exact (funext fun x ↦ (sq (f x)).symm : (fun x ↦ f x * f x) = fun x ↦ f x ^ 2) ▸ h

lemma norm_sq_grad_sqrt_eq {d : ℕ} {m : Euc d → ℝ}
    (hm : IsPeriodicContDiff ∞ m) (hm_pos : ∀ x : Euc d, 0 < m x) (x : Euc d) :
    ‖∇ (fun y ↦ Real.sqrt (m y)) x‖ ^ 2 = ‖∇ m x‖ ^ 2 / (4 * m x) := by
  rw [norm_sq_grad_eq_sum, norm_sq_grad_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_comp_sqrt (hm_pos x) (hm.1.differentiable (by simp) x) j, div_pow, mul_pow,
    Real.sq_sqrt (hm_pos x).le]
  ring

end ChainRulesAndHessian

end Papers.arxiv_2604_00681
