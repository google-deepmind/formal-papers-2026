module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18043.ProfiledAndNewton
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# IRLS Surrogates, Weighted Centering, Armijo Safeguards, GLM Links, and Dual Certificates

Formalizes iteratively reweighted least squares (IRLS) and majorization–minimization (MM)
quadratic surrogates, weighted-mean centering and Frisch–Waugh–Lovell intercept absorption,
Armijo-backtracked safe Newton intercept updates, canonical GLM link/inverse-link identities and
conditional minimizers (including Gaussian/binomial joint non-vacuity and the 30-observation
logistic Schur-approximation example), and Fenchel dual certificates for the shared relative
suboptimality bound from Johan Larsson and Frederik Fabricius-Bjerre, *"How to Train Your
Intercept: A Comparison of Intercept Update Strategies in Coordinate Descent"*
(`arXiv:2610.18043v1`), proved under standard Lean axioms.

## Main declarations

- IRLS & MM surrogates: `irlsSurrogate`, `irlsWorkingResponse`,
  `strictConvexOn_and_isMinOn_newton_irlsSurrogate`, `irls_local_weights_strategies_coincide`,
  `irls_mm_minimizer_eq_gradientInterceptUpdate`, `irls_mm_binomial_minimizer_eq`.
- Weighted centering & FWL: `weightedMean`, `weightedCenteredDesign`, `weightedCenteredResponse`,
  `weightedInterceptMinimizer`, `irlsSurrogate_orthogonal_decomp`,
  `profiledObjective_irlsSurrogate_eq_weightedCentered`, `gaussian_intercept_recovery_of_centered`.
- Safe Newton & Armijo: `exists_armijo_newtonIntercept`,
  `strict_decrease_of_armijoCondition_newton`, `armijoCondition_newton_irlsSurrogate_first_trial`.
- GLM links, non-vacuity & 30-obs example: `logit`, `poisson_condMinimizer_eq`,
  `gaussian_empiricalLoss_first_update_profile_equiv`,
  `binomial_empiricalLoss_first_update_profile_equiv`, `logisticExampleDesign`,
  `logisticExample_updates_and_armijo`.
- Dual certificates: `glmFenchelConjugate`, `glmDualFeasible`, `glmDualObjective`,
  `glmDualObjective_le_primalObjective`, `anchorBlend_and_dualRescale_feasible`,
  `sharedSuboptimalityBound`, `sharedSuboptimalityBound_ge`.

## Source correspondence

- `main.tex`, Sections `sec-related-work` (522–560),
  `what-sets-the-intercept-apart` (797–802), `a-safe-newton-variant` (1337–1353),
  `sec-irls` (1401–1500), `other-production-solvers` (2320–2328), Tables `tbl-glm` (605–651) and
  `tbl-logistic-updates` (925–992), Algorithm `algo-cd` (717–750), and Supplement S3
  `eq-shared-suboptimality` (3119–3149) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators NNReal Topology ContDiff
open Filter Real Set Finset

/-! ### Connection to iteratively reweighted least squares (IRLS) and MM majorization -/

section IRLS

variable {n p : ℕ}

/-- IRLS quadratic surrogate
$\tilde F^{(t)}(\beta_0, \beta) =
\frac{1}{2n}\sum_{i=1}^n w_i(z_i - \beta_0 - x_i^\top \beta)^2$. -/
noncomputable def irlsSurrogate (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, w i * (z i - β₀ - ∑ j : Fin p, X i j * β j) ^ 2

theorem irlsSurrogate_def (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : irlsSurrogate w z X =
    fun β₀ β ↦ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, w i * (z i - β₀ - ∑ j : Fin p, X i j * β j) ^ 2 :=
  (rfl)

@[simp] theorem irlsSurrogate_apply (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : irlsSurrogate w z X β₀ β =
    (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, w i * (z i - β₀ - ∑ j : Fin p, X i j * β j) ^ 2 := (rfl)

/-- IRLS working response $z_i = \eta_i - r_i / w_i$. -/
noncomputable def irlsWorkingResponse (η r w : Fin n → ℝ) (i : Fin n) : ℝ := η i - r i / w i

theorem irlsWorkingResponse_def (η r w : Fin n → ℝ) :
    irlsWorkingResponse η r w = fun i ↦ η i - r i / w i := (rfl)

@[simp] theorem irlsWorkingResponse_apply (η r w : Fin n → ℝ) (i : Fin n) :
    irlsWorkingResponse η r w i = η i - r i / w i := (rfl)

private lemma hasDerivAt_irlsSurrogate_intercept (w z : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    HasDerivAt (fun t ↦ irlsSurrogate w z X t β)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, w i * (linPred X β₀ β i - z i)) β₀ := by
  have hterm : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ w i * (z i - t - ∑ j : Fin p, X i j * β j) ^ 2)
      (2 * (w i * (linPred X β₀ β i - z i))) β₀ := fun i ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ z i - t - ∑ j : Fin p, X i j * β j) (-1) β₀ := by
      simpa using ((hasDerivAt_id β₀).const_sub (z i)).sub_const (∑ j : Fin p, X i j * β j)
    convert (hsub.pow 2).const_mul (w i) using 1; rw [linPred_apply]; push_cast; ring
  have hmul := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul (2 * (n : ℝ))⁻¹
  rwa [show (fun t : ℝ ↦ (2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n, w i * (z i - t - ∑ j : Fin p, X i j * β j) ^ 2) =
      fun t ↦ irlsSurrogate w z X t β from funext fun t ↦ (irlsSurrogate_apply w z X t β).symm,
    show (2 * (n : ℝ))⁻¹ * (∑ i : Fin n, 2 * (w i * (linPred X β₀ β i - z i))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (linPred X β₀ β i - z i) by
    rw [← Finset.mul_sum, mul_inv]; ring] at hmul

/-- Intercept partial derivative $\partial_0 \tilde F^{(t)}(\beta_0, \beta) =
\frac{1}{n} \sum_{i=1}^n w_i (\eta_i - z_i)$ of the IRLS quadratic surrogate. -/
theorem partialIntercept_irlsSurrogate (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : partialIntercept (irlsSurrogate w z X) β₀ β =
    (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (linPred X β₀ β i - z i) := by
  rw [partialIntercept_apply]; exact (hasDerivAt_irlsSurrogate_intercept w z X β₀ β).deriv

/-- Intercept Hessian $\partial_0^2 \tilde F^{(t)}(\beta_0, \beta) = \frac{1}{n} \sum_{i=1}^n w_i$
of the IRLS quadratic surrogate. -/
theorem hessian00_irlsSurrogate (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    hessian00 (irlsSurrogate w z X) β₀ β = (n : ℝ)⁻¹ * ∑ i : Fin n, w i := by
  have hterm : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ w i * (linPred X t β i - z i)) (w i) β₀ :=
    fun i ↦ by simpa [linPred_apply, mul_one] using
      (((hasDerivAt_id β₀).const_add (∑ j : Fin p, X i j * β j)).sub_const (z i)).const_mul (w i)
  rw [hessian00_apply, show (fun t : ℝ ↦ partialIntercept (irlsSurrogate w z X) t β) =
      fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (linPred X t β i - z i) from
    funext fun t ↦ partialIntercept_irlsSurrogate w z X t β]
  exact ((HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹).deriv

private lemma irlsSurrogate_quadratic_expansion (w z : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ t : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    irlsSurrogate w z X t β = irlsSurrogate w z X β₀ β +
      partialIntercept (irlsSurrogate w z X) β₀ β * (t - β₀) +
      (1 / 2 : ℝ) * hessian00 (irlsSurrogate w z X) β₀ β * (t - β₀) ^ 2 := by
  rw [irlsSurrogate_apply, irlsSurrogate_apply, partialIntercept_irlsSurrogate,
    hessian00_irlsSurrogate]
  simp_rw [show ∀ i : Fin n, w i * (z i - t - ∑ j : Fin p, X i j * β j) ^ 2 =
      w i * (z i - β₀ - ∑ j : Fin p, X i j * β j) ^ 2 +
        2 * ((w i * (linPred X β₀ β i - z i)) * (t - β₀)) + w i * (t - β₀) ^ 2 from
    fun i ↦ by rw [linPred_apply]; ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_inv]; ring

/-- When the average IRLS weight $\frac{1}{n} \sum_i w_i > 0$, the intercept slice is strictly
convex and attains its unique global minimizer in one Newton step from any $\beta_0$. -/
theorem strictConvexOn_and_isMinOn_newton_irlsSurrogate {w z : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hw_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i) :
    StrictConvexOn ℝ Set.univ (fun t ↦ irlsSurrogate w z X t β) ∧
      IsMinOn (fun t ↦ irlsSurrogate w z X t β) Set.univ
        (newtonInterceptUpdate (irlsSurrogate w z X) β₀ β) ∧
      condMinimizer (irlsSurrogate w z X) β = newtonInterceptUpdate (irlsSurrogate w z X) β₀ β := by
  have hsc : StrictConvexOn ℝ Set.univ (fun t ↦ irlsSurrogate w z X t β) := by
    refine strictConvexOn_univ_of_deriv2_pos (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_irlsSurrogate_intercept w z X t β).continuousAt) fun t ↦ ?_
    change 0 < deriv (deriv (fun s ↦ irlsSurrogate w z X s β)) t
    rw [show deriv (fun s ↦ irlsSurrogate w z X s β) =
        fun s ↦ partialIntercept (irlsSurrogate w z X) s β from
      funext fun s ↦ (partialIntercept_apply _ s β).symm,
      ← hessian00_apply, hessian00_irlsSurrogate]; exact hw_pos
  set βOpt := newtonInterceptUpdate (irlsSurrogate w z X) β₀ β
  have hstat : partialIntercept (irlsSurrogate w z X) βOpt β = 0 := by
    have hexp : partialIntercept (irlsSurrogate w z X) βOpt β =
        partialIntercept (irlsSurrogate w z X) β₀ β +
          hessian00 (irlsSurrogate w z X) β₀ β * (βOpt - β₀) := by
      rw [partialIntercept_irlsSurrogate, partialIntercept_irlsSurrogate, hessian00_irlsSurrogate]
      simp_rw [show ∀ i : Fin n, w i * (linPred X βOpt β i - z i) =
          w i * (linPred X β₀ β i - z i) + w i * (βOpt - β₀) from fun i ↦ by
        simp only [linPred_apply]; ring, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    have hne00 : hessian00 (irlsSurrogate w z X) β₀ β ≠ 0 := by
      rw [hessian00_irlsSurrogate]; exact hw_pos.ne'
    rw [hexp]; dsimp only [βOpt]; rw [newtonInterceptUpdate_apply]; field_simp [hne00]; ring
  have hmin : IsMinOn (fun t ↦ irlsSurrogate w z X t β) Set.univ βOpt :=
    isMinOn_of_partialIntercept_eq_zero hsc.convexOn
      (hasDerivAt_irlsSurrogate_intercept w z X βOpt β).differentiableAt hstat
  exact ⟨hsc, hmin, condMinimizer_eq_of_isMinOn hsc hmin⟩

/-- Local-weight IRLS coincidence at $(\beta_0^{(t)}, \beta^{(t)})$: with $w_i = f''(\eta_i; y_i)
> 0$ and $z_i = \eta_i - r_i / w_i$, the surrogate matches $\partial_0 F$ and $H_{00}$, and its
gradient, Newton, and exact intercept updates all equal
`newtonInterceptUpdate (empiricalLoss f X y) β₀t βt`. -/
theorem irls_local_weights_strategies_coincide {f : ℝ → ℝ → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {β₀t : ℝ}
    {βt : EuclideanSpace ℝ (Fin p)} (hn : 0 < n)
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀t βt i))
    (hw : ∀ i : Fin n, 0 < obsWeight f (linPred X β₀t βt i) (y i)) :
    let η := linPred X β₀t βt; let r := fun i ↦ obsResidual f (η i) (y i)
    let w := fun i ↦ obsWeight f (η i) (y i); let z := irlsWorkingResponse η r w
    let Ftilde := irlsSurrogate w z X
    partialIntercept Ftilde β₀t βt = partialIntercept (empiricalLoss f X y) β₀t βt ∧
      hessian00 Ftilde β₀t βt = hessian00 (empiricalLoss f X y) β₀t βt ∧
      gradientInterceptUpdate Ftilde (hessian00 Ftilde β₀t βt) β₀t βt =
        newtonInterceptUpdate (empiricalLoss f X y) β₀t βt ∧
      newtonInterceptUpdate Ftilde β₀t βt = newtonInterceptUpdate (empiricalLoss f X y) β₀t βt ∧
      condMinimizer Ftilde βt = newtonInterceptUpdate (empiricalLoss f X y) β₀t βt := by
  intro η r w z Ftilde
  have hpI : partialIntercept Ftilde β₀t βt = partialIntercept (empiricalLoss f X y) β₀t βt := by
    rw [partialIntercept_irlsSurrogate, partialIntercept_empiricalLoss (fun i ↦ (hf₁ i) _)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [z, η, r, w]; rw [irlsWorkingResponse_apply]
    have hwi : obsWeight f (linPred X β₀t βt i) (y i) ≠ 0 := (hw i).ne'
    field_simp [hwi]; ring
  have hh00 : hessian00 Ftilde β₀t βt = hessian00 (empiricalLoss f X y) β₀t βt := by
    rw [hessian00_irlsSurrogate, hessian00_empiricalLoss hf₁ hf₂]
  have hw_avg_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, hn⟩, mem_univ _⟩)
  have hnewt : newtonInterceptUpdate Ftilde β₀t βt =
      newtonInterceptUpdate (empiricalLoss f X y) β₀t βt := by
    rw [newtonInterceptUpdate_apply, newtonInterceptUpdate_apply, hpI, hh00]
  have hgrad : gradientInterceptUpdate Ftilde (hessian00 Ftilde β₀t βt) β₀t βt =
      newtonInterceptUpdate (empiricalLoss f X y) β₀t βt := by
    rw [gradientInterceptUpdate_apply, newtonInterceptUpdate_apply, hpI, hh00]
  exact ⟨hpI, hh00, hgrad, hnewt, by
    rw [(strictConvexOn_and_isMinOn_newton_irlsSurrogate β₀t βt hw_avg_pos).2.2, hnewt]⟩

/-- Constant-weight MM-IRLS equivalence: replacing local weights with $w_i \equiv L_0 > 0$
makes the conditional intercept minimizer equal
`gradientInterceptUpdate (empiricalLoss f X y) L₀ β₀t βt`. -/
theorem irls_mm_minimizer_eq_gradientInterceptUpdate {f : ℝ → ℝ → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {L₀ β₀t : ℝ}
    {βt : EuclideanSpace ℝ (Fin p)} (hn : 0 < n) (hL₀ : 0 < L₀)
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i)) (linPred X β₀t βt i)) :
    let η := linPred X β₀t βt; let r := fun i ↦ obsResidual f (η i) (y i)
    let w : Fin n → ℝ := fun _ ↦ L₀; let z := irlsWorkingResponse η r w
    let Fmm := irlsSurrogate w z X
    IsMinOn (fun β₀ ↦ Fmm β₀ βt) Set.univ
        (gradientInterceptUpdate (empiricalLoss f X y) L₀ β₀t βt) ∧
      condMinimizer Fmm βt = gradientInterceptUpdate (empiricalLoss f X y) L₀ β₀t βt := by
  intro η r w z Fmm; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hw_avg : (n : ℝ)⁻¹ * ∑ _i : Fin n, L₀ = L₀ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hnR]
  have hpI : partialIntercept Fmm β₀t βt = partialIntercept (empiricalLoss f X y) β₀t βt := by
    rw [partialIntercept_irlsSurrogate, partialIntercept_empiricalLoss hf]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w, z, η, r]; rw [irlsWorkingResponse_apply]; field_simp [hL₀.ne']; ring
  have hh00 : hessian00 Fmm β₀t βt = L₀ := by rw [hessian00_irlsSurrogate]; exact hw_avg
  have hnewt_eq : newtonInterceptUpdate Fmm β₀t βt =
      gradientInterceptUpdate (empiricalLoss f X y) L₀ β₀t βt := by
    rw [newtonInterceptUpdate_apply, gradientInterceptUpdate_apply, hpI, hh00]
  obtain ⟨_, hmin, hcond⟩ :=
    strictConvexOn_and_isMinOn_newton_irlsSurrogate (z := z) (X := X) β₀t βt (hw_avg.symm ▸ hL₀)
  rw [hnewt_eq] at hmin hcond; exact ⟨hmin, hcond⟩

/-- Binomial logistic MM-IRLS closed-form intercept update with constant majorant $L_0 = 1/4$:
at $(\beta_0^{(t)}, \beta^{(t)})$ where $p_i = \mathrm{sigmoid}(\eta_i^{(t)})$, the inner
minimizer equals $\beta_0^{(t)} + \frac{4}{n} \sum_{i=1}^n (y_i - p_i)$. -/
theorem irls_mm_binomial_minimizer_eq {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)} (hn : 0 < n) :
    let η := linPred X β₀t βt; let r := fun i ↦ obsResidual binomialLoss (η i) (y i)
    let w : Fin n → ℝ := fun _ ↦ (1 / 4 : ℝ); let z := irlsWorkingResponse η r w
    condMinimizer (irlsSurrogate w z X) βt =
      gradientInterceptUpdate (empiricalLoss binomialLoss X y) (1 / 4) β₀t βt ∧
      gradientInterceptUpdate (empiricalLoss binomialLoss X y) (1 / 4) β₀t βt =
        β₀t + (4 / (n : ℝ)) * ∑ i : Fin n, (y i - Real.sigmoid (η i)) := by
  intro η r w z
  have hf : ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ binomialLoss t (y i)) (η i) :=
    fun i ↦ (hasDerivAt_binomialLoss (η i) (y i)).differentiableAt
  refine ⟨(irls_mm_minimizer_eq_gradientInterceptUpdate (f := binomialLoss) (X := X) (y := y)
    (β₀t := β₀t) (βt := βt) hn (by norm_num : (0 : ℝ) < 1 / 4) hf).2, ?_⟩
  rw [gradientInterceptUpdate_apply, partialIntercept_empiricalLoss hf, show
      (∑ i : Fin n, obsResidual binomialLoss (η i) (y i)) =
        -(∑ i : Fin n, (y i - Real.sigmoid (η i))) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [obsResidual_binomialLoss]; ring]
  ring

end IRLS

/-! ### Weighted centering, intercept absorption, and Frisch–Waugh–Lovell recovery -/

section WeightedCentering

variable {n p : ℕ}

/-- Observation-weighted mean $\bar v_w = (\sum_i w_i v_i) / (\sum_i w_i)$. -/
noncomputable def weightedMean (w v : Fin n → ℝ) : ℝ := (∑ i : Fin n, w i * v i) / ∑ i : Fin n, w i

theorem weightedMean_def (w v : Fin n → ℝ) :
    weightedMean w v = (∑ i : Fin n, w i * v i) / ∑ i : Fin n, w i := (rfl)

@[simp] theorem weightedMean_apply (w v : Fin n → ℝ) :
    weightedMean w v = (∑ i : Fin n, w i * v i) / ∑ i : Fin n, w i := (rfl)

/-- Columnwise $w$-centered design matrix $\tilde X_{ij} = X_{ij} - \bar X_{w,j}$. -/
noncomputable def weightedCenteredDesign (w : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ X i j - weightedMean w (fun k ↦ X k j)

theorem weightedCenteredDesign_def (w : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    weightedCenteredDesign w X = Matrix.of fun i j ↦ X i j - weightedMean w (fun k ↦ X k j) :=
  (rfl)

@[simp] theorem weightedCenteredDesign_apply (w : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    weightedCenteredDesign w X i j = X i j - weightedMean w (fun k ↦ X k j) := (rfl)

/-- Working response centered by its observation-weighted mean $\tilde z_i = z_i - \bar z_w$. -/
noncomputable def weightedCenteredResponse (w z : Fin n → ℝ) (i : Fin n) : ℝ :=
  z i - weightedMean w z

theorem weightedCenteredResponse_def (w z : Fin n → ℝ) :
    weightedCenteredResponse w z = fun i ↦ z i - weightedMean w z := (rfl)

@[simp] theorem weightedCenteredResponse_apply (w z : Fin n → ℝ) (i : Fin n) :
    weightedCenteredResponse w z i = z i - weightedMean w z := (rfl)

/-- Closed-form weighted least-squares intercept minimizer
$\hat\beta_0(\beta) = \bar z_w - \sum_{j=1}^p \bar X_{w,j} \beta_j$. -/
noncomputable def weightedInterceptMinimizer (w z : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  weightedMean w z - ∑ j : Fin p, weightedMean w (fun i ↦ X i j) * β j

theorem weightedInterceptMinimizer_def (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    weightedInterceptMinimizer w z X =
      fun β ↦ weightedMean w z - ∑ j : Fin p, weightedMean w (fun i ↦ X i j) * β j := (rfl)

@[simp] theorem weightedInterceptMinimizer_apply (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : weightedInterceptMinimizer w z X β =
    weightedMean w z - ∑ j : Fin p, weightedMean w (fun i ↦ X i j) * β j := (rfl)

/-- Reconstructing $\hat\beta_0(\beta)$ from any $\beta_0$ plus the weighted residual mean. -/
theorem add_weightedMean_residual_eq_weightedInterceptMinimizer {w z : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hw : ∑ i : Fin n, w i ≠ 0) :
    β₀ + weightedMean w (fun i ↦ z i - linPred X β₀ β i) =
      weightedInterceptMinimizer w z X β := by
  simp only [weightedMean_apply, weightedInterceptMinimizer_apply, linPred_apply]
  have h1 : ∀ i : Fin n, w i * (z i - ((∑ j : Fin p, X i j * β j) + β₀)) =
      w i * z i - (∑ j : Fin p, w i * X i j * β j) - w i * β₀ := fun i ↦ by
    have hm : w i * ∑ j : Fin p, X i j * β j = ∑ j : Fin p, w i * X i j * β j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j ↦ w i * X i j * β j)]; simp_rw [← Finset.sum_mul]
  rw [show (∑ j : Fin p, (∑ i : Fin n, w i * X i j) / (∑ i : Fin n, w i) * β j) =
      (∑ j : Fin p, (∑ i : Fin n, w i * X i j) * β j) / ∑ i : Fin n, w i by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  field_simp [hw]; ring

/-- Each column of `weightedCenteredDesign w X` has zero $w$-weighted sum. -/
theorem sum_weightedCenteredDesign_eq_zero {w : Fin n → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    (j : Fin p) (hw : ∑ i : Fin n, w i ≠ 0) :
    ∑ i : Fin n, w i * weightedCenteredDesign w X i j = 0 := by
  simp_rw [weightedCenteredDesign_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    weightedMean_apply, mul_div_cancel₀ _ hw, sub_self]

/-- Coordinate-$j$ partial derivative $\partial_j \tilde F^{(t)}(\beta_0, \beta) =
\frac{1}{n} \sum_{i=1}^n w_i X_{ij} (\eta_i - z_i)$ of the IRLS quadratic surrogate. -/
theorem partialCoord_irlsSurrogate (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    partialCoord (irlsSurrogate w z X) j β₀ β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, w i * X i j * (linPred X β₀ β i - z i) := by
  let ej : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j (1 : ℝ)
  have hlin : ∀ (i : Fin n) (s : ℝ),
      (∑ k : Fin p, X i k * (β + s • ej) k) = (∑ k : Fin p, X i k * β k) + s * X i j := by
    intro i s
    simp_rw [show ∀ k : Fin p, (β + s • ej) k = β k + s * ite (k = j) (1 : ℝ) 0 from fun k ↦ by
      simp [ej, PiLp.single_apply], mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_congr rfl fun k _ ↦ show X i k * (s * ite (k = j) (1 : ℝ) 0) =
      ite (k = j) (s * X i j) 0 by split_ifs with hkj <;> [subst hkj; skip] <;> ring]; simp
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ ↦ w i * (z i - β₀ - ∑ k : Fin p, X i k * (β + s • ej) k) ^ 2)
        (2 * (w i * X i j * (linPred X β₀ β i - z i))) 0 := fun i ↦ by
    rw [show (fun s : ℝ ↦ w i * (z i - β₀ - ∑ k : Fin p, X i k * (β + s • ej) k) ^ 2) =
        fun s : ℝ ↦ w i * ((z i - β₀ - ∑ k : Fin p, X i k * β k) - s * X i j) ^ 2 from
      funext fun s ↦ by rw [hlin i s]; ring]
    have hsub : HasDerivAt
        (fun s : ℝ ↦ (z i - β₀ - ∑ k : Fin p, X i k * β k) - s * X i j) (-X i j) 0 := by
      simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (X i j)).const_sub
        (z i - β₀ - ∑ k : Fin p, X i k * β k)
    convert (hsub.pow 2).const_mul (w i) using 1; rw [linPred_apply]; push_cast; ring
  have hmul := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul (2 * (n : ℝ))⁻¹
  rw [show (fun s : ℝ ↦ (2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n, w i * (z i - β₀ - ∑ k : Fin p, X i k * (β + s • ej) k) ^ 2) =
      fun s ↦ irlsSurrogate w z X β₀ (β + s • ej) from
    funext fun s ↦ (irlsSurrogate_apply w z X β₀ (β + s • ej)).symm,
    show (2 * (n : ℝ))⁻¹ * (∑ i : Fin n, 2 * (w i * X i j * (linPred X β₀ β i - z i))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, w i * X i j * (linPred X β₀ β i - z i) by
    rw [← Finset.mul_sum, mul_inv]; ring] at hmul
  rw [partialCoord_apply]; exact hmul.deriv

/-- Intercept–coefficient cross-Hessian $H_{0j}(\tilde F^{(t)}) = \frac{1}{n} \sum_{i=1}^n w_i
X_{ij}$ of the IRLS quadratic surrogate. -/
theorem hessian0j_irlsSurrogate (w z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    hessian0j (irlsSurrogate w z X) j β₀ β = (n : ℝ)⁻¹ * ∑ i : Fin n, w i * X i j := by
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t : ℝ ↦ w i * X i j * (linPred X t β i - z i)) (w i * X i j) β₀ := fun i ↦ by
    simpa [linPred_apply, mul_one] using
      (((hasDerivAt_id β₀).const_add (∑ k : Fin p, X i k * β k)).sub_const (z i)).const_mul
        (w i * X i j)
  rw [hessian0j_apply, show (fun t : ℝ ↦ partialCoord (irlsSurrogate w z X) j t β) =
      fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, w i * X i j * (linPred X t β i - z i) from
    funext fun t ↦ partialCoord_irlsSurrogate w z X j t β]
  exact ((HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹).deriv

/-- Centering features by IRLS-weighted means eliminates intercept–slope cross-curvature:
$H_{0j} = 0$. -/
theorem hessian0j_irlsSurrogate_weightedCenteredDesign_eq_zero {w : Fin n → ℝ}
    (z : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (hw : ∑ i : Fin n, w i ≠ 0) :
    hessian0j (irlsSurrogate w z (weightedCenteredDesign w X)) j β₀ β = 0 := by
  rw [hessian0j_irlsSurrogate, sum_weightedCenteredDesign_eq_zero j hw, mul_zero]

/-- Optimizing the IRLS intercept sets the weighted residual mean to zero iff
$\beta_0 = \hat\beta_0(\beta)$. -/
theorem partialIntercept_irlsSurrogate_eq_zero_iff {w z : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hn : 0 < n) (hw : ∑ i : Fin n, w i ≠ 0) :
    partialIntercept (irlsSurrogate w z X) β₀ β = 0 ↔
      β₀ = weightedInterceptMinimizer w z X β := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [partialIntercept_irlsSurrogate, mul_eq_zero, inv_eq_zero]; simp only [hnR, false_or]
  have hid :=
    add_weightedMean_residual_eq_weightedInterceptMinimizer (w := w) (z := z) (X := X) β₀ β hw
  rw [show (∑ i : Fin n, w i * (linPred X β₀ β i - z i)) =
      -(∑ i : Fin n, w i * (z i - linPred X β₀ β i)) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring, neg_eq_zero]
  refine ⟨fun h0 ↦ by rw [← hid, weightedMean_apply, h0, zero_div, add_zero], fun hβ ↦ ?_⟩
  have hmean : weightedMean w (fun i ↦ z i - linPred X β₀ β i) = 0 := by linarith
  rw [weightedMean_apply, div_eq_zero_iff] at hmean; exact hmean.resolve_right hw

/-- Orthogonal decomposition of the IRLS quadratic surrogate around its weighted-centered inner
Gaussian problem and intercept minimizer. -/
theorem irlsSurrogate_orthogonal_decomp {w z : Fin n → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (hw : ∑ i : Fin n, w i ≠ 0) :
    irlsSurrogate w z X β₀ β =
      irlsSurrogate w (weightedCenteredResponse w z) (weightedCenteredDesign w X) 0 β +
        (2 * (n : ℝ))⁻¹ * (∑ i : Fin n, w i) *
          (β₀ - weightedInterceptMinimizer w z X β) ^ 2 := by
  set βOpt := weightedInterceptMinimizer w z X β
  set rtilde : Fin n → ℝ := fun i ↦
    weightedCenteredResponse w z i - 0 - ∑ j : Fin p, weightedCenteredDesign w X i j * β j
  have hres : ∀ i : Fin n, z i - β₀ - ∑ j : Fin p, X i j * β j = rtilde i - (β₀ - βOpt) :=
    fun i ↦ by dsimp only [rtilde, βOpt]; simp only [weightedCenteredResponse_apply,
      weightedCenteredDesign_apply, weightedInterceptMinimizer_apply, sub_mul,
      Finset.sum_sub_distrib]; ring
  have hsum_z : ∑ i : Fin n, w i * weightedCenteredResponse w z i = 0 := by
    simp_rw [weightedCenteredResponse_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      weightedMean_apply, mul_div_cancel₀ _ hw, sub_self]
  have hsum_rtilde : ∑ i : Fin n, w i * rtilde i = 0 := by
    simp_rw [show ∀ i : Fin n, w i * rtilde i = w i * weightedCenteredResponse w z i -
        ∑ j : Fin p, (w i * weightedCenteredDesign w X i j) * β j from fun i ↦ by
      dsimp only [rtilde]; rw [sub_zero, mul_sub, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring),
      Finset.sum_sub_distrib, hsum_z]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_weightedCenteredDesign_eq_zero _ hw,
      zero_mul, Finset.sum_const_zero, sub_zero]
  rw [irlsSurrogate_apply, irlsSurrogate_apply]
  simp_rw [show ∀ i : Fin n, w i * (z i - β₀ - ∑ j : Fin p, X i j * β j) ^ 2 =
      w i * (rtilde i) ^ 2 - 2 * (β₀ - βOpt) * (w i * rtilde i) +
        w i * (β₀ - βOpt) ^ 2 from fun i ↦ by rw [hres i]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hsum_rtilde, mul_zero, sub_zero]
  dsimp only [rtilde]; simp only [sub_zero]; ring

/-- Minimizing out the intercept yields the intercept-free inner Gaussian surrogate on
`weightedCenteredDesign` and `weightedCenteredResponse`. -/
theorem profiledObjective_irlsSurrogate_eq_weightedCentered {w z : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (β : EuclideanSpace ℝ (Fin p))
    (hw_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i) :
    IsMinOn (fun β₀ ↦ irlsSurrogate w z X β₀ β) Set.univ
        (weightedInterceptMinimizer w z X β) ∧
      profiledObjective (irlsSurrogate w z X) β =
        irlsSurrogate w (weightedCenteredResponse w z) (weightedCenteredDesign w X) 0 β := by
  have hw_ne : ∑ i : Fin n, w i ≠ 0 :=
    fun h ↦ by rw [h, mul_zero] at hw_pos; exact lt_irrefl 0 hw_pos
  have hcoeff_pos : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, w i := by
    rw [show (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, w i = (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, w i)
      by rw [mul_inv]; ring]; positivity
  have hmin : IsMinOn (fun β₀ ↦ irlsSurrogate w z X β₀ β) Set.univ
      (weightedInterceptMinimizer w z X β) := by
    rw [isMinOn_univ_iff]; intro β₀
    rw [irlsSurrogate_orthogonal_decomp β₀ β hw_ne,
      irlsSurrogate_orthogonal_decomp (weightedInterceptMinimizer w z X β) β hw_ne]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    linarith [mul_nonneg hcoeff_pos (sq_nonneg (β₀ - weightedInterceptMinimizer w z X β))]
  refine ⟨hmin, ?_⟩
  rw [profiledObjective_eq_of_isMinOn hmin,
    irlsSurrogate_orthogonal_decomp (weightedInterceptMinimizer w z X β) β hw_ne]; simp

/-- Frisch–Waugh–Lovell conditional intercept minimizer under Gaussian loss:
$\hat\beta_0(\beta) = \bar y - \bar x^\top \beta$. -/
theorem gaussian_condMinimizer_fwl {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    (hn : 0 < n) (β : EuclideanSpace ℝ (Fin p)) :
    let β₀Hat := (n : ℝ)⁻¹ * (∑ i : Fin n, y i) -
      ∑ j : Fin p, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * β j
    IsMinOn (fun β₀ ↦ empiricalLoss gaussianLoss X y β₀ β) Set.univ β₀Hat ∧
      condMinimizer (empiricalLoss gaussianLoss X y) β = β₀Hat := by
  intro β₀Hat; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfun : (fun β₀ ↦ empiricalLoss gaussianLoss X y β₀ β) =
      fun β₀ ↦ irlsSurrogate (fun _ ↦ (1 : ℝ)) y X β₀ β := funext fun β₀ ↦ by
    rw [empiricalLoss_apply, irlsSurrogate_apply]
    simp_rw [show ∀ i : Fin n, gaussianLoss (linPred X β₀ β i) (y i) =
        (1 / 2 : ℝ) * (1 * (y i - β₀ - ∑ j : Fin p, X i j * β j) ^ 2) from fun i ↦ by
      rw [gaussianLoss_apply, linPred_apply]; ring, ← Finset.mul_sum, mul_inv]; ring
  have hw_pos : 0 < (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by simp [Finset.sum_const, hnR]
  have hhat_eq : weightedInterceptMinimizer (fun _ ↦ (1 : ℝ)) y X β = β₀Hat := by
    dsimp only [β₀Hat]
    simp only [weightedInterceptMinimizer_apply, weightedMean_apply, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact congrArg₂ Sub.sub (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hmin : IsMinOn (fun β₀ ↦ empiricalLoss gaussianLoss X y β₀ β) Set.univ β₀Hat := by
    rw [hfun, ← hhat_eq]
    exact (profiledObjective_irlsSurrogate_eq_weightedCentered (z := y) (X := X) β hw_pos).1
  have hsc : StrictConvexOn ℝ Set.univ (fun β₀ ↦ empiricalLoss gaussianLoss X y β₀ β) := by
    rw [hfun]; exact (strictConvexOn_and_isMinOn_newton_irlsSurrogate 0 β hw_pos).1
  exact ⟨hmin, condMinimizer_eq_of_isMinOn hsc hmin⟩

/-- Under Gaussian loss with centered features ($\sum_i X_{ij} = 0$), the optimal unpenalized
intercept decouples from the slopes and equals $\hat\beta_0 = \bar y$. -/
theorem gaussian_intercept_recovery_of_centered {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} (hn : 0 < n) (β : EuclideanSpace ℝ (Fin p))
    (hcenter : ∀ j : Fin p, ∑ i : Fin n, X i j = 0) :
    IsMinOn (fun β₀ ↦ empiricalLoss gaussianLoss X y β₀ β) Set.univ
        ((n : ℝ)⁻¹ * ∑ i : Fin n, y i) ∧
      condMinimizer (empiricalLoss gaussianLoss X y) β = (n : ℝ)⁻¹ * ∑ i : Fin n, y i := by
  have hzero : (∑ j : Fin p, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * β j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hcenter j, mul_zero, zero_mul]
  simpa [hzero] using gaussian_condMinimizer_fwl (X := X) (y := y) hn β

end WeightedCentering

/-! ### Safe Newton intercept variant and Armijo backtracking guarantees -/

section SafeNewtonArmijo

variable {n p : ℕ}

/-- Finite termination of Armijo backtracking along the Newton intercept direction whenever the
intercept slice is differentiable, $\partial_0 F \ne 0$, $H_{00} > 0$, and $c < 1$. -/
theorem exists_armijo_newtonIntercept {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {c β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hdiff : DifferentiableAt ℝ (fun t ↦ F t β) β₀)
    (hc : c < 1) (hgrad : partialIntercept F β₀ β ≠ 0) (h00 : 0 < hessian00 F β₀ β) :
    ∃ m : ℕ, armijoCondition F c ((1 / 2 : ℝ) ^ m)
      (-partialIntercept F β₀ β / hessian00 F β₀ β) β₀ β := by
  set g := partialIntercept F β₀ β; set d := -g / hessian00 F β₀ β
  have hd_slice : HasDerivAt (fun t ↦ F t β) g (β₀ + (0 : ℝ) * d) := by
    simp only [zero_mul, add_zero, g, partialIntercept_apply]; exact hdiff.hasDerivAt
  have hcomp : HasDerivAt (fun α : ℝ ↦ F (β₀ + α * d) β) (g * d) 0 := by
    have hlin : HasDerivAt (fun α : ℝ ↦ β₀ + α * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add β₀
    simpa [Function.comp_def] using hd_slice.comp (0 : ℝ) hlin
  have hgd_neg : g * d < 0 := by
    rw [show g * d = -(g ^ 2 / hessian00 F β₀ β) by dsimp only [d]; ring, neg_lt_zero]
    exact div_pos (sq_pos_of_ne_zero hgrad) h00
  have hpow : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Filter.Eventually.of_forall fun m ↦
        Set.mem_compl_singleton_iff.mpr (pow_ne_zero m (by norm_num))⟩
  obtain ⟨m, hm⟩ := ((hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp hpow |>.eventually
    (isOpen_Iio.mem_nhds (by nlinarith : g * d < c * (g * d)))).exists
  refine ⟨m, ?_⟩; rw [armijoCondition_iff]
  simp only [Function.comp_def, zero_add, zero_mul, add_zero, smul_eq_mul] at hm
  have hpos : 0 < ((1 / 2 : ℝ) ^ m : ℝ) := pow_pos (by norm_num) m
  have hmul := mul_lt_mul_of_pos_left hm hpos
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul; linarith

/-- Any positive Armijo step $\alpha > 0$ along the Newton direction ($c > 0$, $\partial_0 F \ne 0$,
$H_{00} > 0$) decreases $F$ by at least $c \alpha (\partial_0 F)^2 / H_{00}$. -/
theorem strict_decrease_of_armijoCondition_newton {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {c α β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hc : 0 < c) (hα : 0 < α) (hgrad : partialIntercept F β₀ β ≠ 0)
    (h00 : 0 < hessian00 F β₀ β)
    (harm : armijoCondition F c α (-partialIntercept F β₀ β / hessian00 F β₀ β) β₀ β) :
    F (dampedNewtonInterceptUpdate F α β₀ β) β ≤
        F β₀ β - c * α * (partialIntercept F β₀ β) ^ 2 / hessian00 F β₀ β ∧
      F (dampedNewtonInterceptUpdate F α β₀ β) β < F β₀ β := by
  rw [armijoCondition_iff] at harm
  rw [show β₀ + α * (-partialIntercept F β₀ β / hessian00 F β₀ β) =
        dampedNewtonInterceptUpdate F α β₀ β by rw [dampedNewtonInterceptUpdate_apply]; ring,
      show c * α * (-partialIntercept F β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β =
        -(c * α * (partialIntercept F β₀ β) ^ 2 / hessian00 F β₀ β) by ring] at harm
  have hdec : 0 < c * α * (partialIntercept F β₀ β) ^ 2 / hessian00 F β₀ β :=
    div_pos (mul_pos (mul_pos hc hα) (sq_pos_of_ne_zero hgrad)) h00
  exact ⟨by linarith, by linarith⟩

/-- On any IRLS surrogate with positive average weight and $c \le 1/2$, the full Newton step
$\alpha = 1$ satisfies Armijo on the first trial. -/
theorem armijoCondition_newton_irlsSurrogate_first_trial {w z : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {c : ℝ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hc : c ≤ 1 / 2) (hw_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i) :
    armijoCondition (irlsSurrogate w z X) c 1
      (-partialIntercept (irlsSurrogate w z X) β₀ β /
        hessian00 (irlsSurrogate w z X) β₀ β) β₀ β := by
  set Ftilde := irlsSurrogate w z X; set g := partialIntercept Ftilde β₀ β
  set H := hessian00 Ftilde β₀ β
  have hH : 0 < H := by dsimp only [H, Ftilde]; rw [hessian00_irlsSurrogate]; exact hw_pos
  rw [armijoCondition_iff, one_mul]
  have hexp := irlsSurrogate_quadratic_expansion w z X β₀ (β₀ + -g / H) β
  have h1 : g * (β₀ + -g / H - β₀) + (1 / 2 : ℝ) * H * (β₀ + -g / H - β₀) ^ 2 =
      -(1 / 2 : ℝ) * (g ^ 2 / H) := by field_simp [hH.ne']; ring
  have h2 : c * 1 * (-g / H) * g = -c * (g ^ 2 / H) := by ring
  have hnonneg : 0 ≤ g ^ 2 / H := div_nonneg (sq_nonneg g) hH.le
  dsimp only [Ftilde, g, H] at hexp h1 h2 hnonneg ⊢; nlinarith

end SafeNewtonArmijo

/-! ### Canonical GLM link identities, strict convexity, non-vacuity, and logistic example -/

section GLMLinkAndNonVacuity

variable {n p : ℕ}

/-- Canonical binomial logit link $g(\mu) = \log(\mu / (1 - \mu))$ for $\mu \in (0, 1)$. -/
noncomputable def logit (μ : ℝ) : ℝ := Real.log (μ / (1 - μ))

theorem logit_def : logit = fun μ ↦ Real.log (μ / (1 - μ)) := (rfl)

@[simp] theorem logit_apply (μ : ℝ) : logit μ = Real.log (μ / (1 - μ)) := (rfl)

/-- Left-inverse identity $g(g^{-1}(\eta)) = \eta$ for logit and sigmoid. -/
theorem logit_sigmoid (η : ℝ) : logit (Real.sigmoid η) = η := by
  rw [logit_apply]; exact Real.log_sigmoid_div_one_sub η

/-- Right-inverse identity $g^{-1}(g(\mu)) = \mu$ for $\mu \in (0, 1)$. -/
theorem sigmoid_logit {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) : Real.sigmoid (logit μ) = μ := by
  rw [logit_apply]; exact Real.sigmoid_log_div_one_sub hμ0 hμ1

private lemma continuous_sum_fin {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ i : Fin m, Continuous (f i)) : Continuous (fun t ↦ ∑ i : Fin m, f i t) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih => simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih fun i ↦ hf i.succ)

private lemma differentiable_empiricalLoss_intercept {f : ℝ → ℝ → ℝ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i))) :
    Differentiable ℝ (fun β₀ ↦ empiricalLoss f X y β₀ β) := by
  rw [show (fun β₀ ↦ empiricalLoss f X y β₀ β) = fun β₀ ↦ (n : ℝ)⁻¹ *
      ∑ i : Fin n, f ((∑ j : Fin p, X i j * β j) + β₀) (y i) from
    funext fun β₀ ↦ by simp [empiricalLoss_apply, linPred_apply]]
  exact Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦
    (hf₁ i).comp ((differentiable_const _).add differentiable_id)) _

private lemma strictConvexOn_empiricalLoss_intercept_of_pos {f : ℝ → ℝ → ℝ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ (β₀ : ℝ) (i : Fin n),
      DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀ β i))
    (hw : ∀ (β₀ : ℝ) (i : Fin n), 0 < obsWeight f (linPred X β₀ β i) (y i)) :
    StrictConvexOn ℝ Set.univ (fun β₀ ↦ empiricalLoss f X y β₀ β) := by
  refine strictConvexOn_univ_of_deriv2_pos
    (differentiable_empiricalLoss_intercept X y β hf₁).continuous fun β₀ ↦ ?_
  change 0 < deriv (deriv (fun t ↦ empiricalLoss f X y t β)) β₀
  rw [show deriv (fun t ↦ empiricalLoss f X y t β) = fun t ↦ partialIntercept
      (empiricalLoss f X y) t β from funext fun t ↦ (partialIntercept_apply _ t β).symm,
    ← hessian00_apply, hessian00_empiricalLoss hf₁ (hf₂ β₀)]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun i _ ↦ hw β₀ i) ⟨⟨0, hn⟩, mem_univ _⟩)

/-- Strict convexity of the binomial empirical loss intercept slice on nonempty data ($n > 0$). -/
theorem strictConvexOn_binomialEmpiricalLoss_intercept (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    StrictConvexOn ℝ Set.univ (fun β₀ ↦ empiricalLoss binomialLoss X y β₀ β) :=
  strictConvexOn_empiricalLoss_intercept_of_pos hn X y β
    (fun i η ↦ (hasDerivAt_binomialLoss η (y i)).differentiableAt)
    (fun _ i ↦ by
      rw [show deriv (fun η ↦ binomialLoss η (y i)) = fun η ↦ Real.sigmoid η - y i from
        funext fun η ↦ (hasDerivAt_binomialLoss η (y i)).deriv]
      exact (Real.hasDerivAt_sigmoid _).differentiableAt.sub_const (y i))
    (fun _ _ ↦ obsWeight_binomialLoss_pos _ _)

/-- Strict convexity of the Poisson empirical loss intercept slice on nonempty data ($n > 0$). -/
theorem strictConvexOn_poissonEmpiricalLoss_intercept (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    StrictConvexOn ℝ Set.univ (fun β₀ ↦ empiricalLoss poissonLoss X y β₀ β) :=
  strictConvexOn_empiricalLoss_intercept_of_pos hn X y β
    (fun i η ↦ (hasDerivAt_poissonLoss η (y i)).differentiableAt)
    (fun _ i ↦ by
      rw [show deriv (fun η ↦ poissonLoss η (y i)) = fun η ↦ Real.exp η - y i from
        funext fun η ↦ (hasDerivAt_poissonLoss η (y i)).deriv]
      exact (Real.hasDerivAt_exp _).differentiableAt.sub_const (y i))
    (fun _ _ ↦ by rw [obsWeight_poissonLoss]; exact Real.exp_pos _)

/-- In binomial logistic regression ($n > 0$), $\beta_0$ minimizes $t \mapsto F(t, \beta)$ iff
$\frac{1}{n} \sum_i \mathrm{sigmoid}(\eta_i) = \frac{1}{n} \sum_i y_i$. -/
theorem mean_sigmoid_eq_mean_y_of_isMinOn_binomialEmpiricalLoss (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {β₀ : ℝ}
    {β : EuclideanSpace ℝ (Fin p)} :
    IsMinOn (fun t ↦ empiricalLoss binomialLoss X y t β) Set.univ β₀ ↔
      (n : ℝ)⁻¹ * (∑ i : Fin n, Real.sigmoid (linPred X β₀ β i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, y i := by
  have hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ binomialLoss η (y i)) :=
    fun i η ↦ (hasDerivAt_binomialLoss η (y i)).differentiableAt
  have hpI : partialIntercept (empiricalLoss binomialLoss X y) β₀ β =
      (n : ℝ)⁻¹ * (∑ i : Fin n, Real.sigmoid (linPred X β₀ β i)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, y i := by
    rw [partialIntercept_empiricalLoss (fun i ↦ (hf₁ i) _)]
    simp_rw [obsResidual_binomialLoss, Finset.sum_sub_distrib, mul_sub]
  refine ⟨fun hmin ↦ by linarith [partialIntercept_eq_zero_of_isMinOn hmin], fun hmean ↦ ?_⟩
  exact isMinOn_of_partialIntercept_eq_zero
    (strictConvexOn_binomialEmpiricalLoss_intercept hn X y β).convexOn
    (differentiable_empiricalLoss_intercept X y β hf₁ β₀) (by linarith)

/-- Closed-form conditional intercept minimizer for Poisson regression with $\bar y > 0$:
$\beta_0^\star(\beta) = \log\bigl(\bar y / (\frac{1}{n}\sum_i e^{x_i^\top \beta})\bigr)$. -/
theorem poisson_condMinimizer_eq (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    (β : EuclideanSpace ℝ (Fin p)) (hy : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, y i) :
    let β₀Star := Real.log (((n : ℝ)⁻¹ * ∑ i : Fin n, y i) /
      ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (∑ j : Fin p, X i j * β j)))
    IsMinOn (fun t ↦ empiricalLoss poissonLoss X y t β) Set.univ β₀Star ∧
      condMinimizer (empiricalLoss poissonLoss X y) β = β₀Star := by
  intro β₀Star; set μy := (n : ℝ)⁻¹ * ∑ i : Fin n, y i
  set μe := (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (∑ j : Fin p, X i j * β j)
  have hμe_pos : 0 < μe := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩)
  have hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ poissonLoss η (y i)) :=
    fun i η ↦ (hasDerivAt_poissonLoss η (y i)).differentiableAt
  have hstat : partialIntercept (empiricalLoss poissonLoss X y) β₀Star β = 0 := by
    rw [partialIntercept_empiricalLoss (fun i ↦ (hf₁ i) _)]
    simp_rw [show ∀ i : Fin n, obsResidual poissonLoss (linPred X β₀Star β i) (y i) =
        Real.exp (∑ j : Fin p, X i j * β j) * Real.exp β₀Star - y i from fun i ↦ by
      rw [obsResidual_poissonLoss, linPred_apply, Real.exp_add],
      Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, ← mul_assoc]
    change μe * Real.exp β₀Star - μy = 0
    rw [Real.exp_log (div_pos hy hμe_pos), mul_div_cancel₀ _ hμe_pos.ne', sub_self]
  have hsc := strictConvexOn_poissonEmpiricalLoss_intercept hn X y β
  have hmin := isMinOn_of_partialIntercept_eq_zero hsc.convexOn
    (differentiable_empiricalLoss_intercept X y β hf₁ β₀Star) hstat
  exact ⟨hmin, condMinimizer_eq_of_isMinOn hsc hmin⟩

private lemma contDiff_linPred_prod (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ (∑ k : Fin p, X i k * q.2 k) + q.1) :=
  (ContDiff.sum fun k _ ↦ contDiff_const.mul
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).contDiff.comp contDiff_snd |>
      fun h ↦ (ContinuousLinearMap.proj k).contDiff.comp h)).add contDiff_fst

private lemma schurDiag_empiricalLoss_pos_of_ne {f : ℝ → ℝ → ℝ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {j : Fin p}
    {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)} {i₁ i₂ : Fin n} (hX : X i₁ j ≠ X i₂ j)
    (hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ f η (y i)))
    (hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ f η (y i))) (linPred X β₀ β i))
    (hw : ∀ i : Fin n, 0 < obsWeight f (linPred X β₀ β i) (y i)) :
    0 < schurDiag (hessian00 (empiricalLoss f X y) β₀ β)
      (hessian0j (empiricalLoss f X y) j β₀ β) (hessianDiag (empiricalLoss f X y) j β₀ β) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hnR : (n : ℝ) ≠ 0 := hn_pos.ne'
  set w : Fin n → ℝ := fun i ↦ obsWeight f (linPred X β₀ β i) (y i)
  have hW_pos : 0 < ∑ i : Fin n, w i := Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, hn⟩, mem_univ _⟩
  rw [schurDiag_apply, hessian00_empiricalLoss hf₁ hf₂,
    hessian0j_empiricalLoss j hf₁ hf₂, hessianDiag_empiricalLoss j hf₁ hf₂]
  set μw := (∑ i : Fin n, X i j * w i) / ∑ i : Fin n, w i
  rw [show (n : ℝ)⁻¹ * (∑ i : Fin n, X i j ^ 2 * w i) -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * w i) ^ 2 / ((n : ℝ)⁻¹ * ∑ i : Fin n, w i) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (X i j - μw) ^ 2 by
    simp_rw [show ∀ i : Fin n, w i * (X i j - μw) ^ 2 =
        X i j ^ 2 * w i - 2 * μw * (X i j * w i) + μw ^ 2 * w i from fun i ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [μw]; field_simp [hnR, hW_pos.ne']; ring]
  refine mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le
    (sq_nonneg _)) ?_)
  by_cases h1 : X i₁ j = μw
  · exact ⟨i₂, mem_univ _, mul_pos (hw i₂)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr fun h2 ↦ hX (h1.trans h2.symm)))⟩
  · exact ⟨i₁, mem_univ _, mul_pos (hw i₁) (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))⟩

/-- Joint verification of all `first_update_profile_equiv` hypotheses on
`empiricalLoss gaussianLoss X y` whenever column $j$ of $X$ has two distinct entries. -/
theorem gaussian_empiricalLoss_first_update_profile_equiv (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (j : Fin p)
    (βt : EuclideanSpace ℝ (Fin p)) (i₁ i₂ : Fin n) (hX : X i₁ j ≠ X i₂ j) :
    let F := empiricalLoss gaussianLoss X y
    let β₀t := (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - ∑ k : Fin p, X i k * βt k)
    ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) ∧
      (∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β)) ∧
      IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t ∧ 0 < hessian00 F β₀t βt ∧
      0 < schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt) (hessianDiag F j β₀t βt) ∧
      partialCoord F j β₀t βt =
        deriv (fun s : ℝ ↦ profiledObjective F (βt + s • EuclideanSpace.single j (1 : ℝ))) 0 := by
  intro F β₀t; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ gaussianLoss η (y i)) :=
    fun i η ↦ (hasDerivAt_gaussianLoss η (y i)).differentiableAt
  have hf₂ : ∀ (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n),
      DifferentiableAt ℝ (deriv (fun η ↦ gaussianLoss η (y i))) (linPred X β₀ β i) := fun _ _ i ↦
    by rw [show deriv (fun η ↦ gaussianLoss η (y i)) = fun η ↦ η - y i from funext fun η ↦
      (hasDerivAt_gaussianLoss η (y i)).deriv]; exact differentiableAt_id.sub_const (y i)
  have hF_cd : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) := by
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) = fun q ↦ (n : ℝ)⁻¹ *
        ∑ i : Fin n, (1 / 2 : ℝ) * (y i - ((∑ k : Fin p, X i k * q.2 k) + q.1)) ^ 2 by
      ext q; simp [F]]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul ((contDiff_const.sub (contDiff_linPred_prod X i)).pow 2))
  have hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β) :=
    fun β ↦ strictConvexOn_empiricalLoss_intercept_of_pos hn X y β hf₁
      (fun β₀ i ↦ hf₂ β₀ β i) (fun _ _ ↦ by rw [obsWeight_gaussianLoss]; exact one_pos)
  have hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t := by
    convert (gaussian_condMinimizer_fwl (X := X) (y := y) hn βt).1 using 1
    dsimp only [β₀t]; simp_rw [Finset.sum_sub_distrib, mul_sub]; congr 1
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]; ring
  have h00 : 0 < hessian00 F β₀t βt := by
    dsimp only [F]; rw [hessian00_empiricalLoss hf₁ (hf₂ β₀t βt)]
    simp [obsWeight_gaussianLoss, Finset.sum_const, hnR]
  have hschur := schurDiag_empiricalLoss_pos_of_ne hn hX hf₁ (hf₂ β₀t βt)
    (fun _ ↦ by rw [obsWeight_gaussianLoss]; exact one_pos)
  exact ⟨hF_cd, hconv, hmin, h00, hschur,
    (first_update_profile_equiv j hF_cd hconv hmin h00 hschur).2.2.1⟩

/-- Joint verification of all `first_update_profile_equiv` hypotheses on
`empiricalLoss binomialLoss X y` for $n > 0$, $0 < \bar y < 1$, and nonconstant column $j$,
constructing $\beta_0^{(t)}$ via IVT. -/
theorem binomial_empiricalLoss_first_update_profile_equiv (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (j : Fin p)
    (βt : EuclideanSpace ℝ (Fin p))
    (hy0 : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, y i)
    (hy1 : (n : ℝ)⁻¹ * ∑ i : Fin n, y i < 1)
    (i₁ i₂ : Fin n) (hX : X i₁ j ≠ X i₂ j) :
    let F := empiricalLoss binomialLoss X y
    ∃ β₀t : ℝ,
      ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) ∧
        (∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β)) ∧
        IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t ∧ 0 < hessian00 F β₀t βt ∧
        0 < schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt) (hessianDiag F j β₀t βt) ∧
        partialCoord F j β₀t βt =
          deriv (fun s : ℝ ↦ profiledObjective F (βt + s • EuclideanSpace.single j (1 : ℝ))) 0 := by
  intro F; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hnR : (n : ℝ) ≠ 0 := hn_pos.ne'
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  set s : Fin n → ℝ := fun i ↦ ∑ k : Fin p, X i k * βt k; set μy := (n : ℝ)⁻¹ * ∑ i : Fin n, y i
  set sMin := Finset.univ.inf' huniv_ne s; set sMax := Finset.univ.sup' huniv_ne s
  have hs_min_le_max : sMin ≤ sMax :=
    (Finset.inf'_le s (mem_univ ⟨0, hn⟩)).trans (Finset.le_sup' s (mem_univ ⟨0, hn⟩))
  set a := logit μy - sMax; set b := logit μy - sMin
  let gMean : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sigmoid (linPred X t βt i)
  have hg_cont : Continuous gMean := continuous_const.mul (continuous_sum_fin fun i ↦
    continuous_sigmoid.comp (by simp_rw [linPred_apply]; exact continuous_const.add continuous_id))
  have havg : (n : ℝ)⁻¹ * ∑ _i : Fin n, μy = μy := by simp [Finset.sum_const, hnR]
  have hg_a : gMean a ≤ μy := havg ▸ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
    rw [linPred_apply, ← sigmoid_logit hy0 hy1]; apply Real.sigmoid_le
    have hi : s i ≤ sMax := Finset.le_sup' s (mem_univ i); dsimp only [a, s] at hi ⊢; linarith)
    (inv_nonneg.mpr hn_pos.le)
  have hg_b : μy ≤ gMean b := havg ▸ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
    rw [linPred_apply, ← sigmoid_logit hy0 hy1]; apply Real.sigmoid_le
    have hi : sMin ≤ s i := Finset.inf'_le s (mem_univ i); dsimp only [b, s] at hi ⊢; linarith)
    (inv_nonneg.mpr hn_pos.le)
  obtain ⟨β₀t, _, hβ₀t_eq⟩ := intermediate_value_Icc
    (by dsimp only [a, b]; linarith : a ≤ b) hg_cont.continuousOn ⟨hg_a, hg_b⟩
  have hmin := (mean_sigmoid_eq_mean_y_of_isMinOn_binomialEmpiricalLoss hn).mpr hβ₀t_eq
  have hF_cd : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) := by
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) = fun q ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (Real.log (1 + Real.exp ((∑ k : Fin p, X i k * q.2 k) + q.1)) -
          ((∑ k : Fin p, X i k * q.2 k) + q.1) * y i) by ext q; simp [F, binomialLoss_apply]]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦
      (((contDiff_const.add (contDiff_linPred_prod X i).exp).log fun _ ↦ by positivity).sub
        ((contDiff_linPred_prod X i).mul contDiff_const)))
  have hconv := strictConvexOn_binomialEmpiricalLoss_intercept hn X y
  have hf₁ : ∀ i : Fin n, Differentiable ℝ (fun η ↦ binomialLoss η (y i)) :=
    fun i η ↦ (hasDerivAt_binomialLoss η (y i)).differentiableAt
  have hf₂ : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun η ↦ binomialLoss η (y i)))
      (linPred X β₀t βt i) := fun i ↦ by
    rw [show deriv (fun η ↦ binomialLoss η (y i)) = fun η ↦ Real.sigmoid η - y i from
      funext fun η ↦ (hasDerivAt_binomialLoss η (y i)).deriv]
    exact (Real.hasDerivAt_sigmoid _).differentiableAt.sub_const (y i)
  have h00 : 0 < hessian00 F β₀t βt := by
    dsimp only [F]; rw [hessian00_empiricalLoss hf₁ hf₂]
    exact mul_pos (inv_pos.mpr hn_pos)
      (Finset.sum_pos (fun i _ ↦ obsWeight_binomialLoss_pos _ _) huniv_ne)
  have hschur :=
    schurDiag_empiricalLoss_pos_of_ne hn hX hf₁ hf₂ (fun _ ↦ obsWeight_binomialLoss_pos _ _)
  exact ⟨β₀t, hF_cd, hconv, hmin, h00, hschur,
    (first_update_profile_equiv j hF_cd hconv hmin h00 hschur).2.2.1⟩

/-- 30-observation design matrix with ten observations at each feature value $x = 0, 1, 2$. -/
def logisticExampleDesign : Matrix (Fin 30) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ((i.val / 10 : ℕ) : ℝ)

theorem logisticExampleDesign_def :
    logisticExampleDesign = Matrix.of fun i _ ↦ ((i.val / 10 : ℕ) : ℝ) := (rfl)

@[simp] theorem logisticExampleDesign_apply (i : Fin 30) (j : Fin 1) :
    logisticExampleDesign i j = ((i.val / 10 : ℕ) : ℝ) := (rfl)

/-- Binary response vector for the 30-observation logistic example (sum $4 / 30 = 2 / 15$). -/
def logisticExampleResponse (i : Fin 30) : ℝ :=
  if i.val = 0 ∨ i.val = 10 ∨ i.val = 20 ∨ i.val = 21 then 1 else 0

theorem logisticExampleResponse_def : logisticExampleResponse =
    fun i : Fin 30 ↦ if i.val = 0 ∨ i.val = 10 ∨ i.val = 20 ∨ i.val = 21 then 1 else 0 := (rfl)

@[simp] theorem logisticExampleResponse_apply (i : Fin 30) : logisticExampleResponse i =
    if i.val = 0 ∨ i.val = 10 ∨ i.val = 20 ∨ i.val = 21 then 1 else 0 := (rfl)

private lemma sum_fin30_div10 (g : ℕ → ℝ) :
    (∑ i : Fin 30, g (i.val / 10)) = 10 * g 0 + 10 * g 1 + 10 * g 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k / 10)) 30]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num; ring

private lemma sum_logisticExampleResponse : (∑ i : Fin 30, logisticExampleResponse i) = 4 := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, logisticExampleResponse_apply]; norm_num

/-- Observed positive proportion $\bar y = 4 / 30$ and conditional intercept optimality
characterization for the 30-observation logistic example. -/
theorem logisticExample_mean_response (b : EuclideanSpace ℝ (Fin 1)) (a : ℝ) :
    (30 : ℝ)⁻¹ * (∑ i : Fin 30, logisticExampleResponse i) = 4 / 30 ∧
      (IsMinOn (fun t ↦
          empiricalLoss binomialLoss logisticExampleDesign logisticExampleResponse t b)
        Set.univ a ↔
        (30 : ℝ)⁻¹ * (∑ i : Fin 30, Real.sigmoid (linPred logisticExampleDesign a b i)) =
          4 / 30) := by
  have hmean : (30 : ℝ)⁻¹ * (∑ i : Fin 30, logisticExampleResponse i) = 4 / 30 := by
    rw [sum_logisticExampleResponse]; ring
  refine ⟨hmean, ?_⟩
  rw [mean_sigmoid_eq_mean_y_of_isMinOn_binomialEmpiricalLoss (by decide : 0 < 30)]
  push_cast; rw [hmean]

private lemma logisticExample_hlin (t : ℝ) (i : Fin 30) :
    linPred logisticExampleDesign t (EuclideanSpace.single 0 (1 : ℝ)) i =
      ((i.val / 10 : ℕ) : ℝ) + t := by
  have hb0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  rw [linPred_apply, Fin.sum_univ_one, logisticExampleDesign_apply, hb0, mul_one]

private lemma logisticExample_hH00_eq (t : ℝ) :
    hessian00 (empiricalLoss binomialLoss logisticExampleDesign logisticExampleResponse) t
        (EuclideanSpace.single 0 (1 : ℝ)) = (1 / 3 : ℝ) *
      (Real.sigmoid t * (1 - Real.sigmoid t) + Real.sigmoid (1 + t) * (1 - Real.sigmoid (1 + t)) +
        Real.sigmoid (2 + t) * (1 - Real.sigmoid (2 + t))) := by
  have hf₁ : ∀ i : Fin 30, Differentiable ℝ (fun η ↦ binomialLoss η (logisticExampleResponse i)) :=
    fun i η ↦ (hasDerivAt_binomialLoss η _).differentiableAt
  have hf₂ : ∀ i : Fin 30,
      DifferentiableAt ℝ (deriv (fun η ↦ binomialLoss η (logisticExampleResponse i)))
        (linPred logisticExampleDesign t (EuclideanSpace.single 0 (1 : ℝ)) i) := fun i ↦ by
    rw [show deriv (fun η ↦ binomialLoss η (logisticExampleResponse i)) =
        fun η ↦ Real.sigmoid η - logisticExampleResponse i from
      funext fun η ↦ (hasDerivAt_binomialLoss η _).deriv]
    exact (Real.hasDerivAt_sigmoid _).differentiableAt.sub_const _
  rw [hessian00_empiricalLoss hf₁ hf₂]
  rw [Finset.sum_congr rfl fun i _ ↦ show obsWeight binomialLoss
        (linPred logisticExampleDesign t (EuclideanSpace.single 0 (1 : ℝ)) i)
        (logisticExampleResponse i) =
      (fun k : ℕ ↦ Real.sigmoid ((k : ℝ) + t) * (1 - Real.sigmoid ((k : ℝ) + t))) (i.val / 10)
    by rw [obsWeight_binomialLoss, logisticExample_hlin t i],
    sum_fin30_div10 (fun k : ℕ ↦ Real.sigmoid ((k : ℝ) + t) * (1 - Real.sigmoid ((k : ℝ) + t)))]
  norm_num; ring

private lemma logisticExample_hpI_eq (t : ℝ) :
    partialIntercept (empiricalLoss binomialLoss logisticExampleDesign logisticExampleResponse) t
        (EuclideanSpace.single 0 (1 : ℝ)) = (1 / 30 : ℝ) *
      (10 * Real.sigmoid t + 10 * Real.sigmoid (1 + t) + 10 * Real.sigmoid (2 + t) - 4) := by
  have hf₁ : ∀ i : Fin 30, Differentiable ℝ (fun η ↦ binomialLoss η (logisticExampleResponse i)) :=
    fun i η ↦ (hasDerivAt_binomialLoss η _).differentiableAt
  rw [partialIntercept_empiricalLoss (fun i ↦ (hf₁ i) _)]
  simp_rw [obsResidual_binomialLoss, Finset.sum_sub_distrib, sum_logisticExampleResponse]
  rw [Finset.sum_congr rfl fun i _ ↦
      (show Real.sigmoid (linPred logisticExampleDesign t (EuclideanSpace.single 0 (1 : ℝ)) i) =
        (fun k : ℕ ↦ Real.sigmoid ((k : ℝ) + t)) (i.val / 10) by rw [logisticExample_hlin t i]),
    sum_fin30_div10 (fun k : ℕ ↦ Real.sigmoid ((k : ℝ) + t))]
  norm_num

/-- Complete analytical verification of the 30-observation logistic example at $(a, b) = (-2, 1)$:
$0 < H_{00}(-2, 1) < 1 / 4$, $\partial_a F(-2, 1) > 0$, all three updates decrease the loss, full
Newton satisfies Armijo for $c \le 1/2$, and $a_{\mathrm{exact}} < a_{\mathrm{Newton}} <
a_{\mathrm{grad}} < -2$ with strict slope-gradient ordering. -/
theorem logisticExample_updates_and_armijo :
    let F := empiricalLoss binomialLoss logisticExampleDesign logisticExampleResponse
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let aGrad := gradientInterceptUpdate F (1 / 4) (-2) b
    let aNewt := newtonInterceptUpdate F (-2) b
    let aExact := condMinimizer F b
    0 < hessian00 F (-2) b ∧ hessian00 F (-2) b < 1 / 4 ∧ 0 < partialIntercept F (-2) b ∧
      F aGrad b < F (-2) b ∧ F aNewt b < F (-2) b ∧ F aExact b < F (-2) b ∧
      (∀ c : ℝ, c ≤ 1 / 2 →
        armijoCondition F c 1 (-partialIntercept F (-2) b / hessian00 F (-2) b) (-2) b) ∧
      aExact < aNewt ∧ aNewt < aGrad ∧ aGrad < -2 ∧
      partialCoord F 0 aExact b < partialCoord F 0 aNewt b ∧
      partialCoord F 0 aNewt b < partialCoord F 0 aGrad b ∧
      partialCoord F 0 aGrad b < partialCoord F 0 (-2) b := by
  intro F b aGrad aNewt aExact
  have hf₁ : ∀ i : Fin 30, Differentiable ℝ (fun η ↦ binomialLoss η (logisticExampleResponse i)) :=
    fun i η ↦ (hasDerivAt_binomialLoss η _).differentiableAt
  have hF_rw : F = empiricalLoss binomialLoss logisticExampleDesign logisticExampleResponse := rfl
  have hb_rw : b = EuclideanSpace.single 0 (1 : ℝ) := rfl
  have h00_pos : 0 < hessian00 F (-2) b := by
    rw [hF_rw, hb_rw, logisticExample_hH00_eq (-2)]
    have hp : ∀ t : ℝ, 0 < Real.sigmoid t * (1 - Real.sigmoid t) := fun t ↦ by
      have h := obsWeight_binomialLoss_pos t 0; rwa [obsWeight_binomialLoss] at h
    exact mul_pos (by norm_num) (add_pos (add_pos (hp (-2)) (hp (1 + (-2)))) (hp (2 + (-2))))
  have h00_lt : hessian00 F (-2) b < 1 / 4 := by
    rw [hF_rw, hb_rw, logisticExample_hH00_eq (-2)]
    have hs_lt : Real.sigmoid (-2) < 1 / 2 := by
      have h := Real.sigmoid_lt (by norm_num : (-2 : ℝ) < 0); rw [Real.sigmoid_zero] at h; linarith
    have hstrict : Real.sigmoid (-2) * (1 - Real.sigmoid (-2)) < 1 / 4 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hs_lt)]
    have hle1 := obsWeight_binomialLoss_le_quarter (1 + (-2)) 0
    have hle2 := obsWeight_binomialLoss_le_quarter (2 + (-2)) 0
    rw [obsWeight_binomialLoss] at hle1 hle2; linarith
  have hg_pos : 0 < partialIntercept F (-2) b := by
    rw [hF_rw, hb_rw, logisticExample_hpI_eq (-2)]
    have hs0 := Real.sigmoid_pos (-2); have hs1 := Real.sigmoid_pos (1 + (-2))
    have hs2 : Real.sigmoid (2 + (-2)) = 1 / 2 := by norm_num [Real.sigmoid_zero]
    rw [hs2]; exact mul_pos (by norm_num) (by norm_num at *; linarith)
  have hw_mono : ∀ {u v : ℝ}, u < v → v ≤ 0 →
      Real.sigmoid u * (1 - Real.sigmoid u) < Real.sigmoid v * (1 - Real.sigmoid v) := by
    intro u v huv hv0; have hsu_lt := Real.sigmoid_lt huv
    have hsv_le : Real.sigmoid v ≤ 1 / 2 := by
      have h0 := Real.sigmoid_le hv0; rw [Real.sigmoid_zero] at h0; linarith
    rw [← sub_pos, show Real.sigmoid v * (1 - Real.sigmoid v) -
        Real.sigmoid u * (1 - Real.sigmoid u) =
      (Real.sigmoid v - Real.sigmoid u) * (1 - (Real.sigmoid u + Real.sigmoid v)) by ring]
    exact mul_pos (sub_pos.mpr hsu_lt) (by linarith)
  have hH00_strict_mono : ∀ {t : ℝ}, t < -2 → hessian00 F t b < hessian00 F (-2) b := by
    intro t ht; dsimp only [F, b]; rw [logisticExample_hH00_eq, logisticExample_hH00_eq]
    have h1 := hw_mono ht (by norm_num)
    have h2 := hw_mono (by linarith : 1 + t < 1 + (-2)) (by norm_num : 1 + (-2 : ℝ) ≤ 0)
    have h3 := hw_mono (by linarith : 2 + t < 2 + (-2)) (by norm_num : 2 + (-2 : ℝ) ≤ 0)
    exact mul_lt_mul_of_pos_left (add_lt_add (add_lt_add h1 h2) h3) (by norm_num)
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ F s b) (partialIntercept F t b) t := fun t ↦ by
    rw [partialIntercept_apply]; exact (differentiable_empiricalLoss_intercept logisticExampleDesign
      logisticExampleResponse b hf₁ t).hasDerivAt
  have hpI_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ partialIntercept F s b) (hessian00 F t b) t :=
    fun t ↦ by
      rw [hessian00_apply]; refine DifferentiableAt.hasDerivAt ?_
      rw [funext fun s ↦ logisticExample_hpI_eq s]
      have hs : ∀ c : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ Real.sigmoid (c + s)) t := fun c ↦
        (Real.hasDerivAt_sigmoid _).differentiableAt.comp t
          ((differentiableAt_const c).add differentiableAt_id)
      exact (((((Real.hasDerivAt_sigmoid t).differentiableAt.const_mul 10).add
        ((hs 1).const_mul 10)).add ((hs 2).const_mul 10)).sub_const 4).const_mul _
  set g := partialIntercept F (-2) b; set H := hessian00 F (-2) b
  have htaylor_upper : ∀ {δ : ℝ}, δ < 0 →
      F (-2 + δ) b ≤ F (-2) b + g * δ + (1 / 2 : ℝ) * H * δ ^ 2 := fun {δ} hδ ↦ by
    let R' : ℝ → ℝ := fun t ↦ g + H * (t + 2) - partialIntercept F t b
    have hR'_deriv : ∀ t : ℝ, HasDerivAt R' (H - hessian00 F t b) t := fun t ↦
      (by simpa [mul_one] using
        (((hasDerivAt_id t).add_const (2 : ℝ)).const_mul H).const_add g :
          HasDerivAt (fun s ↦ g + H * (s + 2)) H t).sub (hpI_deriv t)
    have hR'_mono : MonotoneOn R' (Set.Iic (-2)) := monotoneOn_of_deriv_nonneg (convex_Iic (-2))
      (fun t _ ↦ (hR'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hR'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hR'_deriv t).deriv]
        rcases lt_or_eq_of_le (interior_subset ht) with hlt | rfl
        exacts [by linarith [hH00_strict_mono hlt], sub_nonneg.mpr le_rfl]
    let negR : ℝ → ℝ := fun t ↦ F t b - (F (-2) b + g * (t + 2) + (1 / 2 : ℝ) * H * (t + 2) ^ 2)
    have hnegR_deriv : ∀ t : ℝ, HasDerivAt negR (-R' t) t := fun t ↦ by
      have hu : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
      have h1 : HasDerivAt (fun s : ℝ ↦ g * (s + 2)) g t := by simpa [mul_one] using hu.const_mul g
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * H * (s + 2) ^ 2) (H * (t + 2)) t := by
        convert (hu.pow 2).const_mul ((1 / 2 : ℝ) * H) using 1; push_cast; ring
      have hq : HasDerivAt (fun s ↦ F (-2) b + g * (s + 2) + (1 / 2 : ℝ) * H * (s + 2) ^ 2)
          (g + H * (t + 2)) t := by convert (h1.const_add (F (-2) b)).add h2 using 1
      convert (hF_deriv t).sub hq using 1; dsimp only [R']; ring
    have hnegR_mono : MonotoneOn negR (Set.Iic (-2)) := monotoneOn_of_deriv_nonneg (convex_Iic (-2))
      (fun t _ ↦ (hnegR_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hnegR_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hnegR_deriv t).deriv]
        have hle := hR'_mono (interior_subset ht) (Set.mem_Iic.mpr le_rfl) (interior_subset ht)
        have hm2 : R' (-2) = 0 := by dsimp only [R', g]; ring
        linarith
    have hle := hnegR_mono (Set.mem_Iic.mpr (by linarith : -2 + δ ≤ -2))
      (Set.mem_Iic.mpr le_rfl) (by linarith)
    dsimp only [negR] at hle; linarith
  have harm_all : ∀ c : ℝ, c ≤ 1 / 2 → armijoCondition F c 1 (-g / H) (-2) b := fun c hc ↦ by
    rw [armijoCondition_iff, one_mul]
    have hup := htaylor_upper (div_neg_of_neg_of_pos (neg_neg_of_pos hg_pos) h00_pos)
    have h1 : g * (-g / H) + (1 / 2 : ℝ) * H * (-g / H) ^ 2 = -(1 / 2 : ℝ) * (g ^ 2 / H) := by
      field_simp [h00_pos.ne']; ring
    have h2 : c * 1 * (-g / H) * g = -c * (g ^ 2 / H) := by ring
    change F (-2 + -g / H) b ≤ F (-2) b + c * 1 * (-g / H) * g
    nlinarith [div_nonneg (sq_nonneg g) h00_pos.le]
  have hdec_newt : F aNewt b < F (-2) b := by
    have h := (strict_decrease_of_armijoCondition_newton (c := 1 / 2) (α := 1)
      (by norm_num) one_pos hg_pos.ne' h00_pos (harm_all (1 / 2) le_rfl)).2
    rwa [dampedNewtonInterceptUpdate_one] at h
  have hdec_grad : F aGrad b < F (-2) b := by
    have hup := htaylor_upper (by linarith : -4 * g < 0)
    rw [show -2 + (-4 * g) = aGrad by
      dsimp only [aGrad, g]; rw [gradientInterceptUpdate_apply]; ring] at hup
    nlinarith [sq_pos_of_pos hg_pos]
  have hmean_ex := (logisticExample_mean_response b 0).1
  obtain ⟨a₀, _, hsc_all, ha₀_min, _, _, _⟩ :=
    binomial_empiricalLoss_first_update_profile_equiv (by decide : 0 < 30)
      logisticExampleDesign logisticExampleResponse 0 b
      (by push_cast; rw [hmean_ex]; norm_num) (by push_cast; rw [hmean_ex]; norm_num)
      ⟨0, by decide⟩ ⟨10, by decide⟩ (by simp [logisticExampleDesign_apply])
  have haExact_min : IsMinOn (fun t ↦ F t b) Set.univ aExact := by
    rw [show aExact = a₀ from condMinimizer_eq_of_isMinOn (hsc_all b) ha₀_min]; exact ha₀_min
  have hdec_exact : F aExact b < F (-2) b := by
    rcases lt_or_eq_of_le (isMinOn_iff.mp haExact_min (-2) (mem_univ _)) with hlt | heq
    · exact hlt
    · have hm2_min : IsMinOn (fun t ↦ F t b) Set.univ (-2) := isMinOn_iff.mpr fun t _ ↦ by
        have ht := isMinOn_iff.mp haExact_min t (mem_univ t); linarith
      linarith [partialIntercept_eq_zero_of_isMinOn hm2_min, hg_pos]
  have haGrad_lt_m2 : aGrad < -2 := by
    dsimp only [aGrad]; rw [gradientInterceptUpdate_apply]; linarith [hg_pos]
  have haNewt_lt_aGrad : aNewt < aGrad := by
    dsimp only [aNewt, aGrad]; rw [newtonInterceptUpdate_apply, gradientInterceptUpdate_apply]
    linarith [div_lt_div_of_pos_left hg_pos h00_pos h00_lt]
  have haNewt_lt_m2 := haNewt_lt_aGrad.trans haGrad_lt_m2
  have hg_aNewt_pos : 0 < partialIntercept F aNewt b := by
    obtain ⟨ξ, hξ_mem, hξ_mvt⟩ := exists_hasDerivAt_eq_slope (fun s ↦ partialIntercept F s b)
      (fun t ↦ hessian00 F t b) haNewt_lt_m2
      (fun t _ ↦ (hpI_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hpI_deriv t)
    have hstep_pos : 0 < -2 - aNewt := sub_pos.mpr haNewt_lt_m2
    rw [eq_div_iff hstep_pos.ne'] at hξ_mvt
    have hprod_lt : hessian00 F ξ b * (-2 - aNewt) < g := by
      rw [show -2 - aNewt = g / H by dsimp only [aNewt]; rw [newtonInterceptUpdate_apply]; ring]
      calc hessian00 F ξ b * (g / H) < H * (g / H) :=
            mul_lt_mul_of_pos_right (hH00_strict_mono hξ_mem.2) (div_pos hg_pos h00_pos)
        _ = g := mul_div_cancel₀ g h00_pos.ne'
    linarith
  have haExact_lt_aNewt : aExact < aNewt := by
    have hg_exact : partialIntercept F aExact b = 0 :=
      partialIntercept_eq_zero_of_isMinOn haExact_min
    by_contra hnot; push Not at hnot
    have hpI_mono : Monotone (fun t ↦ partialIntercept F t b) := by
      rw [show (fun t ↦ partialIntercept F t b) = deriv (fun t ↦ F t b) from
        funext fun t ↦ partialIntercept_apply F t b]
      exact monotoneOn_univ.mp
        ((hsc_all b).convexOn.monotoneOn_deriv fun t _ ↦ (hF_deriv t).differentiableAt)
    linarith [hpI_mono hnot]
  have hpC_strictMono : StrictMono (fun t : ℝ ↦ partialCoord F 0 t b) := fun t₁ t₂ ht ↦ by
    dsimp only [F]; rw [partialCoord_empiricalLoss 0 (fun i ↦ (hf₁ i) _),
      partialCoord_empiricalLoss 0 (fun i ↦ (hf₁ i) _)]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ ?_)
      ⟨⟨10, by decide⟩, mem_univ _, ?_⟩) (by positivity)
    · simp only [logisticExampleDesign_apply, obsResidual_binomialLoss]
      rw [hb_rw, logisticExample_hlin, logisticExample_hlin]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.sigmoid_le (by linarith)) _) (Nat.cast_nonneg _)
    · simp only [logisticExampleDesign_apply, obsResidual_binomialLoss]
      rw [hb_rw, logisticExample_hlin, logisticExample_hlin]; norm_num
      exact Real.sigmoid_lt (by linarith)
  exact ⟨h00_pos, h00_lt, hg_pos, hdec_grad, hdec_newt, hdec_exact, harm_all,
    haExact_lt_aNewt, haNewt_lt_aGrad, haGrad_lt_m2,
    hpC_strictMono haExact_lt_aNewt, hpC_strictMono haNewt_lt_aGrad,
    hpC_strictMono haGrad_lt_m2⟩

end GLMLinkAndNonVacuity

/-! ### Fenchel weak duality, dual rescaling, and shared suboptimality certificate -/

section SharedSuboptimalityCertificate

variable {n p : ℕ}

/-- Scalar Fenchel conjugate
$f^*(\theta; y) = \sup_{\eta \in \mathbb{R}} (\eta \theta - f(\eta; y))$
via `TauCeti.fenchelConjugate`. -/
noncomputable def glmFenchelConjugate (f : ℝ → ℝ → ℝ) (y θ : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun η ↦ (f η y : EReal)) θ

theorem glmFenchelConjugate_def (f : ℝ → ℝ → ℝ) : glmFenchelConjugate f = fun y θ ↦
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun η ↦ (f η y : EReal)) θ := (rfl)

@[simp] theorem glmFenchelConjugate_apply (f : ℝ → ℝ → ℝ) (y θ : ℝ) : glmFenchelConjugate f y θ =
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun η ↦ (f η y : EReal)) θ := (rfl)

/-- Dual feasibility predicate for $\ell_1$-penalized GLMs with unpenalized intercept:
$\sum_{i=1}^n \Theta_i = 0$ and $\max_j |(X^\top \Theta)_j| \le \lambda$. -/
def glmDualFeasible (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (Θ : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, Θ i = 0) ∧ ∀ j : Fin p, |∑ i : Fin n, X i j * Θ i| ≤ lam

theorem glmDualFeasible_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : glmDualFeasible X lam =
    fun Θ ↦ (∑ i : Fin n, Θ i = 0) ∧ ∀ j : Fin p, |∑ i : Fin n, X i j * Θ i| ≤ lam := (rfl)

@[simp] theorem glmDualFeasible_iff (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (Θ : Fin n → ℝ) :
    glmDualFeasible X lam Θ ↔
      (∑ i : Fin n, Θ i = 0) ∧ ∀ j : Fin p, |∑ i : Fin n, X i j * Θ i| ≤ lam := Iff.rfl

/-- Real-valued Fenchel dual objective $D(\Theta) = -\frac{1}{n} \sum_{i=1}^n f^*(n \Theta_i; y_i)$.

Because `(⊤ : EReal).toReal = 0` in Lean, this real-valued carrier assigns `0` to out-of-domain
terms where $n \Theta_i \notin \mathrm{dom}\, f^*(\cdot; y_i)$; see `glmDualDomainFeasible` and
`glmDualObjectiveEReal` for the extended-real dual objective returning `⊥` outside the domain. -/
noncomputable def glmDualObjective (f : ℝ → ℝ → ℝ) (y Θ : Fin n → ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i : Fin n, (glmFenchelConjugate f (y i) ((n : ℝ) * Θ i)).toReal

theorem glmDualObjective_def (f : ℝ → ℝ → ℝ) (y : Fin n → ℝ) : glmDualObjective f y = fun Θ ↦
    -(n : ℝ)⁻¹ * ∑ i : Fin n, (glmFenchelConjugate f (y i) ((n : ℝ) * Θ i)).toReal := (rfl)

@[simp] theorem glmDualObjective_apply (f : ℝ → ℝ → ℝ) (y Θ : Fin n → ℝ) : glmDualObjective f y Θ =
    -(n : ℝ)⁻¹ * ∑ i : Fin n, (glmFenchelConjugate f (y i) ((n : ℝ) * Θ i)).toReal := (rfl)

/-- Fenchel weak duality $D(\Theta) \le P(\beta_0, \beta)$ for dual-feasible $\Theta$ with
$n \Theta_i \in \mathrm{dom}\, f^*(\cdot; y_i)$. -/
theorem glmDualObjective_le_primalObjective {f : ℝ → ℝ → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y Θ : Fin n → ℝ} {lam : ℝ}
    (hn : 0 < n) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hfeas : glmDualFeasible X lam Θ)
    (hdom : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) ≠ ⊤) :
    glmDualObjective f y Θ ≤
      primalObjective (empiricalLoss f X y) (fun _ u ↦ lam * |u|) β₀ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hnR : (n : ℝ) ≠ 0 := hn_pos.ne'
  obtain ⟨hsum0, hbox⟩ := hfeas
  have hfy : ∀ i : Fin n, -(glmFenchelConjugate f (y i) ((n : ℝ) * Θ i)).toReal ≤
      f (linPred X β₀ β i) (y i) - linPred X β₀ β i * ((n : ℝ) * Θ i) := fun i ↦ by
    have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (f := fun η ↦ (f η (y i) : EReal)) (x := linPred X β₀ β i) (y := (n : ℝ) * Θ i)
      (EReal.coe_ne_top _) (by simpa [glmFenchelConjugate_apply] using hdom i)
    simp only [LinearMap.mul_apply', EReal.toReal_coe] at h
    rw [glmFenchelConjugate_apply]; linarith
  have hsum_le : -(n : ℝ)⁻¹ * ∑ i : Fin n, (glmFenchelConjugate f (y i) ((n : ℝ) * Θ i)).toReal ≤
      empiricalLoss f X y β₀ β - ∑ i : Fin n, linPred X β₀ β i * Θ i := by
    have hsum_raw : ∑ i : Fin n, -(glmFenchelConjugate f (y i) ((n : ℝ) * Θ i)).toReal ≤
        ∑ i : Fin n, (f (linPred X β₀ β i) (y i) - linPred X β₀ β i * ((n : ℝ) * Θ i)) :=
      Finset.sum_le_sum fun i _ ↦ hfy i
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hsum_raw
    have h1 := mul_le_mul_of_nonneg_left hsum_raw (inv_nonneg.mpr hn_pos.le)
    rw [mul_sub, show (n : ℝ)⁻¹ * ∑ i : Fin n, linPred X β₀ β i * ((n : ℝ) * Θ i) =
        ∑ i : Fin n, linPred X β₀ β i * Θ i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hnR]] at h1
    rw [empiricalLoss_apply]; linarith
  have hlin_sum : (∑ i : Fin n, linPred X β₀ β i * Θ i) =
      ∑ j : Fin p, β j * (∑ i : Fin n, X i j * Θ i) := by
    simp_rw [show ∀ i : Fin n, linPred X β₀ β i * Θ i =
        (∑ j : Fin p, β j * (X i j * Θ i)) + β₀ * Θ i from fun i ↦ by
      rw [linPred_apply, add_mul, Finset.sum_mul]
      exact congrArg (· + β₀ * Θ i) (Finset.sum_congr rfl fun j _ ↦ by ring),
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, add_zero]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hpen : -(∑ j : Fin p, β j * (∑ i : Fin n, X i j * Θ i)) ≤
      ∑ j : Fin p, lam * |β j| := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs : -(β j * ∑ i : Fin n, X i j * Θ i) ≤ |β j| * |∑ i : Fin n, X i j * Θ i| := by
      rw [← abs_mul]; exact neg_le_abs _
    linarith [mul_le_mul_of_nonneg_left (hbox j) (abs_nonneg (β j))]
  rw [glmDualObjective_apply, primalObjective_apply]; linarith

/-- Dual feasibility bundled with conjugate domain membership
$n \Theta_i \in \mathrm{dom}\, f^*(\cdot; y_i)$ for every observation $i$. -/
def glmDualDomainFeasible (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (y Θ : Fin n → ℝ) : Prop :=
  glmDualFeasible X lam Θ ∧ ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) ≠ ⊤

@[simp] theorem glmDualDomainFeasible_iff (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (y Θ : Fin n → ℝ) :
    glmDualDomainFeasible X lam f y Θ ↔
      glmDualFeasible X lam Θ ∧ ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) ≠ ⊤ :=
  Iff.rfl

/-- Extended-real Fenchel dual objective returning `(glmDualObjective f y Θ : EReal)` when every
conjugate term is finite (`≠ ⊤`) and `⊥` otherwise. -/
noncomputable def glmDualObjectiveEReal (f : ℝ → ℝ → ℝ) (y Θ : Fin n → ℝ) : EReal := by
  classical
  exact if ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) ≠ ⊤ then
    (glmDualObjective f y Θ : EReal) else ⊥

theorem glmDualObjectiveEReal_eq_coe_of_mem {f : ℝ → ℝ → ℝ} {y Θ : Fin n → ℝ}
    (hdom : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) ≠ ⊤) :
    glmDualObjectiveEReal f y Θ = (glmDualObjective f y Θ : EReal) := by
  unfold glmDualObjectiveEReal
  split_ifs
  rfl

theorem glmDualObjectiveEReal_eq_bot_of_exists_top {f : ℝ → ℝ → ℝ} {y Θ : Fin n → ℝ}
    (h : ∃ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) = ⊤) :
    glmDualObjectiveEReal f y Θ = ⊥ := by
  unfold glmDualObjectiveEReal
  split_ifs with hall
  · obtain ⟨i, hi⟩ := h; exact absurd hi (hall i)
  · rfl

theorem glmDualObjectiveEReal_lt_of_not_mem_of_mem {f : ℝ → ℝ → ℝ} {y Θ₁ Θ₂ : Fin n → ℝ}
    (h₁ : ¬∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ₁ i) ≠ ⊤)
    (h₂ : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ₂ i) ≠ ⊤) :
    glmDualObjectiveEReal f y Θ₁ < glmDualObjectiveEReal f y Θ₂ := by
  rw [glmDualObjectiveEReal_eq_coe_of_mem h₂]
  have hbot : glmDualObjectiveEReal f y Θ₁ = ⊥ := by
    unfold glmDualObjectiveEReal
    split_ifs
    rfl
  rw [hbot]
  exact EReal.bot_lt_coe _

/-- Unconditional extended-real Fenchel weak duality for every `glmDualFeasible` vector `Θ`
(no explicit `hdom` hypothesis required). -/
theorem glmDualObjectiveEReal_le_primalObjective {f : ℝ → ℝ → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y Θ : Fin n → ℝ} {lam : ℝ}
    (hn : 0 < n) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hfeas : glmDualFeasible X lam Θ) :
    glmDualObjectiveEReal f y Θ ≤
      (primalObjective (empiricalLoss f X y) (fun _ u ↦ lam * |u|) β₀ β : EReal) := by
  by_cases hdom : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θ i) ≠ ⊤
  · rw [glmDualObjectiveEReal_eq_coe_of_mem hdom]
    exact EReal.coe_le_coe_iff.mpr (glmDualObjective_le_primalObjective hn β₀ β hfeas hdom)
  · have hbot : glmDualObjectiveEReal f y Θ = ⊥ := by
      unfold glmDualObjectiveEReal
      split_ifs
      rfl
    rw [hbot]
    exact bot_le

private lemma glmFenchelConjugate_combo_ne_top {f : ℝ → ℝ → ℝ} {y u₁ u₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu₁ : glmFenchelConjugate f y u₁ ≠ ⊤) (hu₂ : glmFenchelConjugate f y u₂ ≠ ⊤) :
    glmFenchelConjugate f y (a * u₁ + b * u₂) ≠ ⊤ := by
  rw [glmFenchelConjugate_apply] at hu₁ hu₂ ⊢
  let φ : ℝ → EReal := fun u ↦ TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun η ↦ (f η y : EReal)) u
  have hbot : ∀ u, φ u ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
    (f := fun η ↦ (f η y : EReal)) (x := 0) (EReal.coe_ne_top (f 0 y))
  have hm : ∀ {u}, φ u ≠ ⊤ → (u, (φ u).toReal) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    fun {u} hu ↦ show φ u ≤ ((φ u).toReal : EReal) from (EReal.coe_toReal hu (hbot u)).symm.le
  exact ((TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun η ↦ (f η y : EReal))) (hm hu₁) (hm hu₂) ha hb hab).trans_lt
      (EReal.coe_lt_top (a * (φ u₁).toReal + b * (φ u₂).toReal)) |>.ne

/-- Anchor blending and Gap-Safe dual rescaling toward zero: blending a zero-sum candidate with
a zero-sum anchor preserves intercept stationarity and conjugate domain membership, and rescaling
by $\min(1, \lambda / \max_j |(X^\top \Theta_{\mathrm{blend}})_j|)$ yields a dual-feasible point
whenever $0 \in \mathrm{dom}\, f^*(\cdot; y_i)$. -/
theorem anchorBlend_and_dualRescale_feasible {f : ℝ → ℝ → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {y Θanc Θcand : Fin n → ℝ} {α lam : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam)
    (hanc0 : ∑ i : Fin n, Θanc i = 0) (hcand0 : ∑ i : Fin n, Θcand i = 0)
    (hdom0 : ∀ i : Fin n, glmFenchelConjugate f (y i) 0 ≠ ⊤)
    (hdom_anc : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θanc i) ≠ ⊤)
    (hdom_cand : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θcand i) ≠ ⊤) :
    let Θblend : Fin n → ℝ := fun i ↦ (1 - α) * Θanc i + α * Θcand i
    let normInf : ℝ := ↑(Finset.univ.sup fun j : Fin p ↦ (‖∑ i : Fin n, X i j * Θblend i‖₊))
    let scale : ℝ := if normInf ≤ lam then 1 else lam / normInf
    let Θdual : Fin n → ℝ := fun i ↦ scale * Θblend i
    (∑ i : Fin n, Θblend i = 0) ∧
      (∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θblend i) ≠ ⊤) ∧
      glmDualFeasible X lam Θdual ∧
      (∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θdual i) ≠ ⊤) := by
  intro Θblend normInf scale Θdual
  have hblend0 : ∑ i : Fin n, Θblend i = 0 := by
    dsimp only [Θblend]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hanc0, hcand0, mul_zero, add_zero]
  have hdom_blend : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θblend i) ≠ ⊤ := fun i ↦
    (show (n : ℝ) * Θblend i = (1 - α) * ((n : ℝ) * Θanc i) + α * ((n : ℝ) * Θcand i) by
      dsimp only [Θblend]; ring) ▸ glmFenchelConjugate_combo_ne_top (sub_nonneg.mpr hα1) hα0
      (by ring) (hdom_anc i) (hdom_cand i)
  have hcoord_le_norm : ∀ j : Fin p, |∑ i : Fin n, X i j * Θblend i| ≤ normInf := fun j ↦
    mod_cast Finset.le_sup (f := fun k : Fin p ↦ ‖∑ i : Fin n, X i k * Θblend i‖₊) (mem_univ j)
  have hscale0 : 0 ≤ scale := by
    dsimp only [scale]; split_ifs with hle
    exacts [zero_le_one, div_nonneg hlam.le (NNReal.coe_nonneg _)]
  have hscale1 : scale ≤ 1 := by
    dsimp only [scale]; split_ifs with hle
    exacts [le_rfl, (div_le_one (hlam.trans (not_le.mp hle))).mpr (not_le.mp hle).le]
  have hdual0 : ∑ i : Fin n, Θdual i = 0 := by
    dsimp only [Θdual]; rw [← Finset.mul_sum, hblend0, mul_zero]
  have hdual_box : ∀ j : Fin p, |∑ i : Fin n, X i j * Θdual i| ≤ lam := fun j ↦ by
    have hpull : (∑ i : Fin n, X i j * Θdual i) = scale * ∑ i : Fin n, X i j * Θblend i := by
      dsimp only [Θdual]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull, abs_mul, abs_of_nonneg hscale0]; dsimp only [scale]; split_ifs with hle
    · rw [one_mul]; exact (hcoord_le_norm j).trans hle
    · have hpos : 0 < normInf := hlam.trans (not_le.mp hle)
      exact (mul_le_mul_of_nonneg_left (hcoord_le_norm j) (div_nonneg hlam.le hpos.le)).trans_eq
        (div_mul_cancel₀ lam hpos.ne')
  have hdom_dual : ∀ i : Fin n, glmFenchelConjugate f (y i) ((n : ℝ) * Θdual i) ≠ ⊤ := fun i ↦
    (show (n : ℝ) * Θdual i = (1 - scale) * 0 + scale * ((n : ℝ) * Θblend i) by
      dsimp only [Θdual]; ring) ▸ glmFenchelConjugate_combo_ne_top (sub_nonneg.mpr hscale1) hscale0
      (by ring) (hdom0 i) (hdom_blend i)
  exact ⟨hblend0, hdom_blend, ⟨hdual0, hdual_box⟩, hdom_dual⟩

/-- Shared retrospective relative suboptimality bound $B_k = (P_k - \underline D) / |\overline P|$
with $\underline D = \max_{m \in s} D_m$ and $\overline P = \min_{m \in s} P_m$. -/
noncomputable def sharedSuboptimalityBound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Pval Dval : ι → ℝ) (k : ι) : ℝ := (Pval k - s.sup' hs Dval) / |s.inf' hs Pval|

theorem sharedSuboptimalityBound_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Pval Dval : ι → ℝ) : sharedSuboptimalityBound s hs Pval Dval =
      fun k ↦ (Pval k - s.sup' hs Dval) / |s.inf' hs Pval| := (rfl)

@[simp] theorem sharedSuboptimalityBound_apply {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Pval Dval : ι → ℝ) (k : ι) : sharedSuboptimalityBound s hs Pval Dval k =
      (Pval k - s.sup' hs Dval) / |s.inf' hs Pval| := (rfl)

/-- Validity of the shared relative suboptimality certificate: if $D_m \le P^\star \le P_m$ for
all $m \in s$, then $\underline D \le P^\star \le \overline P$ and
$0 \le (P_k - P^\star) / |\overline P| \le B_k$. -/
theorem sharedSuboptimalityBound_ge {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {Pval Dval : ι → ℝ} {Pstar : ℝ}
    (hD : ∀ m ∈ s, Dval m ≤ Pstar) (hP : ∀ m ∈ s, Pstar ≤ Pval m)
    {k : ι} (hk : k ∈ s) :
    s.sup' hs Dval ≤ Pstar ∧ Pstar ≤ s.inf' hs Pval ∧
      0 ≤ (Pval k - Pstar) / |s.inf' hs Pval| ∧
      (Pval k - Pstar) / |s.inf' hs Pval| ≤ sharedSuboptimalityBound s hs Pval Dval k := by
  have hDsup : s.sup' hs Dval ≤ Pstar := (Finset.sup'_le_iff hs Dval).mpr hD
  have hPbar : Pstar ≤ s.inf' hs Pval := (Finset.le_inf'_iff hs Pval).mpr hP
  refine ⟨hDsup, hPbar, div_nonneg (sub_nonneg.mpr (hP k hk)) (abs_nonneg _), ?_⟩
  rw [sharedSuboptimalityBound_apply]; exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)

end SharedSuboptimalityCertificate

end Papers.arxiv_2610_18043
