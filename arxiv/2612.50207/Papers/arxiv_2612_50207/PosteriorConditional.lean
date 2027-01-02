/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOracleMatrix
public import Papers.arxiv_2612_50207.PosteriorSecondMoment
public import Papers.arxiv_2612_50207.PosteriorSpectralGap
public import Papers.arxiv_2612_50207.PosteriorUtilityBounds
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! # Conditional posterior utility under a spectral gap (Lemma A.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp NormedSpace MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation:max "leftPart " w:arg => toLp 2 ((ofLp (w)) ∘ Sum.inl)
local notation:max "rightPart " w:arg => toLp 2 ((ofLp (w)) ∘ Sum.inr)
local notation:max "padX " x:arg => toLp 2 (Sum.elim (ofLp (x)) (0 : κ → ℝ))
local notation:max "padY " y:arg => toLp 2 (Sum.elim (0 : ι → ℝ) (ofLp (y)))

private theorem inner_padX (w : EuclideanSpace ℝ (ι ⊕ κ)) (x : EuclideanSpace ℝ ι) :
    ⟪w, padX x⟫_ℝ = ⟪leftPart w, x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_block]
  change x.ofLp ⬝ᵥ (w.ofLp ∘ Sum.inl) + (0 : κ → ℝ) ⬝ᵥ (w.ofLp ∘ Sum.inr) = _
  simp

private theorem inner_padY (w : EuclideanSpace ℝ (ι ⊕ κ)) (y : EuclideanSpace ℝ κ) :
    ⟪w, padY y⟫_ℝ = ⟪rightPart w, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_block]
  change (0 : ι → ℝ) ⬝ᵥ (w.ofLp ∘ Sum.inl) + y.ofLp ⬝ᵥ (w.ofLp ∘ Sum.inr) = _
  simp

private theorem normSq_padX (x : EuclideanSpace ℝ ι) :
    ‖(padX x : EuclideanSpace ℝ (ι ⊕ κ))‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    (show ⟪padX x, padX x⟫_ℝ = ⟪x,x⟫_ℝ from inner_padX (κ := κ) (padX x) x)

private theorem normSq_padY (y : EuclideanSpace ℝ κ) :
    ‖(padY y : EuclideanSpace ℝ (ι ⊕ κ))‖ ^ 2 = ‖y‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    (show ⟪padY y, padY y⟫_ℝ = ⟪y,y⟫_ℝ from inner_padY (ι := ι) (padY y) y)

private theorem inner_eq_zero_of_normalize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x z : E} (h : ⟪x, normalize z⟫_ℝ = 0) : ⟪z, x⟫_ℝ = 0 := by
  calc
    ⟪z, x⟫_ℝ = ⟪‖z‖ • normalize z, x⟫_ℝ := by rw [norm_smul_normalize]
    _ = 0 := by rw [real_inner_smul_left, real_inner_comm x (normalize z), h, mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] [DecidableEq ι] [DecidableEq κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hS : S.IsHermitian) (γx γy ρ : ℝ)

local notation "Kₙ" => posteriorOracleMatrix S γx γy ρ
local notation "Cₙ" => posteriorSecondMoment μ U V
local notation "δₙ" => ‖Kₙ * Cₙ‖

include hU hV hu hv hS in
/-- Lemma A.1, distinguished eigenvector. Conditional on the data, normalizing its two
nonzero blocks gives posterior utility within `4 √(δₙ/c)` of the best unit pair. The
spectral hypothesis tests all eigenvectors on its orthogonal complement. -/
theorem posterior_conditional_distinguished {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ (ι ⊕ κ)) (hw : ‖w‖ = 1)
    (hx : leftPart w ≠ 0) (hy : rightPart w ≠ 0) (s₀ : ℝ) (he : Kₙ *ᵥ w.ofLp = s₀ • w.ofLp)
    (hgap : ∀ (s : ℝ) (z : EuclideanSpace ℝ (ι ⊕ κ)), z ≠ 0 → ⟪w,z⟫_ℝ = 0 →
      Kₙ *ᵥ z.ofLp = s • z.ofLp → c ≤ |s|) :
    let a₀ := normalize (leftPart w)
    let b₀ := normalize (rightPart w)
    0 ≤ posteriorOptimalUtility μ U V - posteriorUtility μ U V a₀ b₀ ∧
      posteriorOptimalUtility μ U V - posteriorUtility μ U V a₀ b₀ ≤ 4 * Real.sqrt (δₙ / c) := by
  dsimp only
  have hd : 0 ≤ δₙ / c := div_nonneg (norm_nonneg _) hc.le
  have hK := posteriorOracleMatrix_isHermitian S hS γx γy ρ
  have hquad := posterior_quadratic_le_of_distinguished Kₙ Cₙ hK hc w hw s₀ he hgap
  apply posteriorUtility_distinguished_bound μ U V hU hV hu hv _ _
    (norm_normalize hx) (norm_normalize hy) hd
  · intro x horth hxlen
    rw [posteriorSecondMoment_left μ U V hU hV hu hv x]
    have hz : ⟪w, padX x⟫_ℝ = 0 := (inner_padX w x).trans (inner_eq_zero_of_normalize horth)
    have h := hquad (padX x) hz
    rw [normSq_padX] at h
    exact h.trans (mul_le_of_le_one_right hd
      ((sq_le_one_iff_abs_le_one _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])))
  · intro y horth hylen
    rw [posteriorSecondMoment_right μ U V hU hV hu hv y]
    have hz : ⟪w, padY y⟫_ℝ = 0 := (inner_padY w y).trans (inner_eq_zero_of_normalize horth)
    have h := hquad (padY y) hz
    rw [normSq_padY] at h
    exact h.trans (mul_le_of_le_one_right hd
      ((sq_le_one_iff_abs_le_one _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])))

include hU hV hu hv in
/-- Lemma A.1, whole spectrum. If every eigenvalue has absolute value at least `c`,
the optimal conditional posterior utility is at most `δₙ/c`. -/
theorem posterior_conditional_full_gap {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, c ≤ |(posteriorOracleMatrix_isHermitian S hS γx γy ρ).eigenvalues i|) :
    posteriorOptimalUtility μ U V ≤ δₙ / c := by
  apply posteriorUtility_all_separated_bound μ U V hU hV hu hv
  intro x hx
  rw [posteriorSecondMoment_left μ U V hU hV hu hv x]
  have h := posterior_quadratic_le_of_full_gap Kₙ Cₙ
    (posteriorOracleMatrix_isHermitian S hS γx γy ρ) hc hgap (padX x)
  simpa only [normSq_padX, hx, one_pow, mul_one] using h

include hU hV hu hv in
omit [DecidableEq ι] [DecidableEq κ] in
/-- At fixed data a randomized choice of unit directions averages their posterior utilities.
Its mean utility is at most the same supremum over deterministic directions. -/
theorem randomized_posteriorUtility_le_optimal {T : Type*} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] (a : T → EuclideanSpace ℝ ι) (b : T → EuclideanSpace ℝ κ)
    (ha : ∀ᵐ t ∂ν, ‖a t‖ = 1) (hb : ∀ᵐ t ∂ν, ‖b t‖ = 1) :
    (∫ t, posteriorUtility μ U V (a t) (b t) ∂ν) ≤ posteriorOptimalUtility μ U V := by
  calc
    _ ≤ ∫ _ : T, posteriorOptimalUtility μ U V ∂ν := by
      have hpos : 0 ≤ᵐ[ν] fun t ↦ posteriorUtility μ U V (a t) (b t) :=
        .of_forall fun t ↦ integral_nonneg (fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      apply integral_mono_of_nonneg hpos (integrable_const _)
      filter_upwards [ha, hb] with t ht ht'
      exact posteriorUtility_le_optimal μ U V hU hV hu hv (a t) (b t) ht ht'
    _ = _ := by simp

end Papers.arxiv_2612_50207
