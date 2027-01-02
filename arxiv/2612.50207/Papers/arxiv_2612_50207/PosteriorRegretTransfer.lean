/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorConditional
public import Papers.arxiv_2612_50207.PosteriorUtilityLipschitz
public import Papers.arxiv_2612_50207.PosteriorBlockDistance
import Mathlib.Tactic

/-! # Transferring Lemma A.1 to fitted coefficient directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ (Fin p)) (V : Ω → EuclideanSpace ℝ (Fin q))
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hS : S.IsHermitian) (γx γy ρ : ℝ)

local notation "I" => Fin p ⊕ Fin q
local notation:max "leftVec " v:arg => toLp 2 ((v) ∘ Sum.inl)
local notation:max "rightVec " v:arg => toLp 2 ((v) ∘ Sum.inr)
local notation "Kₙ" => posteriorOracleMatrix S γx γy ρ
local notation "Cₙ" => posteriorSecondMoment μ U V
local notation "δₙ" => ‖Kₙ * Cₙ‖

include hU hV hu hv hS in
/-- The conditional regret for any unit pair, with the sign of each block
chosen to minimize its distance to the direction in Lemma A.1. -/
theorem posterior_regret_le_block_distances {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ I) (hw : ‖w‖ = 1)
    (hx : leftVec w.ofLp ≠ 0) (hy : rightVec w.ofLp ≠ 0)
    (s₀ : ℝ) (he : Kₙ *ᵥ w.ofLp = s₀ • w.ofLp)
    (hgap : ∀ (s : ℝ) (z : EuclideanSpace ℝ I), z ≠ 0 → ⟪w,z⟫_ℝ = 0 →
      Kₙ *ᵥ z.ofLp = s • z.ofLp → c ≤ |s|)
    (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let x := normalize (leftVec w.ofLp)
    let y := normalize (rightVec w.ofLp)
    0 ≤ posteriorOptimalUtility μ U V - posteriorUtility μ U V a b ∧
      posteriorOptimalUtility μ U V - posteriorUtility μ U V a b ≤
        4 * Real.sqrt (δₙ / c) + 2 * (min ‖a-x‖ ‖a+x‖ + min ‖b-y‖ ‖b+y‖) := by
  intro x y
  obtain ⟨_, hdist⟩ :=
    posterior_conditional_distinguished μ U V hU hV hu hv S hS γx γy ρ hc w hw hx hy s₀ he hgap
  have hdiff := (abs_le.mp (posteriorUtility_abs_sub_le_sign μ U V hU hV hu hv
    a x b y ha (norm_normalize hx) hb (norm_normalize hy))).1
  refine ⟨sub_nonneg.mpr (posteriorUtility_le_optimal μ U V hU hV hu hv a b ha hb), ?_⟩
  change posteriorOptimalUtility μ U V - posteriorUtility μ U V x y ≤ _ at hdist
  linarith only [hdist, hdiff]

include hU hV hu hv hS in
/-- A joint sign-invariant block distance of at most T gives the regret bound
of Lemma A.1 plus 2√2 T. -/
theorem posterior_regret_of_normalizedBlocksWithin {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ I) (hw : ‖w‖ = 1)
    (s₀ : ℝ) (he : Kₙ *ᵥ w.ofLp = s₀ • w.ofLp)
    (hgap : ∀ (s : ℝ) (z : EuclideanSpace ℝ I), z ≠ 0 → ⟪w,z⟫_ℝ = 0 →
      Kₙ *ᵥ z.ofLp = s • z.ofLp → c ≤ |s|)
    (v : I → ℝ) {T : ℝ} (hd : normalizedBlocksWithin v w.ofLp T) :
    let a := normalize (leftVec v)
    let b := normalize (rightVec v)
    0 ≤ posteriorOptimalUtility μ U V - posteriorUtility μ U V a b ∧
      posteriorOptimalUtility μ U V - posteriorUtility μ U V a b ≤
        4 * Real.sqrt (δₙ / c) + 2 * Real.sqrt 2 * T := by
  intro a b
  let x := normalize (leftVec w.ofLp)
  let y := normalize (rightVec w.ofLp)
  have hx : leftVec w.ofLp ≠ 0 := by
    have H : ‖normalize (leftVec w.ofLp)‖ = 1 := hd.2.1.1
    intro hz
    simp [hz] at H
  have hy : rightVec w.ofLp ≠ 0 := by
    have H : ‖normalize (rightVec w.ofLp)‖ = 1 := hd.2.1.2
    intro hz
    simp [hz] at H
  obtain ⟨hn, hb⟩ := posterior_regret_le_block_distances μ U V hU hV hu hv S hS γx γy ρ
    hc w hw hx hy s₀ he hgap a b hd.1.1 hd.1.2
  have hsum : min ‖a-x‖ ‖a+x‖ + min ‖b-y‖ ‖b+y‖ ≤ Real.sqrt 2 * T := by
    rcases normalizedBlocksWithin_sum_distances v w.ofLp hd with h | h
    · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans h
  refine ⟨hn, hb.trans ?_⟩
  rw [mul_assoc]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2))

end Papers.arxiv_2612_50207
