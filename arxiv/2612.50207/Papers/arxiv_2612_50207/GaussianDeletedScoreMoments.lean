/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedScoreMomentComparison
public import Papers.arxiv_2612_50207.DeletedScoreDirectionDistance
public import Papers.arxiv_2612_50207.ScoreMeanChange
import Mathlib.Tactic

/-! # Leave-one-out moment comparisons at a deterministic penalty pair (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory Filter Real
open scoped Topology Matrix.Norms.L2Operator

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- Evaluating the one- and two-deletion fits on row i gives a mean squared difference
tending to zero, uniformly over distinct i,j and over the entries of the score matrix.
The same assertion holds after subtracting each fit's fresh-observation mean. -/
theorem gaussian_deletedScoreMomentChange_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i j : Fin n), i ≠ j → ∀ k l : Fin 2,
      (∫ ω, (deletedScoreMomentChange (fun a b ↦ scoreMomentEntry a b k l)
        (dim n) (x n) (y n) (fallback n) (fun t ↦ R n t ω) i j)^2 ∂P n) < ε ∧
      (∫ ω, (deletedScoreMomentChange (fun a b ↦ centeredScoreMomentEntry (S n) a b k l)
        (dim n) (x n) (y n) (fallback n) (fun t ↦ R n t ω) i j)^2 ∂P n) < ε := by
  obtain ⟨c,hc,hdist⟩ := gaussian_deletedScoreDirectionDistance_mean_bound P R S hS hi hlaw
    dim x y hx hy hℓ hσ hM hg hD hd hgap fallback ha hb
  have hlim : Tendsto (fun n ↦ 12*(σ^2)^2*c n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul (12*(σ^2)^2)
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  intro i j hij k l
  obtain ⟨_,_,hcent,hraw⟩ := gaussian_deletedScoreMomentChange_bounds (P n) (R n) (S n) (hS n)
    (hi n) (hlaw n) (hM n) (dim n) (x n) (y n) (fallback n) (ha n) (hb n) i j k l
  have h := (hraw.trans (mul_le_mul_of_nonneg_left (hdist n i j hij) (by positivity))).trans_lt hn
  exact ⟨h,hcent.trans_lt h⟩

/-- The fresh-observation means of the full and singly deleted fits agree in L¹
asymptotically, uniformly over the omitted row and the entries of the score matrix. -/
theorem gaussian_deletedFullScoreMeanChange_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i : Fin n) (k l : Fin 2),
      (∫ ω,
        let r := fun t ↦ R n t ω
        let d := oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) r i
        let w := fullScoreDirection (dim n) (x n) (y n) (fallback n) r
        let m := scoreCovariance (S n).toBlocks₁₁ (S n).toBlocks₁₂ (S n).toBlocks₂₂
        |m (ofLp d.1) (ofLp d.2) k l - m (ofLp w.1) (ofLp w.2) k l| ∂P n) < ε := by
  obtain ⟨c,hc,hdist⟩ := gaussian_deletedFullScoreDirectionDistance_mean_bound P R S hS hi hlaw
    dim x y hx hy hℓ hσ hM hg hD hd hgap fallback ha hb
  have hs : Tendsto (fun n ↦ √(c n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hc
  have hlim : Tendsto (fun n ↦ ((2*√2)*σ^2)*√(c n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.const_mul ((2*√2)*σ^2)
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  intro i k l
  let r (ω : W n) := fun t ↦ R n t ω
  let d (ω : W n) := oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (r ω) i
  let w (ω : W n) := fullScoreDirection (dim n) (x n) (y n) (fallback n) (r ω)
  have hr : AEMeasurable r (P n) := .of_eval fun t ↦ (hlaw n t).aemeasurable
  have hdm : AEMeasurable d (P n) :=
    (measurable_oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) i).comp_aemeasurable hr
  have hwm : AEMeasurable w (P n) :=
    (measurable_fullScoreDirection (dim n) (x n) (y n) (fallback n)).comp_aemeasurable hr
  have hd' (ω : W n) : ‖(d ω).1‖ ≤ 1 ∧ ‖(d ω).2‖ ≤ 1 :=
    blockScoreDirection_norm_le_one (fallback n) _ (ha n) (hb n)
  have hw' (ω : W n) : ‖(w ω).1‖ ≤ 1 ∧ ‖(w ω).2‖ ≤ 1 :=
    blockScoreDirection_norm_le_one (fallback n) _ (ha n) (hb n)
  have h := (gaussian_scoreMeanChange_bound (P n) (hS n) (hM n)
    (fun ω ↦ (d ω).1) (fun ω ↦ (w ω).1) (fun ω ↦ (d ω).2) (fun ω ↦ (w ω).2)
    hdm.fst hwm.fst hdm.snd hwm.snd (.of_forall fun ω ↦ (hd' ω).1)
    (.of_forall fun ω ↦ (hw' ω).1) (.of_forall fun ω ↦ (hd' ω).2)
    (.of_forall fun ω ↦ (hw' ω).2) k l).2
  exact (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist n i)) (by positivity))).trans_lt hn

end Papers.arxiv_2612_50207
