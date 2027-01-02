/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDeletedBlockScales
public import Papers.arxiv_2612_50207.GaussianUnitScoreBounds
public import Papers.arxiv_2612_50207.ScoreScaleTransfer
public import Papers.arxiv_2612_50207.TraceEstimator
import Mathlib.Tactic

/-! # Pointwise consistency of the known-means covariance correction (Theorem 6.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology Matrix.Norms.L2Operator

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)
local notation "design" r => viewData (observationColumns r) id

private theorem complement_prob (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n, Set (W n)) (hm : ∀ n, NullMeasurableSet (G n) (P n))
    (h : Tendsto (fun n ↦ (P n).real (G n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) := by
  simp_rw [probReal_compl_eq_one_sub₀ (hm _)]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub h

/-- Restoring the two coefficient block lengths in the pooled deleted scores gives
the covariance of the full fitted scores on a fresh observation. -/
theorem gaussian_pooledScorePopulation_consistent
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω |
      let r := fun i ↦ R n i ω
      δ < ‖pooledScoreMoment (rescaledDeletedScore (dim n) (x n) (y n) (design r)) -
        fittedScorePopulation (S n) (dim n) (x n) (y n) r‖}) atTop (𝓝 0) := by
  obtain ⟨B,K,hB,hK,hsc⟩ := gaussian_deletedBlockScales_tendsto_one P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap
  let r n (ω : W n) := fun i ↦ R n i ω
  let u (n : ℕ) := K*√(log n/n)
  let G n := {ω | allDeletedBlockScalesWithin (dim n) (x n) (y n) B (u n) (r n ω)}
  have hG (n : ℕ) : NullMeasurableSet (G n) (P n) :=
    (show AEMeasurable (r n) (P n) from .of_eval fun i ↦ (hlaw n i).aemeasurable)
      |>.nullMeasurableSet_preimage
        (measurableSet_allDeletedBlockScalesWithin (dim n) (x n) (y n) B (u n))
  have hbad := complement_prob P G hG hsc
  let H := 2*(σ^2+1)
  have hz : Tendsto u atTop (𝓝 0) := by
    have h : Tendsto (fun z : ℝ ↦ log z/z) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [u,Function.comp_def, sqrt_zero, mul_zero] using
      (((Real.continuous_sqrt.tendsto 0).comp (h.comp tendsto_natCast_atTop_atTop)).const_mul K)
  have hrate : Tendsto (fun n ↦ u n*(2*B+u n)*H) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using
      (hz.mul ((tendsto_const_nhds (x := 2*B)).add hz)).mul_const H
  intro δ hδ
  obtain ⟨t,ht,hop⟩ := scoreMatrix_small_of_small_entries hδ
  let s := (t/2) / B^2
  have hs : 0 < s := by dsimp [s]; positivity
  have heq : B^2*s = t/2 := by dsimp [s]; field_simp
  have hunit := gaussian_pooledUnit_bad_tendsto_zero P R S hS hi hlaw dim x y
    (fun n ↦ (hx n).1) (fun n ↦ (hy n).1) hℓ hσ hM hg hD hd hgap hs
  let F n (ω : W n) := pooledUnitEntry (dim n) (x n) (y n) (r n ω)
  let V n (ω : W n) := fullUnitEntry (S n) (dim n) (x n) (y n) (r n ω)
  let U n := {ω | (∃ k l, s < |F n ω k l - V n ω k l|) ∨ H < F n ω 0 0 + F n ω 1 1}
  have hlim : Tendsto (fun n ↦ (P n).real (G n)ᶜ + (P n).real (U n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hbad.add hunit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [hrate.eventually_lt_const (half_pos ht)] with n hn
    apply le_trans (measureReal_mono ?_) (measureReal_union_le (G n)ᶜ (U n))
    intro ω hω
    by_contra hh
    have hg' : ω ∈ G n := by simpa using (not_or.mp hh).1
    have hu : ω ∉ U n := (not_or.mp hh).2
    have henergy : F n ω 0 0 + F n ω 1 1 ≤ H := le_of_not_gt fun h ↦ hu (Or.inr h)
    have hE (k l) : |F n ω k l - V n ω k l| ≤ s :=
      le_of_not_gt fun h ↦ hu (Or.inl ⟨k,l,h⟩)
    have hupos : 0 ≤ u n := mul_nonneg hK.le (sqrt_nonneg _)
    apply (not_lt_of_ge (hop _ ?_)) hω
    intro k l
    have he := pooledScore_scaleTransfer_le (S n) (dim n) (x n) (y n) (r n ω) k l
      hB.le hupos hg'.1 (fun i j ↦ ((hg'.2 i).2 j).2)
    have h₁ := mul_le_mul_of_nonneg_left henergy (mul_nonneg hupos (by linarith : 0 ≤ 2*B+u n))
    have h₂ := mul_le_mul_of_nonneg_left (hE k l) (sq_nonneg B)
    exact he.trans ((add_le_add h₁ h₂).trans (by rw [heq]; linarith only [hn]))

/-- The data-only trace correction estimates Mₙ in operator norm for known means
and a deterministic penalty pair (or a preassigned sequence in a positive rectangle). -/
theorem gaussian_traceCorrectedScoreCovariance_consistent
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω |
      let r := fun i ↦ R n i ω
      δ < ‖traceCorrectedScoreCovariance (dim n) (x n) (y n) r -
        fittedScorePopulation (S n) (dim n) (x n) (y n) r‖}) atTop (𝓝 0) := by
  intro δ hδ
  let r n (ω : W n) := fun i ↦ R n i ω
  let G n := {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}
  have hG (n : ℕ) : NullMeasurableSet (G n) (P n) := by
    have hr : AEMeasurable (r n) (P n) := .of_eval fun i ↦ (hlaw n i).aemeasurable
    exact hr.nullMeasurableSet_preimage (measurableSet_le measurable_const
      (measurable_sampleRidgeGap (dim n) (x n) (y n)))
  have hgc := complement_prob P G hG hgap
  have ht := gaussian_pooledCovariance_tendsto_zero P R S hS hi hlaw dim x y hx hy hℓ hσ hM
    hg hD hd hgap (δ/2) (half_pos hδ)
  have hp := gaussian_pooledScorePopulation_consistent P R S hS hi hlaw dim x y hx hy hℓ hσ hM
    hg hD hd hgap (δ/2) (half_pos hδ)
  let A n (ω : W n) := traceCorrectedScoreCovariance (dim n) (x n) (y n) (r n ω)
  let Q n (ω : W n) := pooledScoreMoment (rescaledDeletedScore (dim n) (x n) (y n) (design (r n ω)))
  let M n (ω : W n) := fittedScorePopulation (S n) (dim n) (x n) (y n) (r n ω)
  let T n := {ω | δ/2 < pooledCovarianceError (dim n) (x n) (y n) (r n ω)}
  let B n := {ω | δ/2 < ‖Q n ω-M n ω‖}
  have hlim : Tendsto (fun n ↦ ((P n).real (G n)ᶜ + (P n).real (T n)) + (P n).real (B n))
      atTop (𝓝 0) := by simpa only [add_zero] using (hgc.add ht).add hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · apply Filter.Eventually.of_forall
    intro n
    have hsub : {ω | δ < ‖A n ω - M n ω‖} ⊆ ((G n)ᶜ ∪ T n) ∪ B n := by
      intro ω hω
      by_cases h : ω ∈ G n
      · by_cases h₁ : ω ∈ T n
        · exact Or.inl (Or.inr h₁)
        · apply Or.inr
          by_contra h₂
          have ha : 0 < leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (design (r n ω))) :=
            hg.trans_le h
          have htrace : ‖A n ω-Q n ω‖ ≤ δ/2 := by
            rw [norm_sub_rev]
            simpa only [A, Q, traceCorrectedScoreCovariance, ite_eq_left ha, pooledCovarianceError]
              using (le_of_not_gt h₁)
          have hpool : ‖Q n ω-M n ω‖ ≤ δ/2 := le_of_not_gt h₂
          have htri := dist_triangle (A n ω) (Q n ω) (M n ω)
          simp only [dist_eq_norm] at htri
          change δ < ‖A n ω-M n ω‖ at hω
          linarith only [htrace,hpool,htri,hω]
      · exact Or.inl (Or.inl h)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))

end Papers.arxiv_2612_50207
