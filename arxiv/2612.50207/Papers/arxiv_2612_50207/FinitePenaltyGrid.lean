/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PointwiseScoreCorrelation
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Correlation estimation and tuning on a fixed finite penalty grid -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {K : Type*} [Fintype K] [Nonempty K]

/-- Pointwise vanishing tails imply uniform convergence on a fixed finite index set. -/
private theorem finite_max_of_real_tail (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (e : ∀ n, Ω n → K → ℝ) (hpos : ∀ n ω k, 0 ≤ e n ω k)
    (htail : ∀ k, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ < e n ω k}) atTop (𝓝 0)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ k, e n ω k) := by
  intro t ht
  let bad (k : K) (n : ℕ) := {ω | t/2 < e n ω k}
  have hsum : Tendsto (fun n ↦ ∑ k, (P n).real (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ ↦ htail k (t/2) (half_pos ht))
  have h : Tendsto (fun n ↦ (P n).real {ω | t ≤ |⨆ k, e n ω k|}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    · exact fun _ ↦ measureReal_nonneg
    intro n
    refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (μ := P n) (fun k ↦ bad k n))
    intro ω hω
    have hb := (finite_range (e n ω)).bddAbove
    have hs := (hpos n ω (Classical.choice (inferInstance : Nonempty K))).trans
      (le_ciSup hb _)
    change t ≤ |⨆ k, e n ω k| at hω
    rw [abs_of_nonneg hs] at hω
    apply Set.mem_iUnion.mpr
    exact (lt_ciSup_iff hb).mp ((half_lt_self ht).trans_le hω)
  have heq (n : ℕ) (s : Set (Ω n)) : ENNReal.ofReal ((P n).real s) = (P n) s :=
    ofReal_measureReal (measure_ne_top _ _)
  simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

variable {pDim qDim : ℕ → ℕ}
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- Simultaneous covariance consistency of the unsmoothed estimator on a fixed finite grid.
Each grid point may follow its own deterministic penalty sequence. -/
theorem gaussian_finiteGrid_covariance_consistent
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : K → ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ k n, x k n ∈ Icc ℓ L) (hy : ∀ k n, y k n ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : ∀ k, Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x k n)
      (y k n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ k,
      ‖traceCorrectedScoreCovariance (dim n) (x k n) (y k n) (fun i ↦ R n i ω) -
        fittedScorePopulation (S n) (dim n) (x k n) (y k n) (fun i ↦ R n i ω)‖) := by
  apply finite_max_of_real_tail P _ (fun _ _ _ ↦ norm_nonneg _)
  intro k
  exact gaussian_traceCorrectedScoreCovariance_consistent P R S hS hi hlaw dim (x k) (y k)
    (hx k) (hy k) hℓ hσ hM hg hD hd (hgap k)

/-- The reported squared correlations are uniformly consistent on the finite grid. -/
theorem gaussian_finiteGrid_correlation_consistent
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : K → ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ k n, x k n ∈ Icc ℓ L) (hy : ∀ k n, y k n ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : ∀ k, Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x k n)
      (y k n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    {m : ℝ} (hm : 0 < m) (hxx : ∀ n, ((S n).toBlocks₁₁ - m • 1).PosSemidef)
    (hyy : ∀ n, ((S n).toBlocks₂₂ - m • 1).PosSemidef) :
    let qhat := fun n (ω : Ω n) k ↦ traceCorrectedScoreCorrSq (dim n) (x k n) (y k n)
      (fun i ↦ R n i ω)
    let q := fun n (ω : Ω n) k ↦ covarianceCorrSq
      (fittedScorePopulation (S n) (dim n) (x k n) (y k n) (fun i ↦ R n i ω))
    TendsToZeroInProbability P (fun n ω ↦ uniformError (qhat n ω) (q n ω)) := by
  intro qhat q
  apply finite_max_of_real_tail P (fun n ω k ↦ |qhat n ω k - q n ω k|) (fun _ _ _ ↦ abs_nonneg _)
  intro k
  exact gaussian_traceCorrectedScoreCorrSq_consistent P R S hS hi hlaw dim (x k) (y k)
    (hx k) (hy k) hℓ hσ hM hg hD hd (hgap k) hm hxx hyy

/-- The score reported at a data-dependent grid point is consistent.
An approximate grid maximizer with tolerance tending to zero attains vanishing grid regret. -/
theorem gaussian_finiteGrid_correlation_tuning
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : K → ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ k n, x k n ∈ Icc ℓ L) (hy : ∀ k n, y k n ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : ∀ k, Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x k n)
      (y k n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    {m : ℝ} (hm : 0 < m) (hxx : ∀ n, ((S n).toBlocks₁₁ - m • 1).PosSemidef)
    (hyy : ∀ n, ((S n).toBlocks₂₂ - m • 1).PosSemidef) (chosen : ∀ n, Ω n → K) :
    let qhat := fun n (ω : Ω n) k ↦ traceCorrectedScoreCorrSq (dim n) (x k n) (y k n)
      (fun i ↦ R n i ω)
    let q := fun n (ω : Ω n) k ↦ covarianceCorrSq
      (fittedScorePopulation (S n) (dim n) (x k n) (y k n) (fun i ↦ R n i ω))
    TendsToZeroInProbability P (fun n ω ↦ qhat n ω (chosen n ω) - q n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ k, qhat n ω k) - ε n ω ≤ qhat n ω (chosen n ω)) →
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (q n ω) (chosen n ω)) := by
  intro qhat q
  have hu := gaussian_finiteGrid_correlation_consistent P R S hS hi hlaw dim x y hx hy
    hℓ hσ hM hg hD hd hgap hm hxx hyy
  have he : ∀ n, ∀ᵐ ω ∂P n, BddAbove (range fun k ↦ |qhat n ω k - q n ω k|) :=
    fun _ ↦ .of_forall fun _ ↦ (finite_range _).bddAbove
  refine ⟨selected_error_tendsToZero P qhat q chosen he hu, ?_⟩
  intro ε hε hchoice
  exact (approximate_maximizer_tendsToZero P qhat q chosen ε
    (fun _ ↦ .of_forall fun _ ↦ (finite_range _).bddAbove) he hchoice hu hε).1

end Papers.arxiv_2612_50207
