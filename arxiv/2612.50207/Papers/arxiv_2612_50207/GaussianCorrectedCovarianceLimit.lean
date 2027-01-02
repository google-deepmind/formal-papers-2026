/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianInverseCorrectionLimit
public import Papers.arxiv_2612_50207.GaussianTrainingMomentLimit
public import Papers.arxiv_2612_50207.UniformCovarianceCongruence
public import Papers.arxiv_2612_50207.SmoothedScoreCovariance
import Mathlib.Tactic

/-! # Uniform limit of the smoothed score covariance in Appendix C -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Uniform limits for the inverse correction and the training covariance of every normalized
leading direction give the corrected covariance limit, including for the reported fit. -/
theorem smoothedCovariance_uniform_of_inverse_and_training
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Bool → Ω n → Matrix (Fin n) (J n) ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    (Astar Vstar : (ℝ × ℝ) → Two) (hAstar : ContinuousOn Astar K)
    (hVstar : ContinuousOn Vstar K) {η : ℕ → ℝ} :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let H := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n)
    let Aη := fun n c z (ω : Ω n) ↦ (H n c z ω)⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let Mstar := fun z ↦ Astar z * Vstar z * (Astar z)ᵀ
    (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      (¬IsUnit (H n c z ω) ∨ δ ≤ ‖Aη n c z ω - Astar z‖)}) atTop (𝓝 0)) →
    (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w ∧
        δ ≤ ‖Vw n c ω w - Vstar z‖}) atTop (𝓝 0)) →
    ContinuousOn Mstar K ∧
      (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤
        ‖smoothedTraceCovarianceWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
          - Mstar z‖}) atTop (𝓝 0)) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w ∧
          δ ≤ ‖Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ - Mstar z‖}) atTop (𝓝 0) := by
  intro dim S H Aη Vw Mstar hinverse htraining
  have hAη (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      δ ≤ ‖Aη n c z ω - Astar z‖}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hinverse δ hδ)
      (fun _ ↦ zero_le) ?_
    exact fun n ↦ measure_mono fun _ ⟨c, z, hz, h⟩ ↦ ⟨c, z, hz, Or.inr h⟩
  let values := fun n c z (ω : Ω n) ↦
    (Vw n c ω) '' {w | IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w}
  have hvalues : ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ V ∈ values n c z ω,
      δ ≤ ‖V - Vstar z‖}) atTop (𝓝 0) := by
    simpa only [values, Set.exists_mem_image, Set.mem_ofPred_eq] using htraining
  have hall := uniform_covarianceCongruence_set_tail P K hK Aη values Astar Vstar
    hAstar hVstar hAη hvalues
  simp only [values, Set.exists_mem_image, Set.mem_ofPred_eq] at hall
  refine ⟨covarianceCongruence_continuousOn K Astar Vstar hAstar hVstar, ?_, hall⟩
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hall δ hδ)
    (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨c, z, hz, h⟩
  let w := selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
  refine ⟨c, z, hz, w, selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _)
    _ (hpos z hz).1 (hpos z hz).2, ?_⟩
  change δ ≤ ‖Aη n c z ω * trainingScoreCovariance (dim n) z.1 z.2 (Z n c ω) *
    (Aη n c z ω)ᵀ - Mstar z‖ at h
  rw [trainingScoreCovariance_eq_scoreCovariance] at h
  exact h

/-- The estimator computed by `smoothedTraceCovarianceWithDivisor` converges in operator
norm to the continuous limit A_* V_* A_*ᵀ on every compact set of positive penalties.
The last assertion permits every normalized leading direction, including at ties.
The event is joint over the two centering conventions with their respective trace divisors. -/
theorem gaussian_smoothedCovariance_uniform_to_congruence
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) (hp₁ : ∀ n, 0 < p n)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1) :
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    HasMovingBulkTraceEstimatesOn P X Y hp₁ g k K →
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let Aη := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      (smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n))⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let s := fullRootLimit g k ρ
    let Astar := fun z ↦ (schurTraceMatrixAt g k z (s z))⁻¹ * dysonCoefficient (s z)
    let Vstar := limitingTrainingScoreCovariance g k ρ
    let Mstar := fun z ↦ Astar z * Vstar z * (Astar z)ᵀ
    ContinuousOn Mstar K ∧
      (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤
        ‖smoothedTraceCovarianceWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
          - Mstar z‖}) atTop (𝓝 0)) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w ∧
          δ ≤ ‖Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ - Mstar z‖}) atTop (𝓝 0) := by
  intro X Y hbulk dim Z S Aη Vw s Astar Vstar Mstar
  obtain ⟨hAstar,_,hinverse⟩ := gaussian_smoothedTrace_inverse_uniform_to_schur hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb hbulk
  have hVstar : ContinuousOn Vstar K := fun z hz ↦
    (limitingTrainingScoreCovariance_continuousAt (ρ := ρ) hg hk
      (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  have htraining := (gaussian_trainingScoreCovariance_uniform_on_compact hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos).1
  exact smoothedCovariance_uniform_of_inverse_and_training P Z hK hpos Astar Vstar
    hAstar hVstar (η := η) hinverse htraining

end Papers.arxiv_2612_50207.SphericalDesign
