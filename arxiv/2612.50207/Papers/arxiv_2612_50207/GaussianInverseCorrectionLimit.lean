/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExpectedTraceSchurLimit
public import Papers.arxiv_2612_50207.FittedSchurCorrection
public import Papers.arxiv_2612_50207.CorrectionInverseProbability
public import Papers.arxiv_2612_50207.UniformCorrectionScaling
public import Papers.arxiv_2612_50207.CorrectionTraceDivisor
public import Papers.arxiv_2612_50207.GaussianUniformFullRoot
public import Papers.arxiv_2612_50207.BulkRowRestore
import Mathlib.Tactic

/-! # The limiting inverse correction on compact sets of ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Uniform limits for the divisor-`n` fitted trace and leading root imply uniform
convergence of the inverse correction, with the trace divisor for each centering. -/
theorem smoothedTrace_inverse_uniform_of_trace_and_root
    (P : ∀ n, Measure (Ω n)) (S : ∀ n, Bool → Ω n → Matrix (J n) (J n) ℝ)
    {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hρ : |ρ| < 1)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let G := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      smoothedRidgeTraceMatrix n (S n c ω) (dim n) z.1 z.2 (η n)
    let root := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
    let Gstar := fittedSchurTraceLimit g k ρ
    let H := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceFactor (bulkRowCount c n)
      (S n c ω) (dim n) z.1 z.2 (η n)
    let s := fullRootLimit g k ρ
    let E := fun z ↦ dysonCoefficient (s z)
    let F := fun z ↦ schurTraceMatrixAt g k z (s z)
    let Astar := fun z ↦ (F z)⁻¹ * E z
    ContinuousOn Gstar K →
    (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ ‖G n c z ω - Gstar z‖})
      atTop (𝓝 0)) →
    (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ |root n c z ω - s z|})
      atTop (𝓝 0)) →
    ContinuousOn Astar K ∧ (∃ C > 0, ∀ z ∈ K, ‖(F z)⁻¹‖ ≤ C) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
        (¬IsUnit (H n c z ω) ∨ δ ≤ ‖(H n c z ω)⁻¹ - Astar z‖)}) atTop (𝓝 0) := by
  intro dim G root Gstar H s E F Astar hGcont hGtail hroot
  let T := fun z ↦ 1 + Gstar z * E z
  have hs : ContinuousOn s K := fun z hz ↦
    (fullRootLimit_continuousAt hg hk (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  have hE : ContinuousOn E K := continuous_dysonCoefficient.comp_continuousOn hs
  have hT : ContinuousOn T K := continuousOn_const.add (hGcont.mul hE)
  have unit (z) (hz : z ∈ K) : IsUnit (T z) :=
    (fittedSchurCorrection_inverse (ρ := ρ) hg hk (hpos z hz).1 (hpos z hz).2 hρ).1
  have inverse (z) (hz : z ∈ K) : (T z)⁻¹ = Astar z :=
    (fittedSchurCorrection_inverse (ρ := ρ) hg hk (hpos z hz).1 (hpos z hz).2 hρ).2.1
  have factor (z) (hz : z ∈ K) : IsUnit (F z) ∧ F z = E z * T z :=
    fittedSchurTraceFactorization hg hk (hpos z hz).1 (hpos z hz).2 hρ
  have hF : ContinuousOn F K := (hE.mul hT).congr fun z hz ↦ (factor z hz).2
  have hstar : ContinuousOn Astar K :=
    (correction_inverse_continuousOn K F hF (fun z hz ↦ (factor z hz).1)).mul hE
  refine ⟨hstar, compact_inverse_opNorm_bound K hK F hF (fun z hz ↦ (factor z hz).1), ?_⟩
  let Gν := fun n c z (ω : Ω n) ↦ correctionTraceWeight c n • G n c z ω
  have hGν := uniform_trace_scalar_rescaling_tail P K hK G Gstar hGcont correctionTraceWeight
    correctionTraceWeight_tendsto_one hGtail
  have sampleEq (n c z ω) : H n c z ω = 1 + Gν n c z ω * dysonCoefficient (root n c z ω) := by
    simp only [H, smoothedRidgeTraceFactor, smoothedRidgeTraceMatrix_eq_traceWeight,
      deletionScoreMatrix_eq_dysonCoefficient, Gν, G, root]
  have hfactor : ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ ‖H n c z ω - T z‖})
      atTop (𝓝 0) := by
    simpa only [sampleEq] using
      uniform_correctionProduct_tail P K hK Gν root Gstar s hGcont hs hGν hroot
  intro δ hδ
  have htail := uniform_inverse_tail_on_compact P K hK T hT unit H hfactor δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨c,z,hz,hbad⟩
  exact ⟨c,z,hz,by rwa [inverse z hz]⟩

/-- The empirical inverse correction converges uniformly to the explicit matrix
in equation (A-limit). The probability that either centering has a singular
factor or an inverse error above a given tolerance anywhere on K tends to zero.
The empirical Grams use divisor n. The trace uses n for known means and n−1
for sample centering. The inverse effective trace is uniformly bounded. -/
theorem gaussian_smoothedTrace_inverse_uniform_to_schur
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
    let S := fun n c (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (m n) c ω)
    let H := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceFactor (bulkRowCount c n)
      (S n c ω) (dim n) z.1 z.2 (η n)
    let s := fullRootLimit g k ρ
    let E := fun z ↦ dysonCoefficient (s z)
    let F := fun z ↦ schurTraceMatrixAt g k z (s z)
    let Astar := fun z ↦ (F z)⁻¹ * E z
    ContinuousOn Astar K ∧ (∃ C > 0, ∀ z ∈ K, ‖(F z)⁻¹‖ ≤ C) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
        (¬IsUnit (H n c z ω) ∨ δ ≤ ‖(H n c z ω)⁻¹ - Astar z‖)}) atTop (𝓝 0) := by
  intro X Y hbulk dim S H s E F Astar
  obtain ⟨hGcont, _, hGtail⟩ := gaussian_expectedTrace_uniform_to_explicitSchur hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb hbulk
  have hroot := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos).1
  exact smoothedTrace_inverse_uniform_of_trace_and_root P S hg hk hρ hK hpos (η := η)
    hGcont hGtail hroot

end Papers.arxiv_2612_50207.SphericalDesign
