/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSchurEntryLimits
public import Papers.arxiv_2612_50207.PosteriorSchurBulkTransfer
import Mathlib.Tactic

/-! # The posterior Schur limit under the Gaussian one-pair model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- For independent Gaussian rows with fixed unit signal directions, the same rotation
works for known means and sample centering. The three bulk trace limits and the lower
bound at zero imply convergence of the signal Schur matrix in operator norm. -/
theorem gaussian_posterior_schur_limit_of_bulk_traces (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k θx θy : ℝ}, 0 < g → 0 < k →
      Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) → Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
      1-ρ^2*θx*θy ≠ 0 → ∀ c, HasPosteriorSchurBulkLimits P (B.noise c) ρ θx θy →
      let M := oraclePlantedSchur g k (ρ^2) θx θy
      let S := fun n (ω : Ω n) ↦ signalSchurComplement (sphericalPosteriorSignalBlocks n
        (p n) (q n) ρ (fun a ↦ WithLp.toLp 2 (ccaAnalysisRows (R n) (μ n) c ω a)) (B.rotation n))
      (∀ i j, TendsToZeroInProbability P (fun n ω ↦ S n ω i j - M i j)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ‖S n ω-M‖) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv
    (by rwa [abs_of_pos hρ] : |ρ| < 1) hi hl
  refine ⟨B, ?_⟩
  intro g k θx θy hg hk hp hq hΔ c hbulk M S
  have h := B.posterior_schur_entries_of_trace_limits hρ hρ₁ hg hk hp hq hΔ c hbulk
  exact ⟨h, signalSchurNormLimit_of_entries P S M h⟩

/-- For informative overlaps the preceding entry limits discharge the Schur convergence
hypothesis in the posterior eigengap theorem. The joint bulk and coupling bound is
stated for the rotated posterior matrix whose eigenvalues are being compared. -/
theorem PairedBulkRestoration.posterior_gap_of_bulk_traces
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {g k θx θy : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hx : θx ∈ Ioo (0 : ℝ) 1) (hy : θy ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) θx θy)
    (c : Bool) (htrace : ∀ i j : Fin 2, i ≤ j → TendsToZeroInProbability P (fun n ω ↦
      (ρ/(1-ρ^2)) * (effectiveBlock n (oracleRidgePenalty (posteriorAspect (p n) n) ρ)
        (oracleRidgePenalty (posteriorAspect (q n) n) ρ) ρ i j (B.noise c n ω)).trace / n -
          oraclePosteriorTraceMatrix ρ θx θy i j))
    {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    let data := fun n (ω : Ω n) a ↦ WithLp.toLp 2 (T c n ω a)
    let A := fun n (ω : Ω n) ↦ sphericalPosteriorSignalBlocks n (p n) (q n) ρ
      (data n ω) (B.rotation n)
    let κ := fun n (ω : Ω n) ↦ sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data n ω)
    let m := min b (oraclePlantedSchur g k (ρ^2) θx θy).trace / (1+C/b)^2
    Tendsto (fun n ↦ P n {ω | b • 1 ≤ (A n ω).toBlocks₂₂ ∧ ‖(A n ω).toBlocks₁₂‖ ≤ C}ᶜ)
      atTop (𝓝 0) →
      0 < m ∧ TendsToZeroInProbability P (fun n ω ↦ (κ n ω).1) ∧
        ∀ s < m, Tendsto (fun n ↦ P n {ω | (κ n ω).2 - (κ n ω).1 < s}) atTop (𝓝 0) := by
  intro data A κ m hgood
  have hf : HasPosteriorSchurBulkLimits P (B.noise c) ρ θx θy :=
    ⟨B.posterior_bulk_gap_transfer c hρ hρ₁ hb hgood, htrace⟩
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  have h₁ : ρ^2*θx*θy < ρ^2*θx := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 (mul_pos (sq_pos_of_pos hρ) hx.1)
  have h₂ : ρ^2*θx < ρ^2 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 (sq_pos_of_pos hρ)
  have hΔ := (sub_pos.mpr (h₁.trans (h₂.trans hr))).ne'
  exact spherical_posterior_gap_of_overlap_equations p q ρ hg hk (sq_pos_of_pos hρ) hr
    hx hy he P data (fun n _ ↦ B.rotation n) (fun n _ ↦ B.orthogonal n) hb hC
    (B.posterior_schur_entries_of_trace_limits hρ hρ₁ hg hk hp hq hΔ c hf) hgood

end Papers.arxiv_2612_50207.SphericalDesign
