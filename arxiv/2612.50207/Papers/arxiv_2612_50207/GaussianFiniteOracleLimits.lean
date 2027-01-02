/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianOracleExterior
public import Papers.arxiv_2612_50207.OraclePenaltyTransfer
public import Papers.arxiv_2612_50207.FiniteOraclePosteriorUnits
import Mathlib.Tactic

/-! # Finite-sample oracle penalties in the Gaussian one-pair model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- At the sample-dimension oracle penalties, the actual posterior bulk has a positive
floor and its inverse traces converge to the overlap limits. All four effective traces
converge and the empirical signal Schur complement converges in operator norm. The same
rotation and floor apply to known means and to sample centering with divisor n. -/
theorem gaussian_finite_oracle_bulk_limits
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k X Y : ℝ}, 0 < g → 0 < k →
      Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) → Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
      (((ρ^2)^2 < g*k ∧ X = 0 ∧ Y = 0) ∨
        (X ∈ Ioo (0 : ℝ) 1 ∧ Y ∈ Ioo (0 : ℝ) 1 ∧ oracleOverlapEquations g k (ρ^2) X Y)) →
      let x n := oracleRidgePenalty (posteriorAspect (p n) n) ρ
      let y n := oracleRidgePenalty (posteriorAspect (q n) n) ρ
      let a := ρ/(1-ρ^2)
      let A c n (ω : Ω n) := sphericalPosteriorSignalBlocks n (p n) (q n) ρ
        (fun i ↦ WithLp.toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i)) (B.rotation n)
      ∃ b > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ c,
        HasPosteriorSchurBulkLimits P (B.noise c) ρ X Y ∧
        Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n (x n) (y n) ρ δ (B.noise c n ω)})
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ P n {ω | b • 1 ≤ (A c n ω).toBlocks₂₂}ᶜ) atTop (𝓝 0) ∧
        TendsToZeroInProbability P (fun n ω ↦
          dist (posteriorBulkTracePair n (A c n ω).toBlocks₂₂) (1-X,1-Y)) ∧
        (∀ i j, TendsToZeroInProbability P (fun n ω ↦
          a * (effectiveBlock n (x n) (y n) ρ i j (B.noise c n ω)).trace / n -
            oraclePosteriorTraceMatrix ρ X Y i j)) ∧
        TendsToZeroInProbability P (fun n ω ↦
          ‖signalSchurComplement (A c n ω) - oraclePlantedSchur g k (ρ^2) X Y‖) := by
  obtain ⟨B, hB⟩ := gaussian_fixed_oracle_bulk_limits hFSW P R μ u v hu hv hρ hρ₁ hi hl
  refine ⟨B, ?_⟩
  intro g k X Y hg hk hp hq hc x y a A
  obtain ⟨η,hη,he⟩ := hB hg hk hp hq hc
  have hΔ : 1-ρ^2*X*Y ≠ 0 := by
    rcases hc with ⟨_,rfl,rfl⟩ | ⟨hX,hY,_⟩
    · simp
    · have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
      have h₁ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg ρ) hX.1.le) hY.2.le
      have h₂ := mul_le_of_le_one_right (sq_nonneg ρ) hX.2.le
      exact (sub_pos.mpr ((h₁.trans h₂).trans_lt hr)).ne'
  have transfer (c : Bool) := B.finite_oracle_bulk_limits hρ hρ₁ hg hk hp hq c hη
    (he c).1 (he c).2.1 (he c).2.2
  have units (c : Bool) := B.posterior_bulk_gap_and_marginals hρ hρ₁ c
    (transfer c).1 (transfer c).2
  choose b hb hfloor using fun c ↦ (units c).1
  refine ⟨min (b false) (b true), lt_min (hb _) (hb _),
    min (η/2) (ρ/2), lt_min (half_pos hη) (half_pos hρ), ?_⟩
  intro c
  have hbc : min (b false) (b true) ≤ b c := by cases c <;> simp
  have hf := (transfer c).1
  refine ⟨hf, B.finite_oracle_root_margin hρ hρ₁ hg hk hp hq c hη (he c).1,
    ?_, (units c).2, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfloor c)
      (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad hok
    apply hbad
    change min (b false) (b true) • 1 ≤ (A c n ω).toBlocks₂₂
    exact (smul_le_smul_of_nonneg_right hbc
      (show 0 ≤ (1 : Matrix (Fin (p n) ⊕ Fin (q n)) _ ℝ) from zero_le_one)).trans hok
  · exact effectiveBlock_trace_limits_of_upper P (B.noise c) x y ρ a _
      (oraclePosteriorTraceMatrix_transpose ρ X Y) hf.trace
  · exact signalSchurNormLimit_of_entries P _ _
      (B.posterior_schur_entries_of_trace_limits hρ hρ₁ hg hk hp hq hΔ c hf)

end Papers.arxiv_2612_50207.SphericalDesign
