/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianInformativePosteriorGap
public import Papers.arxiv_2612_50207.PosteriorCrossNorm
import Mathlib.Tactic

/-! # Gaussian limits and spectral floors for the projected inverse traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

private theorem norm_sq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (z : ι ⊕ κ → ℝ) :
    ‖toLp 2 z‖^2 = ‖toLp 2 (z ∘ Sum.inl)‖^2 + ‖toLp 2 (z ∘ Sum.inr)‖^2 := by
  simpa only [← dot_self_eq_normSq] using dotProduct_block z z

/-- Inserting a zero block on the signal coordinates does not increase the operator norm. -/
theorem deletedInverseEmbedded_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (E : Matrix κ κ ℝ) :
    ‖(fromBlocks 0 0 0 E : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)‖ ≤ ‖E‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  let y := toLp 2 (z.ofLp ∘ Sum.inr)
  have hy : ‖y‖ ≤ ‖z‖ := by
    have he := norm_sq_sum z.ofLp
    change ‖z‖^2 = _ + ‖y‖^2 at he
    nlinarith [sq_nonneg ‖toLp 2 (z.ofLp ∘ Sum.inl)‖, norm_nonneg y, norm_nonneg z]
  let D : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 0 0 0 E
  have he : ‖toLp 2 (D *ᵥ z.ofLp)‖^2 = ‖toLp 2 (E *ᵥ y.ofLp)‖^2 := by
    rw [norm_sq_sum, show D *ᵥ z.ofLp = Sum.elim (0 : ι → ℝ) (E *ᵥ y.ofLp) by
      simp [D, y, fromBlocks_mulVec]]
    change ‖(0 : EuclideanSpace ℝ ι)‖^2 + _ = _
    simp
  change ‖toLp 2 (D *ᵥ z.ofLp)‖ ≤ ‖E‖ * ‖z‖
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
  exact (E.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- A uniform deterministic error of order 1/n on high-probability events transfers a
bulk trace limit to every witness satisfying that bound. The witness event is taken with
outer probability, so selection of a witness as a measurable function is unnecessary. -/
theorem deletedInverse_witness_tail_of_comparison (P : ∀ n, Measure (Ω n))
    (good : ∀ n, Set (Ω n)) (bulk : ∀ n, Ω n → ℝ × ℝ) (t : ℝ × ℝ)
    (W : ℝ → ∀ n, Set (Ω n)) (C : ℝ)
    (hf : Tendsto (fun n ↦ P n (good n)ᶜ) atTop (𝓝 0))
    (ht : TendsToZeroInProbability P (fun n ω ↦ dist (bulk n ω) t))
    (hcmp : ∀ n, 0 < n → ∀ ω ∈ good n, ∀ ε, ω ∈ W ε n →
      ε ≤ C/(n : ℝ) + dist (bulk n ω) t) :
    ∀ ε > 0, Tendsto (fun n ↦ P n (W ε n)) atTop (𝓝 0) := by
  intro ε hε
  have he := half_pos hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C/(ε/2))
  have hs := hf.add (ht (ε/2) he)
  rw [zero_add] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hc : C/(n : ℝ) < ε/2 := (div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).2 (by
    have h := (div_lt_iff₀ he).1 (hN.trans_le (Nat.cast_le.mpr hn))
    linarith only [h])
  refine (measure_mono (t := (good n)ᶜ ∪ {ω | ε/2 ≤ |dist (bulk n ω) t|}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  by_cases hgood : ω ∈ good n
  · right
    change ε/2 ≤ |dist (bulk n ω) t|
    rw [abs_of_nonneg dist_nonneg]
    linarith only [hcmp n hn₀ ω hgood ε hω, hc]
  · exact Or.inl hgood

/-- For a single sequence of rotations, the Gaussian bulk inverse traces tend to the overlap
limits and the posterior bulk and the second full eigenvalue have positive floors. The same
constants apply with known means and with sample centering under the original divisor. -/
theorem gaussian_deleted_inverse_bulk_limits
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
      X ∈ Ioo (0 : ℝ) 1 → Y ∈ Ioo (0 : ℝ) 1 → oracleOverlapEquations g k (ρ^2) X Y →
      let data c n (ω : Ω n) i := toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i)
      let A c n (ω : Ω n) := sphericalPosteriorSignalBlocks n (p n) (q n) ρ (data c n ω) (B.rotation n)
      let κ c n (ω : Ω n) := sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data c n ω)
      ∃ b > (0 : ℝ), ∃ m > (0 : ℝ), ∀ c : Bool,
        Tendsto (fun n ↦ P n {ω | b • 1 ≤ (A c n ω).toBlocks₂₂ ∧ m ≤ (κ c n ω).2}ᶜ)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ P n {ω | 1/b < ‖(fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
          0 0 (A c n ω).toBlocks₂₂⁻¹)‖}) atTop (𝓝 0) ∧
        TendsToZeroInProbability P (fun n ω ↦
          dist (posteriorBulkTracePair n (A c n ω).toBlocks₂₂) (1-X,1-Y)) := by
  obtain ⟨B,hB⟩ := gaussian_finite_oracle_bulk_limits hFSW P R μ u v hu hv hρ hρ₁ hi hl
  obtain ⟨_,hκ⟩ := gaussian_supercritical_posterior_eigenvalues hFSW P R μ u v hu hv hρ hρ₁ hi hl
  refine ⟨B, ?_⟩
  intro g k X Y hg hk hp hq hX hY he data A κ
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  have hthr := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ) hr).1
    ⟨X,hX,Y,hY,he⟩
  obtain ⟨_, _, s, hs, hkappa⟩ := hκ hg hk hp hq hthr
  obtain ⟨b,hb,_,_,hbulk⟩ := hB hg hk hp hq (Or.inr ⟨hX,hY,he⟩)
  refine ⟨b,hb,s/2,half_pos hs,?_⟩
  intro c
  have hf := (hbulk c).2.2.1
  have h2 := ((hkappa c).2.2 (s/2) (half_lt_self hs)).1
  have hsum := hf.add h2
  rw [zero_add] at hsum
  refine ⟨?_,?_,(hbulk c).2.2.2.1⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    refine (measure_mono (t := {ω | b • 1 ≤ (A c n ω).toBlocks₂₂}ᶜ ∪
      {ω | (κ c n ω).2 < s/2}) ?_).trans (measure_union_le _ _)
    intro ω hbad
    by_cases h : b • 1 ≤ (A c n ω).toBlocks₂₂
    · exact Or.inr (lt_of_not_ge (fun h' ↦ hbad ⟨h,h'⟩))
    · exact Or.inl h
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω h hfloor
    change b • 1 ≤ (A c n ω).toBlocks₂₂ at hfloor
    exact (not_lt_of_ge ((deletedInverseEmbedded_norm_le (ι := Fin 2) _).trans
      (posDef_and_inverse_norm_of_lower_bound _ hb hfloor).2)) h

end Papers.arxiv_2612_50207.SphericalDesign
