/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleScoreIdentity
public import Papers.arxiv_2612_50207.OverlapProductLimit
public import Papers.arxiv_2612_50207.TrueOverlapOracle
import Mathlib.Tactic

/-! # Population squared correlation of the oracle fit in the spherical model -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set SphericalDesign
open scoped Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

attribute [local irreducible] sphericalOracleSquaredOverlaps sphericalOracleFreshScoreSquaredCorrelation

/-- At the empirical oracle penalties, the fresh-score squared correlation converges in
mean square under the joint law of the observations and the true population directions. -/
theorem spherical_prior_oracle_fresh_score_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ ^ 2) X Y) (c : Bool) :
    Tendsto (fun n ↦ ∫ z, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
      (sphericalAnalysisSample c z.1) z.2 - ρ ^ 2 * X * Y) ^ 2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0) := by
  let T n (z : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n)) :=
    (sphericalAnalysisSample c z.1, z.2)
  let F n := Function.uncurry (sphericalOracleSquaredOverlaps n (p n) (q n) ρ)
  let A n := F n ∘ T n
  have hA (n : ℕ) : Measurable (A n) := by
    have hF : Measurable (F n) := measurable_sphericalOracleSquaredOverlaps n (p n) (q n) ρ
    have hT : Measurable (T n) :=
      ((measurable_sphericalAnalysisSample n (p n) (q n) c).comp measurable_fst).prodMk measurable_snd
    exact hF.comp hT
  have hu (n : ℕ) (z : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n)) :
      (A n z).1 ∈ Icc 0 1 ∧ (A n z).2 ∈ Icc 0 1 :=
    sphericalOracleSquaredOverlaps_mem_unit n (p n) (q n) ρ (T n z).1 (T n z).2
  have hlim := spherical_prior_true_oracle_overlaps_mean_square
    hFSW p q hρ hρ₁ hg hk hp hq hX hY he c
  simp only [sphericalOracleFreshScoreSquaredCorrelation_eq]
  exact overlapPair_scaled_product_mean_square (fun n ↦ J[n,p n,q n,ρ]) A (X,Y) (ρ ^ 2)
    hA hu ⟨⟨hX.1.le, hX.2.le⟩, ⟨hY.1.le, hY.2.le⟩⟩ hlim

/-- Above the detection threshold a single pair of overlap limits gives the limiting
fresh-score squared correlation for known means and sample centering, both with divisor n. -/
theorem spherical_prior_supercritical_oracle_fresh_score_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g * k < (ρ ^ 2) ^ 2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1,
      oracleOverlapEquations g k (ρ ^ 2) X Y ∧ ∀ c : Bool,
        Tendsto (fun n ↦ ∫ z, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
          (sphericalAnalysisSample c z.1) z.2 - ρ ^ 2 * X * Y) ^ 2 ∂J[n,p n,q n,ρ])
          atTop (𝓝 0) := by
  obtain ⟨X,hX,Y,hY,he⟩ := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))).2 hthr
  exact ⟨X,hX,Y,hY,he,fun c ↦
    spherical_prior_oracle_fresh_score_mean_square hFSW p q hρ hρ₁ hg hk hp hq hX hY he c⟩

end Papers.arxiv_2612_50207
