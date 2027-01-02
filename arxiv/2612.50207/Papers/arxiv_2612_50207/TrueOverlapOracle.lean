/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TrueOverlapAveraging
public import Papers.arxiv_2612_50207.TrueOverlapTransfer
public import Papers.arxiv_2612_50207.TrueOverlapEvent
public import Papers.arxiv_2612_50207.TrueOverlapMeanTransfer
import Mathlib.Tactic

/-! # Squared overlaps of the original oracle ridge fit with the true directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set SphericalDesign
open scoped Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

private theorem measurable_analyzed_overlap {n p q : ℕ} (c : Bool)
    (H : SphericalSample n p q → SphericalParameters p q → ℝ × ℝ)
    (hH : Measurable (Function.uncurry H)) :
    Measurable (fun z : SphericalSample n p q × SphericalParameters p q ↦
      H (sphericalAnalysisSample c z.1) z.2) := by
  let T (z : SphericalSample n p q × SphericalParameters p q) :=
    (sphericalAnalysisSample c z.1,z.2)
  have hT : Measurable T :=
    ((measurable_sphericalAnalysisSample n p q c).comp measurable_fst).prodMk measurable_snd
  exact hH.comp hT

attribute [local irreducible] sphericalOracleSquaredOverlaps sphericalLeastSquaredOverlaps

/-- In the supercritical spherical model the squared overlaps of the original oracle
ridge fit converge in mean square to the overlap parameters. Both centering conventions
use the empirical oracle penalties and the original divisor n. -/
theorem spherical_prior_true_oracle_overlaps_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) :
    Tendsto (fun n ↦ ∫ z, dist (sphericalOracleSquaredOverlaps n (p n) (q n) ρ
      (sphericalAnalysisSample c z.1) z.2) (X,Y)^2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0) := by
  let J := fun n ↦ J[n,p n,q n,ρ]
  let d' := fun n (d : SphericalSample n (p n) (q n)) ↦ sphericalAnalysisSample c d
  let A := fun n (z : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n)) ↦
    sphericalOracleSquaredOverlaps n (p n) (q n) ρ (d' n z.1) z.2
  let L := fun n (z : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n)) ↦
    sphericalLeastSquaredOverlaps n (p n) (q n) ρ (d' n z.1) z.2
  have ht : (X,Y).1 ∈ Icc (0 : ℝ) 1 ∧ (X,Y).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨⟨hX.1.le,hX.2.le⟩,⟨hY.1.le,hY.2.le⟩⟩
  refine overlapPair_mean_square_transfer J A L (X,Y) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun n ↦ measurable_analyzed_overlap c (sphericalOracleSquaredOverlaps n (p n) (q n) ρ)
      (measurable_sphericalOracleSquaredOverlaps n (p n) (q n) ρ)
  · exact fun n ↦ measurable_analyzed_overlap c (sphericalLeastSquaredOverlaps n (p n) (q n) ρ)
      (measurable_sphericalLeastSquaredOverlaps n (p n) (q n) ρ)
  · exact fun n z ↦ overlapPair_dist_le_one
      (sphericalOracleSquaredOverlaps_mem_unit n (p n) (q n) ρ (d' n z.1) z.2) ht
  · exact fun n z ↦ overlapPair_dist_le_one
      (sphericalLeastSquaredOverlaps_mem n (p n) (q n) ρ (d' n z.1) z.2) ht
  · exact spherical_prior_true_least_overlaps_mean_square hFSW p q hρ hρ₁ hg hk hp hq hX hY he c
  intro δ hδ
  have hthr := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))).1 ⟨X,hX,Y,hY,he⟩
  obtain ⟨G,hG,M,hM,C,hC,ℓ,hℓ,hgood⟩ :=
    spherical_prior_oracle_overlap_event hFSW p q hρ hρ₁ hg hk hp hq hthr
  obtain ⟨K,hK,η,hη,hclose⟩ :=
    empirical_oracle_squared_overlaps_close ρ G M C ℓ hρ hρ₁ hG hM hC hℓ
  let a := min η (δ/K)
  have ha : 0 < a := lt_min hη (div_pos hδ hK)
  let E := fun n ↦ {d | d' n d ∈ sphericalOracleSpectralEvent n (p n) (q n) ρ G M C ℓ ∧
    |(1-ρ^2)*(sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (d' n d)).1/ρ^2| < a}
  refine ⟨fun n ↦ Prod.fst ⁻¹' (E n), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgood c a ha)
      (fun _ ↦ zero_le)
    intro n
    have hmap : MeasurePreserving Prod.fst (J n) (J n).fst := ⟨measurable_fst,rfl⟩
    exact hmap.measure_preimage_le (E n)ᶜ
  · rintro n ⟨d,θ⟩ ⟨hs,heps⟩
    let z := d' n d
    let κ := sphericalPosteriorLowEigenvalues n (p n) (q n) ρ z
    have hgap : κ.1 + G ≤ κ.2 := hs.1
    have hsimple : κ.1 < κ.2 := by linarith only [hgap,hG]
    have h := hclose n (p n) (q n) z hs (heps.trans_le (min_le_left _ _)) θ
    change dist (sphericalOracleSquaredOverlaps n (p n) (q n) ρ z θ)
      (sphericalLeastSquaredOverlaps n (p n) (q n) ρ z θ) ≤ δ
    rw [sphericalLeastSquaredOverlaps_eq n (p n) (q n) ρ z hsimple θ]
    exact h.trans (by simpa only [mul_comm K] using
      ((lt_div_iff₀ hK).1 (heps.trans_le (min_le_right _ _))).le)

/-- Above threshold the same overlap pair works for both estimators and both centerings. -/
theorem spherical_prior_supercritical_true_overlaps_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1,
      oracleOverlapEquations g k (ρ^2) X Y ∧ ∀ c : Bool,
        Tendsto (fun n ↦ ∫ z, dist (sphericalLeastSquaredOverlaps n (p n) (q n) ρ
          (sphericalAnalysisSample c z.1) z.2) (X,Y)^2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ z, dist (sphericalOracleSquaredOverlaps n (p n) (q n) ρ
          (sphericalAnalysisSample c z.1) z.2) (X,Y)^2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0) := by
  obtain ⟨X,hX,Y,hY,he⟩ := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))).2 hthr
  exact ⟨X,hX,Y,hY,he,fun c ↦
    ⟨spherical_prior_true_least_overlaps_mean_square hFSW p q hρ hρ₁ hg hk hp hq hX hY he c,
     spherical_prior_true_oracle_overlaps_mean_square hFSW p q hρ hρ₁ hg hk hp hq hX hY he c⟩⟩

end Papers.arxiv_2612_50207
