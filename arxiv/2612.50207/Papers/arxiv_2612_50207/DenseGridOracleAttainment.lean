/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleOptimality
public import Papers.arxiv_2612_50207.GaussianCompactScoreLimits
public import Papers.arxiv_2612_50207.FittedLeadingRootLimit
import Mathlib.Tactic

/-! # Attainment of the limiting score at the oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

private theorem score_constant_unique {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (Q : ∀ n, Ω n → ℝ) {a b : ℝ}
    (ha : TendsToZeroInProbability P (fun n d ↦ Q n d - a))
    (hb : TendsToZeroInProbability P (fun n d ↦ Q n d - b)) : a = b := by
  by_contra hab
  let δ := |a-b|/3
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by norm_num)
  have h := (ha δ hδ).add (hb δ hδ)
  rw [zero_add] at h
  obtain ⟨n,hn⟩ := (h.eventually_lt_const (by exact zero_lt_one)).exists
  let A := {d : Ω n | δ ≤ |Q n d - a|}
  let B := {d : Ω n | δ ≤ |Q n d - b|}
  change P n A + P n B < 1 at hn
  have cover : univ ⊆ A ∪ B := by
    intro d _
    by_contra hn'
    have hA : |Q n d-a| < δ := lt_of_not_ge (fun h ↦ hn' (Or.inl h))
    have hB : |Q n d-b| < δ := lt_of_not_ge (fun h ↦ hn' (Or.inr h))
    have ht := abs_sub_le a (Q n d) b
    rw [abs_sub_comm a (Q n d)] at ht
    dsimp [δ] at hA hB hδ
    linarith
  have hc := (measure_mono (μ := P n) cover).trans (measure_union_le _ _)
  rw [measure_univ] at hc
  exact hn.not_ge hc

/-- The overlap solution of Theorem 4.1 gives the limiting performance at the limiting
oracle penalties. Both overlap coordinates are zero at and below the threshold. -/
theorem denseGrid_oracle_attainment
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n : ℕ ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K) :
    ∃ X Y : ℝ,
      (if g*k < (ρ^2)^2 then
        X ∈ Ioo 0 1 ∧ Y ∈ Ioo 0 1 ∧ oracleOverlapEquations g k (ρ^2) X Y ∧
          ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
            oracleOverlapEquations g k (ρ^2) x y → x = X ∧ y = Y
       else X = 0 ∧ Y = 0) ∧
      (∀ c : Bool, SphericalOracleDecisionLimits p q ρ c (X*Y)) ∧
      limitingScoreCorrSq g k ρ (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) = ρ^2*X*Y := by
  obtain ⟨X,Y,hspec,hdecision,horacle,_⟩ := spherical_oracle_optimality hFSW p q hρ hρ₁ hg hk
    (bulk_aspect_of_full_aspect hg hp).1 (bulk_aspect_of_full_aspect hk hq).1
  refine ⟨X,Y,hspec,hdecision,?_⟩
  let θ (n : ℕ) : SphericalParameters (p n) (q n) := Classical.choice inferInstance
  let P (n : ℕ) := sphericalSamplingKernel n (p n) (q n) ρ (θ n)
  let Q (n : ℕ) (d : SphericalSample n (p n) (q n)) :=
    sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ (sphericalAnalysisSample false d) (θ n)
  let L := limitingScoreCorrSq g k ρ
  let z := (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ)
  let zN (n : ℕ) := (oracleRidgePenalty (((p n+1:ℕ):ℝ)/n) ρ,
    oracleRidgePenalty (((q n+1:ℕ):ℝ)/n) ρ)
  have hz : Tendsto zN atTop (𝓝 z) := (hp.mul_const (1-ρ^2) |>.div_const (ρ^2)).prodMk_nhds
    (hq.mul_const (1-ρ^2) |>.div_const (ρ^2))
  have hevent : ∀ᶠ n in atTop, zN n ∈ K := hz.eventually (mem_interior_iff_mem_nhds.mp hint)
  have haz := hpos z (interior_subset hint)
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hL : Tendsto (fun n ↦ L (zN n)) atTop (𝓝 (L z)) :=
    (limitingScoreCorrSq_continuousAt hg hk haz.1 haz.2 ha).tendsto.comp hz
  have hu := (gaussian_paired_score_limits_uniform_on_compacts hFSW P
    (fun _ i d ↦ d i) (fun _ ↦ 0) (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) ha
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2)
    hg hk hp hq hK (fun z hz ↦ hpos z hz)).1
  apply score_constant_unique P Q _ (horacle θ false).1
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hu (ε/2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hevent, Metric.tendsto_nhds.mp hL _ (half_pos hε)] with n hn hLn
  apply measure_mono
  intro d hd
  let w := sphericalOracleDirection n (p n) (q n) ρ (sphericalAnalysisSample false d)
  refine ⟨false,zN n,hn,w,?_,Or.inr ?_⟩
  · exact selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _) _
      (hpos _ hn).1 (hpos _ hn).2
  · change ε ≤ |Q n d - L z| at hd
    change |L (zN n) - L z| < ε/2 at hLn
    change ε/2 ≤ |Q n d - L (zN n)|
    linarith only [hd,hLn,abs_sub_le (Q n d) (L (zN n)) (L z)]

end Papers.arxiv_2612_50207.SphericalDesign
