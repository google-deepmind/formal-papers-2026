/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TrueOverlapSelection
public import Papers.arxiv_2612_50207.TrueOverlapDisintegration
public import Papers.arxiv_2612_50207.TrueOverlapMeanTransfer
import Mathlib.Tactic

/-! # Mean-square convergence of the least-mode overlaps with the true directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Filter Set SphericalDesign
open scoped Topology

private theorem sq_dist_le_sum (a b : ℝ × ℝ) :
    dist a b ^ 2 ≤ (a.1-b.1)^2 + (a.2-b.2)^2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases le_total |a.1-b.1| |a.2-b.2| with h | h
  · rw [max_eq_right h, sq_abs]
    linarith [sq_nonneg (a.1-b.1)]
  · rw [max_eq_left h, sq_abs]
    linarith [sq_nonneg (a.2-b.2)]

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

/-- Posterior averaging gives mean-square convergence of the squared overlaps with the
true parameter drawn under the spherical prior, for both centering conventions.
The mean uses the joint law of the original observations and their population directions. -/
theorem spherical_prior_true_least_overlaps_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) :
    Tendsto (fun n ↦ ∫ z, dist (sphericalLeastSquaredOverlaps n (p n) (q n) ρ
        (sphericalAnalysisSample c z.1) z.2) (X,Y) ^ 2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0) := by
  let P := fun n ↦ sphericalDataLaw n (p n) (q n) ρ
  let T n := @sphericalAnalysisSample n (p n) (q n) c
  let μ n := sphericalOverlapPosterior c n (p n) (q n) ρ
  let κ n (d : SphericalSample n (p n) (q n)) :=
    sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (T n d)
  let f n (z : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n)) :=
    dist (sphericalLeastSquaredOverlaps n (p n) (q n) ρ z.1 z.2) (X,Y) ^ 2
  let R n (d : SphericalSample n (p n) (q n)) := ∫ θ, f n (T n d, θ) ∂μ n d
  let M n (d : SphericalSample n (p n) (q n)) :=
    sphericalPosteriorOverlapDeviations n (p n) (q n) ρ (T n d) (μ n d) X Y
  have hf n : Measurable (f n) :=
    ((measurable_sphericalLeastSquaredOverlaps n (p n) (q n) ρ).dist measurable_const).pow_const 2
  have hunit n z : f n z ∈ Icc (0:ℝ) 1 := by
    have hd := overlapPair_dist_le_one (t := (X,Y))
      (sphericalLeastSquaredOverlaps_mem n (p n) (q n) ρ z.1 z.2)
      ⟨⟨hX.1.le,hX.2.le⟩,⟨hY.1.le,hY.2.le⟩⟩
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ dist_nonneg hd 2).trans_eq (one_pow _)⟩
  have hnorm n z : ‖f n z‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hunit n z).1] using (hunit n z).2
  have hI n d : Integrable (fun θ ↦ f n (T n d,θ)) (μ n d) :=
    Integrable.of_bound ((hf n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (.of_forall fun θ ↦ hnorm _ (_,θ))
  have hu n d : R n d ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun θ ↦ (hunit n (T n d,θ)).1), ?_⟩
    exact (integral_mono (hI n d) (integrable_const (μ := μ n d) (1:ℝ))
      (fun θ ↦ (hunit n (T n d,θ)).2)).trans_eq (by simp)
  have hcomp n d (hgap : (κ n d).1 < (κ n d).2) : R n d ≤ 2*max (M n d).1 (M n d).2 := by
    let O := sphericalPosteriorSquaredOverlaps n (p n) (q n) ρ (T n d)
    have hO : Continuous O := continuous_sphericalPosteriorSquaredOverlaps _ _ _ _ _
    have hx := ((hO.fst.sub (continuous_const (y := X))).pow 2).integrable_of_hasCompactSupport
      (μ := μ n d) (.of_compactSpace _)
    have hy := ((hO.snd.sub (continuous_const (y := Y))).pow 2).integrable_of_hasCompactSupport
      (μ := μ n d) (.of_compactSpace _)
    change Integrable (fun θ ↦ ((O θ).1-X)^2) (μ n d) at hx
    change Integrable (fun θ ↦ ((O θ).2-Y)^2) (μ n d) at hy
    have hle : R n d ≤ ∫ θ, ((O θ).1-X)^2 + ((O θ).2-Y)^2 ∂μ n d := by
      apply integral_mono (hI n d) (hx.add hy)
      intro θ
      change dist (sphericalLeastSquaredOverlaps n (p n) (q n) ρ (T n d) θ) (X,Y)^2 ≤ _
      rw [sphericalLeastSquaredOverlaps_eq n (p n) (q n) ρ (T n d) hgap θ]
      exact sq_dist_le_sum _ (X,Y)
    rw [integral_add hx hy] at hle
    change R n d ≤ (M n d).1 + (M n d).2 at hle
    linarith only [hle, le_max_left (M n d).1 (M n d).2, le_max_right (M n d).1 (M n d).2]
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have ht := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 ha)).1 ⟨X,hX,Y,hY,he⟩
  obtain ⟨m,hm,hκ⟩ := spherical_prior_supercritical_posterior_eigenvalues hFSW p q
    hρ hρ₁ hg hk hp hq ht
  have hprob : TendsToZeroInProbability P R := by
    intro ε hε
    have htail := (((hκ c).2 (m/2) (half_lt_self hm)).2).add
      (spherical_prior_posterior_overlap_concentration hFSW p q hρ hρ₁ hg hk hp hq hX hY he c
        (ε/2) (half_pos hε))
    rw [zero_add] at htail
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    intro n
    let G := {d | (κ n d).2 - (κ n d).1 < m/2}
    let B := {d | ε/2 ≤ |max (M n d).1 (M n d).2|}
    apply (measure_mono (t := G ∪ B) ?_).trans (measure_union_le _ _)
    intro d hd
    by_cases hG : d ∈ G
    · exact Or.inl hG
    · right
      have hfloor : m/2 ≤ (κ n d).2 - (κ n d).1 := le_of_not_gt hG
      have hs := hcomp n d (by linarith)
      change ε ≤ |R n d| at hd
      rw [abs_of_nonneg (hu n d).1] at hd
      exact (show ε/2 ≤ max (M n d).1 (M n d).2 by linarith).trans (le_abs_self _)
  have hmean := trueOverlap_mean_of_bounded_tendsToZero P R
    (fun n ↦ measurable_trueOverlap_posterior_integral n (p n) (q n) ρ c (f n) (hf n)) hu hprob
  apply hmean.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact trueOverlap_posterior_averaging n (p n) (q n) ρ c hn (f n) (hf n) (hnorm n)

end Papers.arxiv_2612_50207
