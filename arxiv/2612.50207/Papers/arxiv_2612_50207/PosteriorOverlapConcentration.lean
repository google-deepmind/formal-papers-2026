/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedInverseLimits
public import Papers.arxiv_2612_50207.PosteriorOverlapMoments
public import Papers.arxiv_2612_50207.PosteriorOverlapProbability
public import Papers.arxiv_2612_50207.PosteriorRadialLimit
import Mathlib.Tactic

/-! # Posterior concentration of the squared overlaps in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Filter Set SphericalDesign
open scoped Topology

/-- The weighted trace estimates hold for the posterior given the chosen observations. -/
theorem sphericalOverlapPosterior_weighted_estimates (c : Bool) (n p q : ℕ) {ρ : ℝ}
    (hn : 0 < n) (hρ : |ρ| < 1) :
    ∀ᵐ d ∂sphericalDataLaw n p q ρ, PosteriorWeightedOverlapEstimates p q
      (sphericalOverlapPosterior c n p q ρ d)
      (empiricalGram (fun i ↦ ((sphericalAnalysisSample c d) i).ofLp)) ρ n := by
  cases c with
  | false =>
    simpa only [sphericalAnalysisSample_false, sphericalOverlapPosterior] using
      spherical_condKernel_weighted_overlap_estimates p q n ρ hn hρ
  | true =>
    cases n with
    | zero => omega
    | succ m => exact spherical_centered_condKernel_weighted_overlap_estimates p q m ρ hρ

/-- Above threshold, the two posterior mean squared deviations of the fitted squared
overlaps tend jointly to zero for the prescribed solution of the overlap equations. -/
theorem spherical_prior_posterior_overlap_concentration
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n d ↦
        let m := sphericalPosteriorOverlapDeviations n (p n) (q n) ρ
          (sphericalAnalysisSample c d) (sphericalOverlapPosterior c n (p n) (q n) ρ d) X Y
        max m.1 m.2) := by
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have ht := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 ha)).1 ⟨X,hX,Y,hY,he⟩
  obtain ⟨m, hm, hgap⟩ := spherical_prior_supercritical_posterior_eigenvalues hFSW p q
    hρ hρ₁ hg hk hp hq ht
  let s := m/2
  have hs : 0 < s := half_pos hm
  let a := 2*s⁻¹*(2+Real.sqrt 2*2)
  let b := 2*s⁻¹*Real.sqrt 2
  have hb : 0 < b := by dsimp [b]; positivity
  apply posteriorMoment_tendsToZero_of_trace_bound (s := s) (a := a) (b := b) _ _ _ _ _ hb
    ((hgap c).2 s (half_lt_self hm)).1
    (spherical_prior_projected_inverse_traces hFSW p q hρ hρ₁ hg hk hp hq hX hY he c)
    (spherical_posterior_radial_tendsToZero p q ha c)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  filter_upwards [sphericalOverlapPosterior_weighted_estimates c n (p n) (q n) hn ha] with d hd
  intro hfloor
  let z := sphericalAnalysisSample c d
  let μ := sphericalOverlapPosterior c n (p n) (q n) ρ d
  have h := posteriorOverlapDeviations_bound n (p n) (q n) ρ z μ X Y hs
    ⟨hX.1.le,hX.2.le⟩ ⟨hY.1.le,hY.2.le⟩ hfloor hd
  have hnneg := (sphericalPosteriorOverlapDeviations_nonneg n (p n) (q n) ρ z μ X Y).1
  change |max (sphericalPosteriorOverlapDeviations n (p n) (q n) ρ z μ X Y).1
    (sphericalPosteriorOverlapDeviations n (p n) (q n) ρ z μ X Y).2| ≤ _
  rw [abs_of_nonneg (hnneg.trans (le_max_left _ _))]
  exact h.trans_eq (by dsimp [a,b,z,μ]; ring)

/-- For every fixed tolerance the posterior mass outside the corresponding neighborhood
of the overlap pair tends to zero in probability under the data law. -/
theorem spherical_prior_posterior_overlap_tail
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) {ε : ℝ} (hε : 0 < ε) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n d ↦ (sphericalOverlapPosterior c n (p n) (q n) ρ d).real
        {θ | ε ≤ dist (sphericalPosteriorSquaredOverlaps n (p n) (q n) ρ
          (sphericalAnalysisSample c d) θ) (X,Y)}) := by
  intro η hη
  have h := spherical_prior_posterior_overlap_concentration hFSW p q hρ hρ₁ hg hk hp hq
    hX hY he c (η*ε^2/2) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro d hbad
  let z := sphericalAnalysisSample c d
  let μ := sphericalOverlapPosterior c n (p n) (q n) ρ d
  let A := sphericalPosteriorSquaredOverlaps n (p n) (q n) ρ z
  let m := sphericalPosteriorOverlapDeviations n (p n) (q n) ρ z μ X Y
  have hc : Continuous A := continuous_sphericalPosteriorSquaredOverlaps _ _ _ _ _
  have htail := posterior_pair_tail_le_squared_deviations μ A (X,Y) hε
    (((hc.fst.sub continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hc.snd.sub continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  change η ≤ |μ.real {θ | ε ≤ dist (A θ) (X,Y)}| at hbad
  rw [abs_of_nonneg measureReal_nonneg] at hbad
  change μ.real {θ | ε ≤ dist (A θ) (X,Y)} ≤ (m.1 + m.2) / ε^2 at htail
  have hsum := (le_div_iff₀ (sq_pos_of_pos hε)).1 (hbad.trans htail)
  change η * ε^2 / 2 ≤ |max m.1 m.2|
  exact (show η * ε^2 / 2 ≤ max m.1 m.2 by
    linarith only [hsum, le_max_left m.1 m.2, le_max_right m.1 m.2]).trans (le_abs_self _)

/-- Above the detection threshold, the same interior overlap pair gives posterior
concentration for known means and sample centering, at every fixed tolerance. -/
theorem spherical_prior_supercritical_posterior_overlap_concentration
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1,
      oracleOverlapEquations g k (ρ^2) X Y ∧ ∀ (c : Bool) (ε : ℝ), 0 < ε →
        TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
          (fun n d ↦ (sphericalOverlapPosterior c n (p n) (q n) ρ d).real
            {θ | ε ≤ dist (sphericalPosteriorSquaredOverlaps n (p n) (q n) ρ
              (sphericalAnalysisSample c d) θ) (X,Y)}) := by
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  obtain ⟨X,hX,Y,hY,he⟩ := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 ha)).2 hthr
  exact ⟨X,hX,Y,hY,he,fun c _ hε ↦ spherical_prior_posterior_overlap_tail hFSW p q
    hρ hρ₁ hg hk hp hq hX hY he c hε⟩

end Papers.arxiv_2612_50207
