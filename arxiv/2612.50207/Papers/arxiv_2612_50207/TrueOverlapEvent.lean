/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPriorSupercriticalEvent
public import Papers.arxiv_2612_50207.SphericalPriorGramBound
public import Papers.arxiv_2612_50207.OraclePenaltyMetricBounds
import Mathlib.Tactic

/-! # The spectral event used for transfer to the oracle ridge fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Matrix Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

/-- With probability tending to one, the least mode is separated, the shifted metric
is bounded, and the penalty shift is smaller than any fixed tolerance. The same
constants work for known means and for sample centering with the original divisor. -/
theorem spherical_prior_oracle_overlap_event
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2) :
    ∃ G > (0 : ℝ), ∃ M > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ℓ > (0 : ℝ),
      ∀ (c : Bool) (δ : ℝ), 0 < δ → Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ
        {d | let z := sphericalAnalysisSample c d
             z ∈ sphericalOracleSpectralEvent n (p n) (q n) ρ G M C ℓ ∧
               |(1-ρ^2)*(sphericalPosteriorLowEigenvalues n (p n) (q n) ρ z).1/ρ^2| < δ}ᶜ)
        atTop (𝓝 0) := by
  obtain ⟨m,hm,hjoint⟩ :=
    spherical_prior_supercritical_joint_spectral_event hFSW p q hρ hρ₁ hg hk hp hq hthr
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  obtain ⟨C,hC,hGram⟩ := spherical_prior_gram_norm_bound p q ha.le hg hk hp hq
  obtain ⟨M,hM,ℓ,hℓ,η,hη,hmetric⟩ :=
    eventually_oracle_shifted_metric_bounds p q hρ hρ₁ hg hk hC hp hq
  refine ⟨m/2,half_pos hm,M,hM,C,hC,ℓ,hℓ,?_⟩
  intro c δ hδ
  let f := (1-ρ^2)/ρ^2
  have hf : 0 < f := div_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 ha)) (sq_pos_of_pos hρ)
  let τ := min η (δ/f)
  have hτ : 0 < τ := lt_min hη (div_pos hδ hf)
  have hbad := (hjoint τ hτ (m/2) (half_lt_self hm)).add hGram
  rw [zero_add] at hbad
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ ↦ zero_le)
  filter_upwards [hmetric, eventually_gt_atTop (0 : ℕ)] with n hmet hn
  refine (measure_mono (t := _ ∪ _) ?_).trans (measure_union_le _ _)
  intro d hd
  by_contra hout
  have hspec := not_not.mp (fun h ↦ hout (Or.inl h))
  let z := sphericalAnalysisSample c d
  let κ := sphericalPosteriorLowEigenvalues n (p n) (q n) ρ z
  have hroot : |κ.1| < τ ∧ m/2 ≤ κ.2 ∧ m/2 ≤ κ.2-κ.1 := hspec c
  have hraw : ‖empiricalGram (fun i ↦ (d i).ofLp)‖ ≤ C :=
    le_of_not_gt (fun h ↦ hout (Or.inr h))
  have hnorm : ‖empiricalGram (fun i ↦ (z i).ofLp)‖ ≤ C := by
    cases c
    · simpa only [z,sphericalAnalysisSample_false] using hraw
    · exact (centered_empiricalGram_opNorm_le hn (fun i ↦ (d i).ofLp)).trans hraw
  obtain ⟨hBM,hx,hy⟩ := hmet z hnorm (hroot.1.trans_le (min_le_left _ _))
  have hshift : |(1-ρ^2)*κ.1/ρ^2| < δ := by
    rw [show (1-ρ^2)*κ.1/ρ^2 = κ.1*f by dsimp [f]; ring, abs_mul, abs_of_pos hf]
    exact (lt_div_iff₀ hf).1 (hroot.1.trans_le (min_le_right _ _))
  exact hd ⟨⟨by change κ.1 + m/2 ≤ κ.2; linarith only [hroot.2.2],hBM,hnorm,hx,hy⟩,hshift⟩

end Papers.arxiv_2612_50207
