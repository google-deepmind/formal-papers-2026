/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedOrientationOverlap
public import Papers.arxiv_2612_50207.OracleCriticalSignal
public import Papers.arxiv_2612_50207.BoundedRegretMean
public import Papers.arxiv_2612_50207.OraclePriorValue
import Mathlib.Tactic

/-! # Theorem 4.1. Oracle optimality of ridge CCA in the spherical model -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set SphericalDesign
open scoped Topology

attribute [local irreducible] sphericalOracleFreshScoreSquaredCorrelation sphericalOracleSquaredOverlaps

local notation "K[" n "," p "," q "," ρ "]" => sphericalSamplingKernel n p q ρ
local notation "Q[" n "," p "," q "," ρ "," c "," θ "]" =>
  (fun d : SphericalSample n p q ↦
    sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c d) θ)

/-- At a fixed sequence of directions, the root mean square bounds the mean absolute
error. Markov's inequality gives the tail bound under the same sampling laws. -/
private theorem fixed_score_modes_of_mean_square
    (p q : ℕ → ℕ) {ρ t : ℝ} (ha : |ρ| ≤ 1) (ht : t ∈ Icc 0 1)
    (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool)
    (hmse : Tendsto (fun n ↦ ∫ d, (Q[n,p n,q n,ρ,c,θ n] d - t)^2
      ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0)) :
    let P := fun n ↦ K[n,p n,q n,ρ] (θ n)
    let Q := fun n ↦ Q[n,p n,q n,ρ,c,θ n]
    TendsToZeroInProbability P (fun n d ↦ Q n d - t) ∧
      Tendsto (fun n ↦ ∫ d, |Q n d - t| ∂P n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ d, Q n d ∂P n) atTop (𝓝 t) := by
  intro P Q
  change Tendsto (fun n ↦ ∫ d, (Q n d - t)^2 ∂P n) atTop (𝓝 0) at hmse
  have hQ (n : ℕ) : Measurable (Q n) :=
    (prior_score_measurable n (p n) (q n) ρ c).comp (measurable_id.prodMk measurable_const)
  have hu n d : Q n d ∈ Icc 0 1 := prior_score_unit n (p n) (q n) ha c (d,θ n)
  have hi n : Integrable (Q n) (P n) := Integrable.of_bound (hQ n).aestronglyMeasurable 1
    (.of_forall fun d ↦ (Real.norm_of_nonneg (hu n d).1).trans_le (hu n d).2)
  have hi₂ n : Integrable (fun d ↦ (Q n d - t)^2) (P n) := by
    apply Integrable.of_bound (((hQ n).sub measurable_const).pow_const 2).aestronglyMeasurable 1
    refine .of_forall fun d ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
    change -1 ≤ Q n d - t ∧ Q n d - t ≤ 1
    constructor <;> linarith only [(hu n d).1, (hu n d).2, ht.1, ht.2]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hmse
  rw [Real.sqrt_zero] at hs
  change Tendsto (fun n ↦ Real.sqrt (∫ d, (Q n d - t)^2 ∂P n)) atTop (𝓝 0) at hs
  have h₁ : Tendsto (fun n ↦ ∫ d, |Q n d - t| ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun d ↦ abs_nonneg _) (fun n ↦ ?_) hs
    simpa only [Real.sqrt_sq_eq_abs] using
      (integrable_sqrt_mean_le (P n) _ (hi₂ n) fun d ↦ sq_nonneg _).2
  refine ⟨?_, h₁, ?_⟩
  · intro ε hε
    exact probability_of_nonnegative_tail P (fun n d ↦ |Q n d - t|)
      (.of_forall fun n ↦ ((hi n).sub (integrable_const t)).abs)
      (fun n d ↦ abs_nonneg _) h₁ ε hε
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.1 h₁).2 ε hε] with n hn
    have he : (∫ d, Q n d ∂P n) - t = ∫ d, Q n d - t ∂P n := by
      rw [integral_sub (hi n) (integrable_const t)]
      simp
    rw [Real.dist_eq, he]
    exact abs_integral_le_integral_abs.trans_lt hn

/-- Theorem 4.1 (oracle optimality). The same overlap pair gives the fixed-direction
score limit, the supercritical alignment limits and the Bayes and minimax values.
The score uses the empirical oracle penalties with divisor n. Both known means and
sample centering are allowed. The external Fan–Sun–Wang input is explicit. -/
theorem spherical_oracle_optimality
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    ∃ X Y : ℝ,
      (if g*k < (ρ^2)^2 then
        X ∈ Ioo 0 1 ∧ Y ∈ Ioo 0 1 ∧ oracleOverlapEquations g k (ρ^2) X Y ∧
          ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
            oracleOverlapEquations g k (ρ^2) x y → x = X ∧ y = Y
       else X = 0 ∧ Y = 0) ∧
      (∀ c : Bool, SphericalOracleDecisionLimits p q ρ c (X*Y)) ∧
      (∀ (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool),
        let P := fun n ↦ K[n,p n,q n,ρ] (θ n)
        let Q := fun n ↦ Q[n,p n,q n,ρ,c,θ n]
        let t := ρ^2*X*Y
        TendsToZeroInProbability P (fun n d ↦ Q n d - t) ∧
          Tendsto (fun n ↦ ∫ d, |Q n d - t| ∂P n) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ∫ d, Q n d ∂P n) atTop (𝓝 t)) ∧
      (g*k < (ρ^2)^2 → ∀ (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool),
        let O := fun n (d : SphericalSample n (p n) (q n)) ↦
          sphericalOracleSquaredOverlaps n (p n) (q n) ρ (sphericalAnalysisSample c d) (θ n)
        Tendsto (fun n ↦ ∫ d, ((O n d).1-X)^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ ∫ d, ((O n d).2-Y)^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0)) := by
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hr := (sq_lt_one_iff_abs_lt_one ρ).2 ha
  by_cases ht : g*k < (ρ^2)^2
  · obtain ⟨X,hX,Y,hY,he,hD⟩ :=
      spherical_supercritical_oracle_bayes_minimax hFSW p q hρ hρ₁ hg hk hp hq ht
    have unique (x : ℝ) (hx : x ∈ Ioo 0 1) (y : ℝ) (hy : y ∈ Ioo 0 1)
        (hxy : oracleOverlapEquations g k (ρ^2) x y) : x = X ∧ y = Y :=
      informative_overlaps_unique g k (ρ^2) x y X Y hg hk (sq_pos_of_pos hρ) hr
        hx.1 hx.2 hy.1 hy.2 hX.1 hX.2 hY.1 hY.2 hxy he
    obtain ⟨x,hx,y,hy,hxy,hQ⟩ :=
      spherical_fixed_supercritical_oracle_fresh_score_mean_square hFSW p q hρ hρ₁ hg hk hp hq ht
    obtain ⟨hxX, hyY⟩ := unique x hx y hy hxy
    subst x
    subst y
    obtain ⟨a,ha',b,hb,hab,hO⟩ :=
      spherical_fixed_supercritical_oracle_alignments_mean_square hFSW p q hρ hρ₁ hg hk hp hq ht
    obtain ⟨hax,hby⟩ := unique a ha' b hb hab
    subst a
    subst b
    refine ⟨X, Y, ?_, hD, ?_, fun _ ↦ hO⟩
    · rw [ite_eq_left ht]
      exact ⟨hX, hY, he, unique⟩
    · intro θ c
      apply fixed_score_modes_of_mean_square p q ha.le _ θ c (hQ θ c)
      exact ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hX.1.le) hY.1.le,
        (mul_le_of_le_one_left hY.1.le ((mul_le_of_le_one_left hX.1.le hr.le).trans
          hX.2.le)).trans hY.2.le⟩
  · have low (c : Bool) : SphericalOracleDecisionLimits p q ρ c 0 ∧
        ∀ θ : ∀ n, SphericalParameters (p n) (q n),
          Tendsto (fun n ↦ ∫ d, (Q[n,p n,q n,ρ,c,θ n] d)^2 ∂K[n,p n,q n,ρ] (θ n))
            atTop (𝓝 0) := by
      rcases lt_or_eq_of_le (le_of_not_gt ht) with hsub | hcrit
      · exact ⟨spherical_subcritical_oracle_bayes_minimax hFSW p q hρ hρ₁ hg hk hp hq hsub c,
          fun θ ↦ spherical_fixed_subcritical_oracle_fresh_score_mean_square hFSW p q
            hρ.le hρ₁ hg hk hp hq hsub θ c⟩
      · exact spherical_critical_oracle_bayes_minimax_and_score hFSW p q hρ hρ₁ hg hk
          hp hq hcrit.symm c
    refine ⟨0, 0, by simp [ht], ?_, ?_, fun h ↦ (ht h).elim⟩
    · simpa only [mul_zero] using fun c ↦ (low c).1
    · intro θ c
      simpa only [mul_zero] using fixed_score_modes_of_mean_square p q ha.le
        (t := 0) ⟨le_rfl, zero_le_one⟩ θ c (by simpa only [sub_zero] using (low c).2 θ)

end Papers.arxiv_2612_50207
