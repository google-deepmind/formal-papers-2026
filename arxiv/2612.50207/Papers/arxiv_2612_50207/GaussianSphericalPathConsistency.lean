/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSphericalPathGap
public import Papers.arxiv_2612_50207.SphericalPathModelBounds
public import Papers.arxiv_2612_50207.CenteredCompactConsistency
import Mathlib.Tactic

/-! # Uniform consistency of the unsmoothed estimator on the spherical path -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath

open Matrix WithLp Filter Set MeasureTheory ProbabilityTheory SphericalDesign
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

variable (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n + 1) ⊕ Fin (q n + 1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n + 1) ⊕ Fin (q n + 1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n + 1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n + 1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance (4/5) (u n) (v n))) (P n))
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (1/5 : ℝ)))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (3/5 : ℝ)))

local notation "S[" n "]" => covariance (4/5) (u n) (v n)
/-- With a signal coordinate in each view, the pencil has at least two roots. -/
theorem pencil_dimension (k l : ℕ) :
    2 ≤ Fintype.card (Fin (k + 1) ⊕ Fin (l + 1)) := by simp; omega

local notation "dim[" n "]" => pencil_dimension (p n) (q n)
local notation "Z[" n "," ω "," c "]" => ccaAnalysisRows (R n) (μ n) c ω
local notation "ν[" n "," c "]" => cond c (n-1) n
local notation "A[" n "," ω "," c "," z "]" => fittedScorePopulation S[n] dim[n]
  (Prod.fst z) (Prod.snd z) (fun i ↦ toLp 2 (Z[n,ω,c] i))
local notation "H[" n "," ω "," c "," z "]" => traceCovarianceWithDivisor ν[n,c] dim[n]
  (Prod.fst z) (Prod.snd z) Z[n,ω,c]
local notation "Q[" n "," ω "," c "," z "]" => traceCorrSqWithDivisor ν[n,c] dim[n]
  (Prod.fst z) (Prod.snd z) Z[n,ω,c]

private theorem gap_at_each_penalty (c : Bool) {g : ℝ}
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ b : Bool,
      uniformRidgeSeparation Z[n,ω,b] dim[n] path g}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ path, g ≤
      leadingRidgeGap dim[n] z.1 z.2 (empiricalGram Z[n,ω,c])}) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hgap tendsto_const_nhds _
    (fun _ ↦ measureReal_le_one)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω hω z hz
  refine (hω c).2.trans (ciInf_le ?_ (⟨z,hz⟩ : path))
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨hx,hy⟩ := path_penalty_bounds.2.2 a a.property
  have hℓ : (0 : ℝ) < 1/50 := by norm_num
  obtain ⟨F,hF,_⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef Z[n,ω,c])
    (hℓ.trans_le hx.1) (hℓ.trans_le hy.1)
  exact sub_nonneg.mpr ((hF _).symm.trans_le ((F.decreasing (show
    (0 : Fin 2).castLE dim[n] ≤ (1 : Fin 2).castLE dim[n] from Nat.zero_le _)).trans_eq (hF _)))

include hFSW hu hv hi hl hp hq in
/-- Proposition B.1. Over the entire spherical penalty path, the ordinary trace correction
consistently estimates the population covariance and squared correlation of the fitted scores.
Both fits use the Gram divisor n. Their trace divisors are n for known means and n−1 after
sample centering. -/
theorem gaussian_uniform_consistency_of_fanSunWang (c : Bool) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : path, ‖H[n,ω,c,z.val] - A[n,ω,c,z.val]‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : path,
      |Q[n,ω,c,z.val] - covarianceCorrSq A[n,ω,c,z.val]|) := by
  obtain ⟨g, hg, hsep⟩ := gaussian_uniform_separation_of_fanSunWang
    hFSW P R μ u v hu hv hi hl hp hq
  have hgap := gap_at_each_penalty P R μ c hsep
  have hS n := (model_covariance_bounds (u n) (v n) (hu n) (hv n)).1
  have hM (n : ℕ) : ‖S[n]‖ ≤ (Real.sqrt 2)^2 := by
    rw [Real.sq_sqrt (by norm_num)]
    exact (model_covariance_bounds (u n) (v n) (hu n) (hv n)).2
  have hxx (n : ℕ) : ((S[n]).toBlocks₁₁ - (1 : ℝ) • 1).PosSemidef := by
    rw [(model_marginals (u n) (v n)).1, one_smul, sub_self]
    exact PosSemidef.zero
  have hyy (n : ℕ) : ((S[n]).toBlocks₂₂ - (1 : ℝ) • 1).PosSemidef := by
    rw [(model_marginals (u n) (v n)).2, one_smul, sub_self]
    exact PosSemidef.zero
  obtain ⟨_, hK, hk⟩ := path_penalty_bounds
  have hD := total_dimension_bound hp hq
  cases c with
  | false =>
    let R₀ := fun n i (ω : Ω n) ↦ R n i ω - μ n
    have hi₀ n : iIndepFun (R₀ n) (P n) :=
      (hi n).comp (fun _ x ↦ x - μ n) (fun _ ↦ by fun_prop)
    have hl₀ n i : HasLaw (R₀ n i) (multivariateGaussian 0 S[n]) (P n) :=
      (gaussian_shift_to_zero (μ n) S[n]).fun_comp_hasLaw (hl n i)
    refine ⟨gaussian_compact_covariance_consistent P R₀ _ hS hi₀ hl₀ (fun n ↦ dim[n]) path
      hK hk (by norm_num) (by positivity) hM hg (by norm_num) hD hgap, ?_⟩
    exact gaussian_compact_correlation_consistent P R₀ _ hS hi₀ hl₀ (fun n ↦ dim[n]) path
      hK hk (by norm_num) (by positivity) hM hg (by norm_num) hD hgap (by norm_num) hxx hyy
  | true =>
    refine ⟨gaussian_centered_compact_covariance_consistent P R μ _ hS hi hl (fun n ↦ dim[n])
      path hK hk (by norm_num) (by positivity) hM hg (by norm_num) hD hgap, ?_⟩
    exact gaussian_centered_compact_correlation_consistent P R μ _ hS hi hl (fun n ↦ dim[n])
      path hK hk (by norm_num) (by positivity) hM hg (by norm_num) hD hgap (by norm_num) hxx hyy

end Papers.arxiv_2612_50207.SphericalPath
