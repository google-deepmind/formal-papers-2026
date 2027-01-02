/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSphericalPathConsistency
public import Papers.arxiv_2612_50207.FiniteGridTuning
import Mathlib.Tactic

/-! # Tuning the unsmoothed estimator on the spherical path in Proposition B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath

open Filter MeasureTheory ProbabilityTheory Set SphericalDesign WithLp
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

variable (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n + 1) ⊕ Fin (q n + 1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n + 1) ⊕ Fin (q n + 1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n + 1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n + 1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance (4/5) (u n) (v n))) (P n))
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (1/5 : ℝ)))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (3/5 : ℝ)))

local notation "dim[" n "]" => pencil_dimension (p n) (q n)
local notation "Z[" n "," ω "," c "]" => ccaAnalysisRows (R n) (μ n) c ω
local notation "Qhat[" n "," ω "," c "," z "]" =>
  traceCorrSqWithDivisor (cond c (n-1) n) dim[n] (Prod.fst z) (Prod.snd z) Z[n,ω,c]
local notation "Q[" n "," ω "," c "," z "]" =>
  covarianceCorrSq (fittedScorePopulation (covariance (4/5) (u n) (v n)) dim[n]
    (Prod.fst z) (Prod.snd z) (fun i ↦ toLp 2 (Z[n,ω,c] i)))

include hFSW hu hv hi hl hp hq

/-- On the full path the reported squared correlation is consistent at any selected
penalty. Approximate maximizers have vanishing regret relative to the path supremum. -/
theorem gaussian_path_tuning_of_fanSunWang (c : Bool) (chosen : ∀ n, Ω n → path) :
    let estimate := fun n (ω : Ω n) (z : path) ↦ Qhat[n,ω,c,z.val]
    let target := fun n (ω : Ω n) (z : path) ↦ Q[n,ω,c,z.val]
    TendsToZeroInProbability P (fun n ω ↦ estimate n ω (chosen n ω) - target n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ z, estimate n ω z) - ε n ω ≤ estimate n ω (chosen n ω)) →
        (∀ n, ∀ᵐ ω ∂P n, 0 ≤ tuningRegret (target n ω) (chosen n ω) ∧
          tuningRegret (target n ω) (chosen n ω) ≤
            2 * uniformError (estimate n ω) (target n ω) + ε n ω) ∧
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (target n ω) (chosen n ω)) ∧
        TendsToZeroInProbability P (fun n ω ↦ 2 * uniformError (estimate n ω) (target n ω) + ε n ω) := by
  intro estimate target
  exact unitInterval_criterion_tuning P estimate target chosen
    (fun _ _ _ ↦ traceCorrSqWithDivisor_mem_Icc _ _ _ _ _)
    (fun n _ _ ↦ fittedScoreCorrSq_mem_Icc _ (model_covariance_bounds (u n) (v n) (hu n) (hv n)).1
      _ _ _ _)
    (gaussian_uniform_consistency_of_fanSunWang hFSW P R μ u v hu hv hi hl hp hq c).2

/-- On a fixed nonempty grid the benchmark is the maximum fitted population squared
correlation on that same grid. The error tolerance may be random and may equal zero. -/
theorem gaussian_finite_grid_tuning_of_fanSunWang (c : Bool) (G : Finset path) (hne : G.Nonempty)
    (chosen : ∀ n, Ω n → ↥G) :
    let estimate := fun n (ω : Ω n) (z : path) ↦ Qhat[n,ω,c,z.val]
    let target := fun n (ω : Ω n) (z : path) ↦ Q[n,ω,c,z.val]
    TendsToZeroInProbability P
      (fun n ω ↦ estimate n ω (chosen n ω).val - target n ω (chosen n ω).val) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, G.sup' hne (estimate n ω) - ε n ω ≤ estimate n ω (chosen n ω).val) →
        TendsToZeroInProbability P
          (fun n ω ↦ G.sup' hne (target n ω) - target n ω (chosen n ω).val) := by
  intro estimate target
  exact finiteGrid_criterion_tuning P G hne estimate target chosen
    (fun _ _ _ ↦ traceCorrSqWithDivisor_mem_Icc _ _ _ _ _)
    (fun n _ _ ↦ fittedScoreCorrSq_mem_Icc _ (model_covariance_bounds (u n) (v n) (hu n) (hv n)).1
      _ _ _ _)
    (gaussian_uniform_consistency_of_fanSunWang hFSW P R μ u v hu hv hi hl hp hq c).2

end Papers.arxiv_2612_50207.SphericalPath
