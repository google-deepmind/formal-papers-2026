/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformNoiseEdge
public import Papers.arxiv_2612_50207.GaussianFullRootAtEdge
public import Papers.arxiv_2612_50207.GaussianFullRootOutlier
public import Papers.arxiv_2612_50207.ContinuousFullRootLimit
public import Papers.arxiv_2612_50207.FullLeadingRootOrder
import Mathlib.Tactic

/-! # Uniform convergence of the full leading ridge root in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- For the full Gaussian data pencil, the leading root converges to the
piecewise edge or outlier limit uniformly over any compact set of positive
penalty pairs and jointly for both centering conventions. The compact set
may cross the detection threshold. Both sample Gram matrices use divisor n. -/
theorem gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) :
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let L := fun c n (ω : Ω n) (z : ℝ × ℝ) ↦ selectedRidgeRoot z.1 z.2 (first n)
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    let s := fullRootLimit g k ρ
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ |L c n ω z - s z|})
      atTop (𝓝 0)) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K, |L c n ω z - s z|) := by
  intro first L s
  have point (c : Bool) (z : ℝ × ℝ) (hx : 0 < z.1) (hy : 0 < z.2) :
      TendsToZeroInProbability P (fun n ω ↦ L c n ω z - s z) := by
    by_cases hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)
    · have heq : s z = (candidateEdgeValues g k z).1 := by
        exact congrArg (scalarSpectral g k z.1 z.2) (performanceCoordinate_eq_stationary hsub)
      rw [heq]
      exact (gaussian_paired_full_root_tendsto_edge_of_le_critical
        hFSW P R μ u v hu hv hρ hi hl hg hk hx hy hp hq hsub).1 c
    · have hsup := lt_of_not_ge hsub
      obtain ⟨w, _, _, huniq, _, hpoint, _⟩ := gaussian_paired_full_root_tendsto_outlier_of_above_threshold
        hFSW P R μ u v hu hv hρ hi hl hg hk hx hy hp hq hsup
      obtain ⟨hW, hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
      have heq : s z = scalarSpectral g k z.1 z.2 w :=
        congrArg (scalarSpectral g k z.1 z.2) (huniq _ hW hr)
      rw [heq]
      exact hpoint c
  have tail {ε : ℝ} (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ |L c n ω z - s z|}) atTop (𝓝 0) :=
    compact_uniform_tail_of_antitone_penalties P L s
      (fun c n ω _ _ hx hy hab ↦ selectedLeadingRoot_antitone_penalties
        (ccaAnalysisRows (R n) (μ n) c ω) (first n).isLt hx hy hab.1 hab.2)
      (fun _ hx hy ↦ fullRootLimit_continuousAt hg hk hx hy) point hK hpos hε
  refine ⟨fun _ hε ↦ tail hε, ?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail (half_pos hε))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ abs (⨆ c : Bool, ⨆ z : K, |L c n ω z - s z|) at hω
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ abs_nonneg _)] at hω
  by_contra hbad
  have hle (c : Bool) (z : K) : |L c n ω z - s z| ≤ ε/2 :=
    le_of_lt (lt_of_not_ge fun h ↦ hbad ⟨c,z,z.2,h⟩)
  exact (half_lt_self hε).not_ge (hω.trans (Real.iSup_le
    (fun c ↦ Real.iSup_le (hle c) (half_pos hε).le) (half_pos hε).le))

end Papers.arxiv_2612_50207.SphericalDesign
