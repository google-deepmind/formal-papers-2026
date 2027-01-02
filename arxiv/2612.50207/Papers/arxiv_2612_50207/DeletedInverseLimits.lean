/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2612_50207.DeletedInverseProjected
public import Papers.arxiv_2612_50207.DeletedInverseGaussianWitness
public import Papers.arxiv_2612_50207.DeletedInverseMixture
import Mathlib.Tactic

/-! # The projected inverse trace limits in Appendix A.1 -/
@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Set WithLp SphericalDesign
open scoped Topology

/-- Removing the normalized blocks of the least mode preserves the limit of the
bounded inverse witnesses on an event where the second eigenvalue has a positive floor. -/
theorem projectedInverseTraces_tendsto_of_witness {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (D : ∀ n, Ω n → SphericalSample n (p n) (q n)) (ρ : ℝ) (t : ℝ × ℝ) {s : ℝ}
    (hs : 0 < s) (hfloor : Tendsto (fun n ↦ P n {ω |
      (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (D n ω)).2 < s}) atTop (𝓝 0))
    (hw : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | D n ω ∈
      posteriorTraceWitnessEvent n (p n) (q n) ρ (1/s) t ε}) atTop (𝓝 0)) :
    TendsToZeroInProbability P (fun n ω ↦ dist
      (sphericalProjectedInverseTraces n (p n) (q n) ρ (D n ω)) t) := by
  intro ε hε
  have he := half_pos hε
  have h := hfloor.add (hw (ε/2) he)
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le)
  obtain ⟨N,hN⟩ := exists_nat_gt ((1/s)/(ε/2))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hsmall : (1/s)/(n:ℝ) < ε/2 := (div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).2 (by
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [(div_lt_iff₀ he).1 (hN.trans_le hn')])
  refine (measure_mono (t := {ω | (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (D n ω)).2 < s}
    ∪ {ω | D n ω ∈ posteriorTraceWitnessEvent n (p n) (q n) ρ (1/s) t (ε/2)}) ?_).trans
    (measure_union_le _ _)
  intro ω hbad
  by_cases hf : (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (D n ω)).2 < s
  · exact Or.inl hf
  · exact Or.inr (projectedInverseTraces_mem_witness n (p n) (q n) ρ (D n ω) t hs
      (le_of_not_gt hf) hsmall (by simpa only [Set.mem_ofPred_eq,abs_of_nonneg dist_nonneg] using hbad))

/-- With fixed population directions and an arbitrary common row mean, both traces
converge for the known-mean residuals and for the sample-centered observations. -/
theorem SphericalDesign.gaussian_projected_inverse_traces {p q : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    (hg : 0 < g) (hk : 0 < k) (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) :
    TendsToZeroInProbability P (fun n ω ↦ dist (sphericalProjectedInverseTraces n (p n) (q n) ρ
      (fun i ↦ toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i))) (1-X,1-Y)) := by
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  have hthr := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ) hr).1
    ⟨X,hX,Y,hY,he⟩
  obtain ⟨_,h⟩ := gaussian_supercritical_posterior_eigenvalues hFSW P R μ u v hu hv hρ hρ₁ hi hl
  obtain ⟨_,_,m,hm,hgap⟩ := h hg hk hp hq hthr
  exact projectedInverseTraces_tendsto_of_witness _ _ _ _ (half_pos hm)
    (((hgap c).2.2 (m/2) (half_lt_self hm)).1)
    (gaussian_deleted_inverse_witness_tendsto hFSW P R μ u v hu hv hρ hρ₁ hi hl hg hk hp hq hX hY he c _)

/-- For every prescribed pair of interior overlaps, both traces converge jointly under
the spherical prior, for known means and sample centering with the original divisor n. -/
theorem spherical_prior_projected_inverse_traces
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y) (c : Bool) :
    TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
      (fun n d ↦ dist (sphericalProjectedInverseTraces n (p n) (q n) ρ
        (sphericalAnalysisSample c d)) (1-X,1-Y)) := by
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  have hthr := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ) hr).1
    ⟨X,hX,Y,hY,he⟩
  obtain ⟨m,hm,hlow⟩ := spherical_prior_supercritical_posterior_eigenvalues hFSW p q
    hρ hρ₁ hg hk hp hq hthr
  apply projectedInverseTraces_tendsto_of_witness _ _ _ _ (half_pos hm)
    ((hlow c).2 (m/2) (half_lt_self hm)).1
  intro ε hε
  apply sphericalDataLaw_vanishing_of_all_directions
  · intro n
    exact (measurable_sphericalAnalysisSample n (p n) (q n) c)
      (isClosed_posteriorTraceWitnessEvent _ _ _ _ _ _ _).measurableSet
  · intro θ
    exact gaussian_deleted_inverse_witness_tendsto hFSW
      (fun n ↦ sphericalSamplingKernel n (p n) (q n) ρ (θ n))
      (fun _ i d ↦ d i) (fun _ ↦ 0) (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val)
      (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
      (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) hρ hρ₁
      (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
      (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2)
      hg hk hp hq hX hY he c _ ε hε

/-- The two scalar limits follow from convergence in the max metric on pairs. -/
theorem projectedTrace_components_of_joint {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ × ℝ) (t : ℝ × ℝ)
    (h : TendsToZeroInProbability P (fun n ω ↦ dist (T n ω) t)) :
    TendsToZeroInProbability P (fun n ω ↦ (T n ω).1 - t.1) ∧
    TendsToZeroInProbability P (fun n ω ↦ (T n ω).2 - t.2) := by
  constructor <;> intro ε hε
  all_goals
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hω
    change ε ≤ |dist (T n ω) t|
    rw [abs_of_nonneg dist_nonneg, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  · exact le_trans hω (le_max_left _ _)
  · exact le_trans hω (le_max_right _ _)

/-- Above threshold the same interior overlap pair works for both centering conventions. -/
theorem spherical_prior_supercritical_projected_inverse_traces
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1,
      oracleOverlapEquations g k (ρ^2) X Y ∧ ∀ c : Bool,
      TendsToZeroInProbability (fun n ↦ sphericalDataLaw n (p n) (q n) ρ)
        (fun n d ↦ dist (sphericalProjectedInverseTraces n (p n) (q n) ρ
          (sphericalAnalysisSample c d)) (1-X,1-Y)) := by
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  obtain ⟨X,hX,Y,hY,he⟩ := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ) hr).2 hthr
  exact ⟨X,hX,Y,hY,he,spherical_prior_projected_inverse_traces hFSW p q hρ hρ₁ hg hk hp hq hX hY he⟩

end Papers.arxiv_2612_50207
