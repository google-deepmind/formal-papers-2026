/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFiniteOracleLimits
public import Papers.arxiv_2612_50207.GaussianPosteriorCoupling
public import Papers.arxiv_2612_50207.PositivePosteriorSeparation
public import Papers.arxiv_2612_50207.SubcriticalSchurLimit
public import Papers.arxiv_2612_50207.ZeroSignalPosteriorFloor
import Mathlib.Tactic

/-! # The posterior spectrum below the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

private theorem both_centerings {P : ∀ n, Measure (Ω n)} {E : Bool → ∀ n, Set (Ω n)}
    (h : ∀ c, Tendsto (fun n ↦ P n (E c n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n {ω | ∃ c, ω ∈ E c n}) atTop (𝓝 0) := by
  have hu := (h false).add (h true)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := E false n ∪ E true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c with
  | false => exact Or.inl hc
  | true => exact Or.inr hc

/-- In the Gaussian one-pair model below the detection threshold, the least eigenvalues of
the two posterior matrices, for known means and sample centering, simultaneously exceed a
fixed positive constant with probability tending to one. Both use the original divisor n. -/
theorem gaussian_subcritical_posterior_eigenvalue_floor
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hsub : (ρ^2)^2 < g*k) :
    let data c n (ω : Ω n) i := WithLp.toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i)
    let κ c n (ω : Ω n) := (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data c n ω)).1
    ∃ m > (0 : ℝ), ∀ s < m, Tendsto (fun n ↦ P n {ω | ∃ c, κ c n ω ≤ s}) atTop (𝓝 0) := by
  intro data κ
  rcases hρ.eq_or_lt with hzero | hpos
  · subst ρ
    refine ⟨min g k, lt_min hg hk, ?_⟩
    intro s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [hp.eventually_const_lt (hs.trans_le (min_le_left _ _)),
      hq.eventually_const_lt (hs.trans_le (min_le_right _ _))] with n hx hy
    have inc (l : ℕ) : (l : ℝ)/n ≤ ((l+1 : ℕ) : ℝ)/n := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ l) (Nat.cast_nonneg n)
    have hE : {ω : Ω n | ∃ c, κ c n ω ≤ s} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨c,h⟩
      change (sphericalPosteriorLowEigenvalues n (p n) (q n) 0 (data c n ω)).1 ≤ s at h
      rw [sphericalPosteriorLowEigenvalues_zero] at h
      exact (lt_min (hx.trans_le (inc _)) (hy.trans_le (inc _))).not_ge h
    simp only [hE, measure_empty]
  · obtain ⟨B,hB⟩ := gaussian_finite_oracle_bulk_limits hFSW P R μ u v hu hv hpos hρ₁ hi hl
    obtain ⟨b,hb,_,_,hbulk⟩ := hB hg hk hp hq (Or.inl ⟨hsub,rfl,rfl⟩)
    obtain ⟨C,hC,hcoupling⟩ :=
      gaussian_posterior_coupling_bound P R μ u v hu hv hpos hρ₁ hi hl B hg hk hp hq
    let M := oraclePlantedSchur g k (ρ^2) 0 0
    let d := (g*k-(ρ^2)^2)/(g+k)
    obtain ⟨hd,hM⟩ := oraclePlantedSchur_zero_floor hg hk hsub
    let m := min b d / (1+C/b)^2
    have hm : 0 < m := div_pos (lt_min hb hd)
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hC.le hb.le)))
    refine ⟨m,hm,?_⟩
    intro s hs
    apply both_centerings (E := fun c n ↦ {ω | κ c n ω ≤ s})
    intro c
    exact spherical_posterior_floor_of_positive_schur p q ρ P (data c)
      (fun n _ ↦ B.rotation n) (fun n _ ↦ B.orthogonal n) M hb hd hM
      (hbulk c).2.2.2.2.2 (hbulk c).2.2.1 (hcoupling c) s hs

end Papers.arxiv_2612_50207.SphericalDesign
