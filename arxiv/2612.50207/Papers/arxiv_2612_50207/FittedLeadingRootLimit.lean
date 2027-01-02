/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformFullRoot
public import Papers.arxiv_2612_50207.WeakGapLimitContinuity
import Mathlib.Tactic

/-! # The fitted leading root along a convergent penalty sequence -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Removing the signal column preserves a positive limiting aspect ratio. -/
theorem bulk_aspect_of_full_aspect {p : ℕ → ℕ} {g : ℝ} (hg : 0 < g)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g)) :
    Tendsto (fun n : ℕ ↦ (p n:ℝ)/n) atTop (𝓝 g) ∧ ∀ᶠ n in atTop, 0 < p n := by
  have h₁ : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := hp.sub h₁
  rw [sub_zero] at h
  have hbulk : Tendsto (fun n : ℕ ↦ (p n:ℝ)/n) atTop (𝓝 g) := by
    apply h.congr
    intro n
    push_cast
    ring
  refine ⟨hbulk, ?_⟩
  filter_upwards [hbulk.eventually_const_lt hg] with n hn
  by_contra! hzero
  simp [Nat.eq_zero_of_le_zero hzero] at hn

/-- The full root limit is at least the bulk edge, with equality up to and including
the detection threshold. -/
theorem fittedLeadingRoot_limit_edge {g k ρ x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    let z := (x₀,y₀)
    let e := (candidateEdgeValues g k z).1
    let s := fullRootLimit g k ρ z
    e ≤ s ∧ (s = e ↔ ρ^2 ≤ scalarCriticalSquaredCorrelation g k x₀ y₀ (stationaryPoint g k z)) := by
  intro z e s
  have hs := candidateEdge_lt_fullRootLimit_iff (ρ := ρ) (z := z) hg hk hx₀ hy₀
  by_cases h : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x₀ y₀ (stationaryPoint g k z)
  · have heq : s = e := congrArg (scalarSpectral g k x₀ y₀) (performanceCoordinate_eq_stationary h)
    exact ⟨heq.ge, ⟨fun _ ↦ h, fun _ ↦ heq⟩⟩
  · have hlt : e < s := hs.mpr (lt_of_not_ge h)
    exact ⟨hlt.le, ⟨fun heq ↦ (hlt.ne' heq).elim, fun h' ↦ (h h').elim⟩⟩

/-- The leading root at the actual penalties converges to the deterministic root
at the limiting penalties for both centered samples, including at the threshold. -/
theorem gaussian_fittedLeadingRoot_tendsTo_fullRootLimit {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) {x₀ y₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    let t := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) ⟨0,by simp⟩
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    let t₀ := fullRootLimit g k ρ (x₀,y₀)
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |t c n ω-t₀|}) atTop (𝓝 0)) ∧
      ∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀) := by
  intro t t₀
  let K := Icc (x₀/2) (x₀+1) ×ˢ Icc (y₀/2) (y₀+1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hpos (z : ℝ × ℝ) (hz : z ∈ K) : 0 < z.1 ∧ 0 < z.2 :=
    ⟨(half_pos hx₀).trans_le hz.1.1, (half_pos hy₀).trans_le hz.2.1⟩
  have hin : ∀ᶠ n in atTop, (x n,y n) ∈ K := by
    filter_upwards [hx.eventually_const_lt (half_lt_self hx₀), hx.eventually_lt_const (by linarith : x₀ < x₀+1),
      hy.eventually_const_lt (half_lt_self hy₀), hy.eventually_lt_const (by linarith : y₀ < y₀+1)]
      with n h₁ h₂ h₃ h₄ using ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩⟩
  have hdet : Tendsto (fun n ↦ fullRootLimit g k ρ (x n,y n)) atTop (𝓝 t₀) :=
    (fullRootLimit_continuousAt (z := (x₀,y₀)) hg hk hx₀ hy₀).tendsto.comp (hx.prodMk_nhds hy)
  have uniform := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang hFSW P R μ u v
    hu hv hρ hi hl hg hk hp hq hK hpos).1
  have joint (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |t c n ω-t₀|}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (uniform _ (half_pos hε))
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hin, Metric.tendsto_nhds.mp hdet (ε/2) (half_pos hε)] with n hn hd
    apply measure_mono
    rintro ω ⟨c,hc⟩
    refine ⟨c,(x n,y n),hn,?_⟩
    change ε/2 ≤ |t c n ω - fullRootLimit g k ρ (x n,y n)|
    rw [Real.dist_eq] at hd
    have htri := abs_sub_le (t c n ω) (fullRootLimit g k ρ (x n,y n)) t₀
    linarith only [hc,hd,htri]
  refine ⟨joint, ?_⟩
  intro c ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (joint ε hε)
    (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ h ↦ ⟨c,h⟩)

end Papers.arxiv_2612_50207.SphericalDesign
