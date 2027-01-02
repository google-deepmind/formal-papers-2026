/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSpectralLowerBound
public import Papers.arxiv_2612_50207.GaussianSpectralUpperBound
import Mathlib.Tactic

/-! # Compactness of the implied spectral penalties in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

private theorem scaled_level_mem_Icc {r f b t V : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hlo : r/2 ≤ f) (hhi : f ≤ r+1) (hbt : b ≤ t) (htV : t ≤ V) :
    f*t ∈ Icc (r/2*b) ((r+1)*V) :=
  ⟨mul_le_mul hlo hbt hb.le ((half_pos hr).le.trans hlo),
   mul_le_mul hhi htV (hb.le.trans hbt) (by linarith)⟩

/-- With probability tending to one, the largest spectral eigenvalue is positive and
both implied penalties belong to a fixed compact subset of the positive quadrant.
One compact set works simultaneously for known means and sample centering.
The estimated penalties use the full view dimensions and divisor n in both cases. -/
theorem gaussian_paired_spectralPenalties_compact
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
    (hprod : g*k < 1) :
    let gx := fun n : ℕ ↦ ((p n + 1 : ℕ) : ℝ)/n
    let gy := fun n : ℕ ↦ ((q n + 1 : ℕ) : ℝ)/n
    let a := fun n ↦ (gx n * gy n)^(1/4 : ℝ)
    let Z := fun c n ↦ ccaAnalysisRows (R n) (μ n) c
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let L := fun c n (ω : Ω n) ↦
      (spectralMatrix_isHermitian (Z c n ω) (a n)).eigenvalues₀ (first n)
    let pen := fun c n (ω : Ω n) ↦ (gx n*L c n ω/a n, gy n*L c n ω/a n)
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K.Nonempty ∧ (∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) ∧
      Tendsto (fun n ↦ P n {ω | ∀ c : Bool, 0 < L c n ω ∧ pen c n ω ∈ K}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P n {ω | ∀ c : Bool, 0 < L c n ω ∧ pen c n ω ∈ K}ᶜ) atTop (𝓝 0) := by
  intro gx gy a Z first L pen
  let κ := (g*k)^(1/4 : ℝ)
  have hκ : 0 < κ := Real.rpow_pos_of_pos (mul_pos hg hk) _
  have ha : Tendsto a atTop (𝓝 κ) :=
    (Real.continuousAt_rpow_const (g*k) (1/4 : ℝ) (Or.inl (mul_pos hg hk).ne')).tendsto.comp
      (hp.mul hq)
  let L₀ := (1-κ^2)/κ
  obtain ⟨hL₀, hlower⟩ := gaussian_paired_spectralLeadingEigenvalue_lower_bound
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hprod
  let b := L₀/2
  have hb : 0 < b := half_pos hL₀
  have low := (hlower b hb (half_lt_self hL₀)).2
  obtain ⟨U, _, _, high⟩ := gaussian_paired_spectralLeadingEigenvalue_upper_bound
    P R μ u v hu hv hρ hi hl hg hk hp hq
  let V := max b U
  let rx := g/κ
  let ry := k/κ
  have hx : 0 < rx := div_pos hg hκ
  have hy : 0 < ry := div_pos hk hκ
  have hfx : Tendsto (fun n ↦ gx n/a n) atTop (𝓝 rx) := hp.div ha hκ.ne'
  have hfy : Tendsto (fun n ↦ gy n/a n) atTop (𝓝 ry) := hq.div ha hκ.ne'
  let interval := fun r : ℝ ↦ Icc (r/2*b) ((r+1)*V)
  let K := interval rx ×ˢ interval ry
  have interior (r : ℝ) (hr : 0 < r) : r*b ∈ interval r :=
    scaled_level_mem_Icc hr hb (half_le_self hr.le) (by linarith) le_rfl (le_max_left b U)
  refine ⟨K, isCompact_Icc.prod isCompact_Icc,
    ⟨(rx*b,ry*b), interior rx hx, interior ry hy⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨(mul_pos (half_pos hx) hb).trans_le hz.1.1,
      (mul_pos (half_pos hy) hb).trans_le hz.2.1⟩
  let good := fun n ↦ {ω : Ω n | ∀ c : Bool, 0 < L c n ω ∧ pen c n ω ∈ K}
  have fail : Tendsto (fun n ↦ P n (good n)ᶜ) atTop (𝓝 0) := by
    have tail := low.add high
    rw [zero_add] at tail
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hfx.eventually_const_lt (half_lt_self hx),
      hfx.eventually_lt_const (by linarith : rx < rx+1),
      hfy.eventually_const_lt (half_lt_self hy),
      hfy.eventually_lt_const (by linarith : ry < ry+1)] with n hxlo hxhi hylo hyhi
    refine (measure_mono ?_).trans (measure_union_le (μ := P n)
      {ω | ∃ c : Bool, L c n ω ≤ b} {ω | ∃ c : Bool, U < L c n ω})
    intro ω hout
    by_contra h
    apply hout
    intro c
    have hlo : b < L c n ω := lt_of_not_ge fun hc ↦ h (Or.inl ⟨c,hc⟩)
    have hhi : L c n ω ≤ V := (le_of_not_gt fun hc ↦ h (Or.inr ⟨c,hc⟩)).trans (le_max_right b U)
    refine ⟨hb.trans hlo, ?_⟩
    change gx n*L c n ω/a n ∈ interval rx ∧ gy n*L c n ω/a n ∈ interval ry
    rw [mul_div_right_comm (gx n), mul_div_right_comm (gy n)]
    exact ⟨scaled_level_mem_Icc hx hb hxlo.le hxhi.le hlo.le hhi,
      scaled_level_mem_Icc hy hb hylo.le hyhi.le hlo.le hhi⟩
  exact ⟨prob_tendsto_one_of_compl_tendsto_zero P good fail, fail⟩

end Papers.arxiv_2612_50207.SphericalDesign
