/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventSpectralRepresentation
public import Papers.arxiv_2612_50207.CandidateEdgeNoiseBound
public import Papers.arxiv_2612_50207.ExteriorTraceAnalytic
public import Papers.arxiv_2612_50207.FiniteTraceTestsProbability
public import Papers.arxiv_2612_50207.GaussianEndpointSchurLimit
public import Papers.arxiv_2612_50207.StieltjesLimitTransfer
import Mathlib.Tactic

/-! # The marginal noise trace limits below one

A bound on the sample noise roots confines both weighted spectral sums to the
same interval. A finite set of comparisons above one then controls their values
at any fixed shift above that interval and above the candidate edge.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

private abbrev Test := {s : ℝ // 1 < s} × {η : ℝ // 0 < η}

/-- A noise-root margin at one confines every ordered root to this closed interval. -/
theorem roots_mem_of_margin {p q m : ℕ} (n : ℕ)
    (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : BulkExterior n x y 1 δ W) :
    ∀ j, selectedRidgeRoot x y j (bulkGram n W) ∈ Icc (-1) (1-δ) := by
  let S := bulkGram n W
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  intro j
  refine ⟨?_, le_sub_iff_add_le.mpr (h j)⟩
  change -1 ≤ selectedRidgeRoot x y j S
  rw [← hr j]
  exact (ridgeRoot_mem_Icc S hS hx hy ⟨F.basis j, F.basis.ne_zero j, F.eigen j⟩).1

private theorem finite_bulk_trace_tests {g k x y t δ Mx My ε : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 < δ) (ht : 1-δ < t) (he : (candidateEdgeValues g k (x,y)).1 < t) (hε : 0 < ε) :
    ∃ U : Finset Test, ∀ {p q m : ℕ} (n : ℕ) (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ),
      (p : ℝ)/(n*x) ≤ Mx → (q : ℝ)/(n*y) ≤ My → BulkExterior n x y 1 δ W →
      (∀ z ∈ U, dist (bulkResolventTraces n W x y z.1.val)
        (exteriorTracePair g k x y z.1.val) < z.2.val) →
      dist (bulkResolventTraces n W x y t) (exteriorTracePair g k x y t) < ε := by
  classical
  let f := exteriorTracePair g k x y
  let e := (candidateEdgeValues g k (x,y)).1
  have hfx : AnalyticOnNhd ℝ (fun s ↦ (f s).1) (Ioi e) :=
    fun s hs ↦ (exteriorTracePair_analyticAt hg hk hx hy hs).contDiffAt.fst.analyticAt
  have hfy : AnalyticOnNhd ℝ (fun s ↦ (f s).2) (Ioi e) :=
    fun s hs ↦ (exteriorTracePair_analyticAt hg hk hx hy hs).contDiffAt.snd.analyticAt
  have hb : 1-δ < 1 := sub_lt_self _ hδ
  obtain ⟨Ux, hUx⟩ := finite_spectral_trace_tests (M := Mx) hb ht he hfx hε
  obtain ⟨Uy, hUy⟩ := finite_spectral_trace_tests (M := My) hb ht he hfy hε
  refine ⟨Ux ∪ Uy, ?_⟩
  intro p q m n W hMx hMy hgood htests
  let S := bulkGram n W
  let d := fun j ↦ selectedRidgeRoot x y j S
  let v := fun j ↦ selectedRidgeDirection x y j S
  let wx := fun j ↦ blockSpectralWeight n Sum.inl (v j)
  let wy := fun j ↦ blockSpectralWeight n Sum.inr (v j)
  have hd : ∀ j, d j ∈ Icc (-1) (1-δ) := roots_mem_of_margin n W hx hy hgood
  have rep {s : ℝ} (hs : 1-δ < s) : bulkResolventTraces n W x y s =
      (∑ j, wx j / (s-d j), ∑ j, wy j / (s-d j)) :=
    bulkResolventTraces_spectral_sum n W hx hy (fun j ↦ ((hd j).2.trans_lt hs).ne')
  have hm := bulkSpectralWeight_total_bounds n W hx hy
  rw [rep ht, Prod.dist_eq, max_lt_iff]
  constructor
  · apply hUx d wx hd (fun j ↦ blockSpectralWeight_nonneg _ _ _) (hm.1.trans hMx)
    intro z hz
    have h := htests z (Finset.mem_union_left _ hz)
    rw [rep (hb.trans z.1.property), Prod.dist_eq, max_lt_iff] at h
    exact h.1
  · apply hUy d wy hd (fun j ↦ blockSpectralWeight_nonneg _ _ _) (hm.2.trans hMy)
    intro z hz
    have h := htests z (Finset.mem_union_right _ hz)
    rw [rep (hb.trans z.1.property), Prod.dist_eq, max_lt_iff] at h
    exact h.2

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Any fixed high-probability upper bound on the noise spectrum transfers both
normalized marginal trace limits to each fixed shift above that bound and above
the candidate edge. The margin can depend on the penalties. -/
theorem PairedBulkRestoration.trace_convergence_of_noise_margin {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) {g k x y t δ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool)
    (hδ : 0 < δ) (hgap : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)})
      atTop (𝓝 0)) (ht : 1-δ < t) (he : (candidateEdgeValues g k (x,y)).1 < t) :
    TendsToZeroInProbability P (fun n ω ↦
      dist (bulkResolventTraces n (B.noise c n ω) x y t) (exteriorTracePair g k x y t)) := by
  let err (s : ℝ) (n : ℕ) (ω : Ω n) :=
    dist (bulkResolventTraces n (B.noise c n ω) x y s) (exteriorTracePair g k x y s)
  apply tendsToZeroInProbability_of_finite_tests P (err t) (fun z : Test ↦ err z.1.val)
    (fun z ↦ z.2.val) (fun n ↦ {ω | BulkExterior n x y 1 δ (B.noise c n ω)}) hgap
    (fun z ↦ z.2.property) (fun z ↦ B.trace_convergence hg hk hx hy z.1.property hp hq c)
  intro ε hε
  obtain ⟨U, hU⟩ := finite_bulk_trace_tests (Mx := (g+1)/x) (My := (k+1)/y)
    hg hk hx hy hδ ht he hε
  refine ⟨U, ?_⟩
  filter_upwards [hp.eventually_lt_const (lt_add_one g), hq.eventually_lt_const (lt_add_one k)]
    with n hpn hqn
  intro ω hw hs
  simp only [err, abs_of_nonneg dist_nonneg] at hs ⊢
  apply hU n (B.noise c n ω) _ _ hw hs
  · rw [← div_div]
    exact div_le_div_of_nonneg_right hpn.le hx.le
  · rw [← div_div]
    exact div_le_div_of_nonneg_right hqn.le hy.le

/-- With the original Gaussian observations, one restoration works for known
means and sample centering at every fixed shift above the explicit noise bound,
including the whole interval immediately below one. Both traces retain divisor n. -/
theorem gaussian_paired_trace_convergence_above_noise_bound (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k x y : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        let M := gaussianDesignBound (2*(g+k+1)) 1
        let δ := min x y / (max x y + M^2)
        0 < δ ∧ ∀ t > 1-δ, ∀ c, TendsToZeroInProbability P (fun n ω ↦
          dist (bulkResolventTraces n (B.noise c n ω) x y t) (exteriorTracePair g k x y t)) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq M δ
  obtain ⟨hδ, hgap⟩ := B.noise_margin_at_one hg hk hx hy hp hq
  have he : (candidateEdgeValues g k (x,y)).1 ≤ 1-δ :=
    candidateEdge_le_gaussianNoiseBound hg hk hx hy
  exact ⟨hδ, fun t ht c ↦
    B.trace_convergence_of_noise_margin hg hk hx hy hp hq c hδ (hgap c) ht (he.trans_lt ht)⟩

end Papers.arxiv_2612_50207.SphericalDesign
